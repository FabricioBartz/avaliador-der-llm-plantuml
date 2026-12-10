#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""
Avaliador automático de Diagramas ER em PlantUML.

lê o código PlantUML gerado por um LLM, verifica se ele compila no PlantUML, converte em estruturas em memória
(entidades, atributos, relacionamentos com cardinalidades), compara com o modelo de
referência (gabarito, também em PlantUML) e atribui uma pontuação percentual.
Também classifica as falhas (omissões, erros de cardinalidade, erros de tipo e
elementos extras/possíveis alucinações) para a análise comparativa entre LLMs e
níveis de detalhamento do prompt.

Parser baseado no Algoritmo 1 e pontuação adaptada da seção 3.6 de Ramachandran
et al. (2025), incluindo relacionamentos e cardinalidades. Não usa IA para similaridade: os nomes são
comparados por normalização de texto em português + similaridade de strings.

USO
    # um diagrama
    python avaliador_er.py gabarito.puml aluno.puml

    # opções
    --limiar 0.85            similaridade mínima entre nomes (padrão 0.85)
    --plantuml "CMD"         comando do PlantUML (ex.: "java -jar plantuml.jar");
                             se omitido, procura plantuml no PATH, a variável
                             PLANTUML_CMD, PLANTUML_JAR ou plantuml.jar ao lado do script
    --sem-compilar           não verifica a compilação
    --pontuar-sem-compilar   pontua mesmo os diagramas que não compilam
    --json                   saída detalhada em JSON (modo de um diagrama)

    O resultado de cada diagrama avaliado é salvo em
    Resultado_do_<nome do arquivo avaliado>.txt, na mesma pasta do arquivo avaliado
    (ex.: resultados/ChatGPT/detalhado/exec1.puml -> Resultado_do_exec1.txt).

PONTUAÇÃO (0 a 100%)
    Nota = soma dos pontos corretos * 100 / ((n * 4m) + w + 2r).
    Para quantidades distintas de atributos, o bloco n * 4m é acumulado
    entidade por entidade: 4 * total de atributos do gabarito.
    Cada atributo correspondente soma até 4 pontos: identificador, multivalorado,
    derivado e composto. Igualdade false/false também soma; ausentes somam zero.
    Cada entidade fraca corretamente reconhecida soma 1 ponto adicional.
    Cada relacionamento correspondente soma 1; ambos os extremos corretos somam 1.
    Não há ponto independente por entidade, descontos nem pontos por extras.
    Adaptação operacional da seção 3.6; não reprodução literal do Algoritmo 2.
    Comparação por contexto, sinônimos explícitos e difflib; sem modelos de similaridade.

FORMATO PLANTUML ACEITO
    entity Cliente {                       (ou: entity "Item do Pedido" as ItemPedido)
      * id_cliente : int <<PK>>            identificador: <<PK>>
      --
      telefone : varchar <<multivalorado>> multivalorado: <<multivalorado>> ou <<multi>>
      endereco : varchar
    }
    entity "Item do Pedido" as ItemPedido <<weak>> {    entidade fraca: <<weak>> ou <<fraca>>
      ...
    }
    note right of Cliente                  atributo composto (também vale "note left of")
      endereco: rua, numero, cidade        formato:  atributo_composto: sub1, sub2, ...
    end note
    Cliente ||--o{ Pedido : realiza        relacionamento (notação pé-de-galinha)
    Pedido  ||..|{ ItemPedido : contem     ".." = relacionamento fraco
    <<FK>> também é reconhecido no parser, mas não entra na pontuação (a proposta
    avalia atributos simples, identificadores, multivalorados, derivados e compostos).
"""

import hashlib
import argparse
import csv
import difflib
import json
import os
import re
import shlex
import shutil
import statistics
import subprocess
import sys
import tempfile
import unicodedata
from dataclasses import asdict, dataclass, field
from pathlib import Path
from typing import Callable, Dict, List, Optional, Set, Tuple

# ==============================================================================
# 0. CONFIGURAÇÃO DA PONTUAÇÃO
# ==============================================================================

# Características de atributo avaliadas (nome -> como ler do objeto Atributo).
# Para incluir chave estrangeira, acrescente: "fk": lambda a: a.eh_chave_estrangeira
RESTRICOES_ATRIBUTO: Dict[str, Callable] = {
    "identificador": lambda a: a.eh_chave_primaria,
    "multivalorado": lambda a: a.eh_multivalorado,
    "composto": lambda a: a.eh_composto,
    "derivado": lambda a: a.eh_derivado,
}

# ==============================================================================
# 1. NORMALIZAÇÃO E COMPARAÇÃO DE TEXTO EM PORTUGUÊS
# ==============================================================================


def normalizar_texto(texto: str) -> str:
    """
    Remove acentos, cedilhas e caracteres especiais e converte para minúsculas.
    Exemplo: "Endereço_Cliente" -> "endereco cliente"
    """
    if not texto:
        return ""
    texto = texto.replace("_", " ")
    nfkd = unicodedata.normalize("NFKD", texto)
    sem_acento = "".join(c for c in nfkd if not unicodedata.combining(c))
    limpo = re.sub(r"[^a-zA-Z0-9\s]", "", sem_acento)
    return re.sub(r"\s+", " ", limpo).lower().strip()


def similaridade_pt(str1: str, str2: str) -> float:
    """
    Similaridade entre 0.0 e 1.0 entre dois nomes, após normalização.
    Considera também a ordem trocada das palavras ("id_cliente" x "cliente_id").
    """
    n1, n2 = normalizar_texto(str1), normalizar_texto(str2)
    if not n1 or not n2:
        return 0.0
    if n1 == n2:
        return 1.0
    direta = difflib.SequenceMatcher(None, n1, n2).ratio()
    o1, o2 = " ".join(sorted(n1.split())), " ".join(sorted(n2.split()))
    ordenada = difflib.SequenceMatcher(None, o1, o2).ratio()
    return max(direta, ordenada)


def comparar_strings_pt(str1: str, str2: str, limiar: float = 0.85) -> Tuple[bool, float]:
    """True se os nomes forem equivalentes (similaridade >= limiar)."""
    sim = similaridade_pt(str1, str2)
    return sim >= limiar, sim



# Equivalências determinísticas: não são modelos de similaridade.
# O arquivo ao lado do script deve acompanhar a execução e ser versionado.
CAMINHO_SINONIMOS = Path(__file__).with_name("sinonimos_er.json")
CONFIG_SINONIMOS = json.loads(CAMINHO_SINONIMOS.read_text(encoding="utf-8-sig"))
VERSAO_SINONIMOS = CONFIG_SINONIMOS["versao"]
HASH_SINONIMOS = hashlib.sha256(CAMINHO_SINONIMOS.read_bytes()).hexdigest()
_ENT_ALIAS = {}
for _canonical, _spec in CONFIG_SINONIMOS["entidades"].items():
    for _alias in [_canonical] + _spec["sinonimos"]:
        _key = normalizar_texto(_alias)
        if _key in _ENT_ALIAS and _ENT_ALIAS[_key] != _canonical:
            raise ValueError(f"Sinônimo ambíguo de entidade: {_alias}")
        _ENT_ALIAS[_key] = _canonical

def _entidade_canonica(nome):
    return _ENT_ALIAS.get(normalizar_texto(nome))

def comparar_entidades(nome1, nome2):
    if normalizar_texto(nome1) == normalizar_texto(nome2):
        return 1.0, "nome normalizado"
    c1, c2 = _entidade_canonica(nome1), _entidade_canonica(nome2)
    if c1 and c2:
        return (1.0, "sinônimo cadastrado") if c1 == c2 else (0.0, "conceitos distintos")
    return similaridade_pt(nome1, nome2), "similaridade textual"

def _sem_qualificador(nome, entidade):
    # Remove somente qualificadores inteiros no início/fim e somente da entidade dona.
    tokens = normalizar_texto(nome).split()
    canonical = _entidade_canonica(entidade)
    spec = CONFIG_SINONIMOS["entidades"].get(canonical, {})
    aliases = [entidade] + ([canonical] if canonical else []) + spec.get("sinonimos", [])
    preposicoes = {"de", "do", "da", "dos", "das"}
    for alias in sorted(set(aliases), key=len, reverse=True):
        part = normalizar_texto(alias).split()
        if not part or len(tokens) <= len(part):
            continue
        rest = None
        if tokens[-len(part):] == part:
            rest = tokens[:-len(part)]
            while rest and rest[-1] in preposicoes: rest.pop()
        elif tokens[:len(part)] == part:
            rest = tokens[len(part):]
            while rest and rest[0] in preposicoes: rest.pop(0)
        if rest:
            return " ".join(rest)
    return " ".join(tokens)

def _chave_alias(texto):
    return " ".join(t for t in normalizar_texto(texto).split()
                    if t not in {"de", "do", "da", "dos", "das"})

def _indice_atributos(entidade):
    canonical = _entidade_canonica(entidade)
    groups = CONFIG_SINONIMOS["entidades"].get(canonical, {}).get("atributos", {})
    index = {}
    for key, aliases in groups.items():
        for alias in [key] + aliases:
            for form in [_chave_alias(alias), _chave_alias(_sem_qualificador(alias, entidade))]:
                if form in index and index[form] != key:
                    raise ValueError(f"Sinônimo ambíguo em {entidade}: {alias}")
                index[form] = key
    return index

# Validar conflitos de configuração antes de avaliar qualquer resposta.
for _entity in CONFIG_SINONIMOS["entidades"]:
    _indice_atributos(_entity)

def comparar_atributos(nome1, nome2, entidade1, entidade2):
    n1, n2 = normalizar_texto(nome1), normalizar_texto(nome2)
    if n1 == n2:
        return 1.0, "nome normalizado"
    s1, s2 = _sem_qualificador(nome1, entidade1), _sem_qualificador(nome2, entidade2)
    if s1 == s2:
        return 1.0, "contexto da entidade"
    # Utiliza o vocabulário da entidade de referência; o pareamento externo já foi feito.
    index = _indice_atributos(entidade1)
    c1 = index.get(_chave_alias(n1), index.get(_chave_alias(s1)))
    c2 = index.get(_chave_alias(n2), index.get(_chave_alias(s2)))
    if c1 and c2:
        return (1.0, "sinônimo cadastrado") if c1 == c2 else (0.0, "conceitos distintos")
    return max(similaridade_pt(n1, n2), similaridade_pt(s1, s2)), "similaridade textual"

# ==============================================================================
# 2. ESTRUTURA DE DADOS (OBJETOS EM MEMÓRIA)
# ==============================================================================


@dataclass
class Atributo:
    nome: str
    eh_chave_primaria: bool = False
    eh_chave_estrangeira: bool = False
    eh_multivalorado: bool = False
    eh_composto: bool = False
    subatributos: List[str] = field(default_factory=list)
    eh_derivado: bool = False


@dataclass
class Entidade:
    nome: str
    atributos: List[Atributo] = field(default_factory=list)
    eh_fraca: bool = False


@dataclass
class Relacionamento:
    nome: str
    entidade1: str
    entidade2: str
    cardinalidade: str  # conector bruto, ex.: "||--o{"
    eh_fraco: bool = False


@dataclass
class DiagramaER:
    entidades: List[Entidade] = field(default_factory=list)
    relacionamentos: List[Relacionamento] = field(default_factory=list)
    avisos: List[str] = field(default_factory=list)


# ==============================================================================
# 3. PARSER DE PLANTUML (ALGORITMO 1)
# ==============================================================================


class ErroPlantUML(ValueError):
    """Erro de sintaxe ou de referência no arquivo PlantUML."""


EST_PK = {"pk", "chave", "chave primaria", "primary key", "primarykey"}
EST_FK = {"fk", "chave estrangeira", "foreign key", "foreignkey"}
EST_MULTI = {"multi", "multivalorado", "multivalor", "multivalued"}
EST_COMPOSTO = {"composto", "composite"}
EST_DERIVADO = {"derivado", "derived"}
EST_FRACA = {"weak", "fraca", "entidade fraca"}

RE_ESTEREOTIPO = re.compile(r"<<([^>]*)>>")
RE_ENTIDADE = re.compile(r'^entity\s+(?:"([^"]+)"|(\S+))(?:\s+as\s+(\S+))?', re.IGNORECASE)
RE_NOTA = re.compile(
    r'^note\s+(?:right|left|top|bottom)\s+of\s+(?:"([^"]+)"|(\S+))\s*$', re.IGNORECASE
)
RE_RELACAO = re.compile(
    r'^("[^"]+"|[^\s"]+)\s+(?:"[^"]*"\s+)?(\S*(?:--|\.\.)\S*)\s+(?:"[^"]*"\s+)?("[^"]+"|[^\s"]+)(?:\s*:\s*(.*))?$'
)
RE_SEPARADOR = re.compile(r"^[-=._\s]+$")
RE_BLOCO_PUML = re.compile(r"@startuml.*?@enduml", re.IGNORECASE | re.DOTALL)


def extrair_plantuml(texto: str) -> str:
    """
    Isola o código PlantUML de uma resposta de LLM: pega o trecho
    @startuml ... @enduml e, se não houver, remove cercas de markdown (```).
    """
    m = RE_BLOCO_PUML.search(texto)
    if m:
        return m.group(0)
    linhas = [l for l in texto.splitlines() if not l.strip().startswith("```")]
    return "\n".join(linhas).strip()


def _estereotipos(linha: str) -> Set[str]:
    """Conjunto de estereótipos normalizados de uma linha: '<<PK, FK>>' -> {'pk','fk'}."""
    saida = set()
    for bloco in RE_ESTEREOTIPO.findall(linha):
        for parte in re.split(r"[,;]", bloco):
            p = normalizar_texto(parte)
            if p:
                saida.add(p)
    return saida


def _parse_atributo(linha: str) -> Optional[Atributo]:
    """Interpreta uma linha de atributo dentro de um bloco `entity { ... }`."""
    if RE_SEPARADOR.match(linha):
        return None
    est = _estereotipos(linha)
    sem_est = RE_ESTEREOTIPO.sub("", linha).lstrip("*+#-~ \t")
    nome = sem_est.split(":")[0]
    nome = re.sub(r"</?\w+>", "", nome).strip()
    if not nome:
        return None
    return Atributo(
        nome=nome,
        eh_chave_primaria=bool(est & EST_PK),
        eh_chave_estrangeira=bool(est & EST_FK),
        eh_multivalorado=bool(est & EST_MULTI),
        eh_composto=bool(est & EST_COMPOSTO),
        eh_derivado=bool(est & EST_DERIVADO),
    )


def _resolver_entidade(mapa: Dict[str, Entidade], ref: str) -> Optional[Entidade]:
    """Busca por nome/alias exato e, se falhar, pelo nome normalizado."""
    ref = ref.strip().strip('"')
    if ref in mapa:
        return mapa[ref]
    alvo = normalizar_texto(ref)
    for chave, ent in mapa.items():
        if normalizar_texto(chave) == alvo:
            return ent
    return None


class PlantUMLParser:
    @staticmethod
    def parse(codigo_plantuml: str, tolerar_referencias_ausentes: bool = False) -> DiagramaER:
        erd = DiagramaER()
        mapa: Dict[str, Entidade] = {}  # nome e alias -> Entidade (entity_map)
        relacoes_brutas: List[Tuple[int, str, str, str, str]] = []
        notas: List[Tuple[int, str, str, List[str]]] = []

        atual: Optional[Entidade] = None
        lendo_entidade = False
        lendo_nota = False
        nota_ref = ""
        nota_inicio = 0
        nota_compostos: List[Tuple[str, List[str]]] = []

        for n, bruta in enumerate(codigo_plantuml.splitlines(), start=1):
            linha = bruta.strip().lstrip("﻿")
            if not linha or linha.startswith("'"):
                continue

            # --- dentro de uma nota: atributos compostos ------------------------
            if lendo_nota:
                if re.match(r"^end\s*note$", linha, re.IGNORECASE):
                    for composto, subs in nota_compostos:
                        notas.append((nota_inicio, nota_ref, composto, subs))
                    lendo_nota = False
                    nota_compostos = []
                elif ":" in linha:
                    composto, resto = linha.split(":", 1)
                    subs = [re.sub(r"</?\w+>", "", s).strip() for s in re.split(r"[,;]", resto)]
                    subs = [s for s in subs if s]
                    if composto.strip():
                        nota_compostos.append((composto.strip(), subs))
                continue

            # --- dentro de uma entidade: atributos ------------------------------
            if lendo_entidade:
                if linha == "}":
                    erd.entidades.append(atual)
                    lendo_entidade = False
                    atual = None
                elif linha != "{":
                    attr = _parse_atributo(linha)
                    if attr is not None:
                        atual.atributos.append(attr)
                continue

            # --- fora de blocos --------------------------------------------------
            if re.match(r"^entity\s", linha, re.IGNORECASE):
                fraca = bool(_estereotipos(linha) & EST_FRACA)
                limpa = RE_ESTEREOTIPO.sub(" ", linha).replace("{", " ").strip()
                m = RE_ENTIDADE.match(limpa)
                if not m:
                    raise ErroPlantUML(f"linha {n}: declaração de entidade inválida: {linha!r}")
                nome = m.group(1) or m.group(2)
                alias = m.group(3)
                atual = Entidade(nome=nome, eh_fraca=fraca)
                mapa[nome] = atual
                if alias:
                    mapa[alias] = atual
                lendo_entidade = True
                continue

            m = RE_NOTA.match(linha)
            if m:
                lendo_nota = True
                nota_ref = m.group(1) or m.group(2)
                nota_inicio = n
                nota_compostos = []
                continue

            m = RE_RELACAO.match(linha)
            if m:
                relacoes_brutas.append((n, m.group(1), m.group(3), m.group(2), (m.group(4) or "").strip()))
                continue
            # demais linhas (@startuml, hide, skinparam, title...) são ignoradas

        if lendo_entidade:
            raise ErroPlantUML(f"entidade '{atual.nome}' não foi fechada com '}}'")
        if lendo_nota:
            raise ErroPlantUML(f"nota iniciada na linha {nota_inicio} não foi fechada com 'end note'")

        # Atributos compostos: localiza o atributo na entidade e anexa os subatributos
        for n, ref, composto, subs in notas:
            ent = _resolver_entidade(mapa, ref)
            if ent is None:
                if tolerar_referencias_ausentes:
                    erd.avisos.append(f"linha {n}: nota ignorada; entidade '{ref}' não declarada")
                    continue
                raise ErroPlantUML(f"linha {n}: nota referencia entidade inexistente '{ref}'")
            alvo = normalizar_texto(composto)
            attr = next((a for a in ent.atributos if normalizar_texto(a.nome) == alvo), None)
            if attr is None:
                attr = Atributo(nome=composto)
                ent.atributos.append(attr)
            attr.eh_composto = True
            attr.subatributos.extend(subs)

        # Relacionamentos (resolvidos no fim, então a ordem no arquivo não importa)
        for n, ref1, ref2, conector, nome in relacoes_brutas:
            e1 = _resolver_entidade(mapa, ref1)
            e2 = _resolver_entidade(mapa, ref2)
            if e1 is None or e2 is None:
                faltando = ref1 if e1 is None else ref2
                if tolerar_referencias_ausentes:
                    erd.avisos.append(
                        f"linha {n}: relacionamento '{nome or conector}' ({ref1} -> {ref2}) "
                        f"ignorado; entidade '{faltando}' não declarada. "
                        "Este relacionamento e suas cardinalidades não recebem pontos."
                    )
                    continue
                raise ErroPlantUML(f"linha {n}: relacionamento usa entidade inexistente '{faltando}'")
            erd.relacionamentos.append(
                Relacionamento(
                    nome=nome,
                    entidade1=e1.nome,
                    entidade2=e2.nome,
                    cardinalidade=conector,
                    eh_fraco=".." in conector,
                )
            )
        return erd


# ==============================================================================
# 4. CARDINALIDADES (notação pé-de-galinha do PlantUML)
# ==============================================================================

_CARD = {"||": "1..1", "o|": "0..1", "|{": "1..N", "o{": "0..N"}


def parse_cardinalidade(conector: str) -> Tuple[str, str]:
    """
    Converte o conector (ex.: '||--o{') em (cardinalidade no lado da entidade1,
    cardinalidade no lado da entidade2). Símbolos desconhecidos viram '?'.
    O lado esquerdo é escrito "espelhado" ('}o' equivale a 'o{').
    """
    esq = re.match(r"[|o}{]*", conector).group(0)
    dire = re.search(r"[|o}{]*$", conector).group(0)
    esq_espelhado = esq[::-1].translate(str.maketrans("}{", "{}"))
    return _CARD.get(esq_espelhado, "?"), _CARD.get(dire, "?")


# ==============================================================================
# 5. AVALIAÇÃO (REGRA INTEGRADA ADAPTADA DA SEÇÃO 3.6)
# ==============================================================================

# Tipos de falha registrados (agrupados em 4 categorias para a análise comparativa)
CATEGORIAS_FALHA = {
    "omissoes": ("omissao_entidade", "omissao_atributo", "omissao_relacionamento"),
    "erros_tipo": ("tipo_entidade", "tipo_atributo"),
    "erros_cardinalidade": ("cardinalidade", "cardinalidade_invertida"),
    "extras": ("extra_entidade", "extra_atributo", "extra_relacionamento"),
}


@dataclass
class Falha:
    tipo: str
    elemento: str
    detalhe: str = ""


@dataclass
class DetalheAtributo:
    atributo_gabarito: str
    atributo_avaliado: Optional[str]
    similaridade: float
    acertos: Dict[str, bool]
    pontos: float
    criterio_correspondencia: str = ""


@dataclass
class DetalheEntidade:
    entidade_gabarito: str
    entidade_avaliada: Optional[str]
    similaridade: float
    tipo_correto: Optional[bool]
    pontos: float
    pontos_max: float
    atributos: List[DetalheAtributo] = field(default_factory=list)
    criterio_correspondencia: str = ""


@dataclass
class DetalheRelacionamento:
    relacionamento_gabarito: str
    relacionamento_avaliado: Optional[str]
    cardinalidade_gabarito: str
    cardinalidade_avaliada: str
    lados_corretos: int = 0
    pontos: float = 0.0


@dataclass
class ResultadoAvaliacao:
    nota: float = 0.0
    pontos_obtidos: float = 0.0
    pontos_maximos: float = 0.0
    versao_sinonimos: str = VERSAO_SINONIMOS
    hash_sinonimos: str = HASH_SINONIMOS
    entidades: List[DetalheEntidade] = field(default_factory=list)
    relacionamentos: List[DetalheRelacionamento] = field(default_factory=list)
    falhas: List[Falha] = field(default_factory=list)
    divergencias_estruturais: List[str] = field(default_factory=list)
    # Atributos do gabarito que foram reconhecidos como componentes de uma
    # representação composta da resposta. Usado apenas nos agregados do lote.
    atributos_compostos_equivalentes: List[str] = field(default_factory=list)
    # Atributos compostos do gabarito reconhecidos como separados na resposta.
    atributos_separados_equivalentes: List[str] = field(default_factory=list)
    # Atributos da resposta que correspondem aos componentes separados acima.
    componentes_separados_equivalentes: List[str] = field(default_factory=list)
    metricas_relacionamentos: Dict[str, object] = field(default_factory=dict)

    def contagem_falhas(self) -> Dict[str, int]:
        return {
            cat: sum(1 for f in self.falhas if f.tipo in tipos)
            for cat, tipos in CATEGORIAS_FALHA.items()
        }


def _sn(valor: bool) -> str:
    return "sim" if valor else "não"


def _rotulo_rel(r: Relacionamento) -> str:
    return f"{r.entidade1} – {r.entidade2}" + (f" ({r.nome})" if r.nome else "")


def avaliar_er(
    gabarito: DiagramaER,
    avaliado: DiagramaER,
    limiar: float = 0.85,
) -> ResultadoAvaliacao:
    res = ResultadoAvaliacao()
    # Acúmulo por entidade: não pressupõe o mesmo número de atributos.
    res.pontos_maximos = (4 * sum(len(e.atributos) for e in gabarito.entidades)
                          + sum(e.eh_fraca for e in gabarito.entidades)
                          + 2 * len(gabarito.relacionamentos))

    # ---------------- entidades e atributos ----------------
    entidades_usadas: Set[int] = set()
    correspondencia: Dict[str, str] = {}  # entidade do gabarito -> entidade avaliada

    for se in gabarito.entidades:
        melhor_i: Optional[int] = None
        melhor_sim = 0.0
        melhor_criterio = ""
        for i, te in enumerate(avaliado.entidades):
            if i in entidades_usadas:
                continue
            sim, criterio = comparar_entidades(se.nome, te.nome)
            if sim > melhor_sim:
                melhor_i, melhor_sim = i, sim
                melhor_criterio = criterio

        max_ent = 4 * len(se.atributos) + int(se.eh_fraca)
        det = DetalheEntidade(se.nome, None, melhor_sim, None, 0.0, max_ent)
        res.entidades.append(det)

        if melhor_i is None or melhor_sim < limiar:
            res.falhas.append(
                Falha("omissao_entidade", se.nome, f"sem correspondência (melhor similaridade {melhor_sim:.2f})")
            )
            continue

        entidades_usadas.add(melhor_i)
        te = avaliado.entidades[melhor_i]
        correspondencia[se.nome] = te.nome
        det.entidade_avaliada = te.nome
        det.criterio_correspondencia = melhor_criterio

        # componente: entidade forte/fraca
        det.tipo_correto = se.eh_fraca == te.eh_fraca
        if det.tipo_correto and se.eh_fraca:
            det.pontos += 1
        if not det.tipo_correto:
            res.falhas.append(
                Falha(
                    "tipo_entidade",
                    se.nome,
                    f"gabarito: {'fraca' if se.eh_fraca else 'forte'}; avaliado: {'fraca' if te.eh_fraca else 'forte'}",
                )
            )

        # componentes: um por atributo do gabarito
        attrs_usados: Set[int] = set()
        for a in se.atributos:
            melhor_j: Optional[int] = None
            melhor_attr_sim = 0.0
            melhor_attr_criterio = ""
            for j, b in enumerate(te.atributos):
                if j in attrs_usados:
                    continue
                sim, criterio = comparar_atributos(a.nome, b.nome, se.nome, te.nome)
                if sim > melhor_attr_sim:
                    melhor_j, melhor_attr_sim = j, sim
                    melhor_attr_criterio = criterio

            da = DetalheAtributo(a.nome, None, melhor_attr_sim, {}, 0.0)
            det.atributos.append(da)
            if melhor_j is None or melhor_attr_sim < limiar:
                res.falhas.append(Falha("omissao_atributo", f"{se.nome}.{a.nome}"))
                continue

            attrs_usados.add(melhor_j)
            b = te.atributos[melhor_j]
            da.atributo_avaliado = b.nome
            da.criterio_correspondencia = melhor_attr_criterio
            da.acertos = {k: ler(a) == ler(b) for k, ler in RESTRICOES_ATRIBUTO.items()}
            da.pontos = sum(da.acertos.values())
            det.pontos += da.pontos
            erros = [
                f"{k}: gabarito={_sn(RESTRICOES_ATRIBUTO[k](a))}, avaliado={_sn(RESTRICOES_ATRIBUTO[k](b))}"
                for k, ok in da.acertos.items()
                if not ok
            ]
            if erros:
                res.falhas.append(Falha("tipo_atributo", f"{se.nome}.{a.nome}", "; ".join(erros)))

        # Diagnóstico sem pontuação: um atributo composto do gabarito pode
        # aparecer como vários atributos simples na resposta.
        for a, da in zip(se.atributos, det.atributos):
            if not a.eh_composto or not a.subatributos or da.atributo_avaliado is not None:
                continue
            separados = []
            for j, b in enumerate(te.atributos):
                if j in attrs_usados:
                    continue
                for sub in a.subatributos:
                    sim, _criterio = comparar_atributos(sub, b.nome, se.nome, te.nome)
                    if sim >= limiar:
                        separados.append((j, b.nome))
                        break
            separados = list(dict.fromkeys(separados))
            if len(separados) >= 2:
                esperado = f"{se.nome}.{a.nome}"
                if esperado not in res.atributos_separados_equivalentes:
                    res.atributos_separados_equivalentes.append(esperado)
                componentes = []
                for _j, nome in separados:
                    elemento = f"{te.nome}.{nome}"
                    if elemento not in res.componentes_separados_equivalentes:
                        res.componentes_separados_equivalentes.append(elemento)
                    componentes.append(nome)
                res.divergencias_estruturais.append(
                    f"{te.nome} separou o atributo composto esperado {a.nome} "
                    f"({a.nome}: {', '.join(a.subatributos)}) nos atributos simples "
                    f"{', '.join(componentes)}; isso é uma diferença de representação "
                    "em relação ao gabarito, não uma penalidade adicional."
                )

        for j, b in enumerate(te.atributos):
            if j not in attrs_usados:
                res.falhas.append(Falha("extra_atributo", f"{te.nome}.{b.nome}"))

                # Diagnóstico sem pontuação: um atributo composto da resposta
                # pode representar vários atributos simples omitidos do gabarito.
                if b.eh_composto and b.subatributos:
                    omitidos = [
                        (a, da) for a, da in zip(se.atributos, det.atributos)
                        if da.atributo_avaliado is None and not a.eh_composto
                    ]
                    correspondentes = []
                    for sub in b.subatributos:
                        for a, _ in omitidos:
                            sim, _criterio = comparar_atributos(a.nome, sub, se.nome, te.nome)
                            if sim >= limiar:
                                correspondentes.append(a.nome)
                                break
                    correspondentes = list(dict.fromkeys(correspondentes))
                    if len(correspondentes) >= 2:
                        componentes = ", ".join(b.subatributos)
                        esperados = ", ".join(f"{se.nome}.{nome}" for nome in correspondentes)
                        for nome in correspondentes:
                            elemento = f"{se.nome}.{nome}"
                            if elemento not in res.atributos_compostos_equivalentes:
                                res.atributos_compostos_equivalentes.append(elemento)
                        res.divergencias_estruturais.append(
                            f"{te.nome}.{b.nome} foi declarado como atributo composto "
                            f"({b.nome}: {componentes}) e pode representar os atributos "
                            f"simples esperados {esperados}; isso é uma diferença de "
                            "representação em relação ao gabarito, não uma penalidade adicional."
                        )

    for i, te in enumerate(avaliado.entidades):
        if i not in entidades_usadas:
            res.falhas.append(Falha("extra_entidade", te.nome))

    # ---------------- relacionamentos e cardinalidades ----------------
    rels_usados: Set[int] = set()

    for sr in gabarito.relacionamentos:
        r1, r2 = parse_cardinalidade(sr.cardinalidade)
        rotulo = _rotulo_rel(sr)
        card_gab = f"{sr.entidade1}={r1}, {sr.entidade2}={r2}"
        det = DetalheRelacionamento(rotulo, None, card_gab, "")
        res.relacionamentos.append(det)

        m1 = correspondencia.get(sr.entidade1)
        m2 = correspondencia.get(sr.entidade2)
        if m1 is None or m2 is None:
            res.falhas.append(
                Falha("omissao_relacionamento", rotulo, "entidade(s) do relacionamento sem correspondência")
            )
            continue

        melhor = None  # (chave de ordenação, índice, card lado m1, card lado m2, acertos)
        for k, tr in enumerate(avaliado.relacionamentos):
            if k in rels_usados:
                continue
            c1, c2 = parse_cardinalidade(tr.cardinalidade)
            if (tr.entidade1, tr.entidade2) == (m1, m2):
                a1, a2 = c1, c2
            elif (tr.entidade1, tr.entidade2) == (m2, m1):
                a1, a2 = c2, c1
            else:
                continue
            acertos = int(a1 == r1 and r1 != "?") + int(a2 == r2 and r2 != "?")
            sim_nome = similaridade_pt(sr.nome, tr.nome) if sr.nome and tr.nome else 0.0
            chave = (acertos, sim_nome)
            if melhor is None or chave > melhor[0]:
                melhor = (chave, k, a1, a2, acertos)

        if melhor is None:
            res.falhas.append(Falha("omissao_relacionamento", rotulo, f"não há relacionamento entre {m1} e {m2}"))
            continue

        _, k, a1, a2, acertos = melhor
        rels_usados.add(k)
        tr = avaliado.relacionamentos[k]
        det.relacionamento_avaliado = _rotulo_rel(tr)
        det.cardinalidade_avaliada = f"{sr.entidade1}={a1}, {sr.entidade2}={a2}"
        det.lados_corretos = acertos
        det.pontos = 1 + int(acertos == 2)
        if acertos < 2:
            invertida = a1 == r2 and a2 == r1 and a1 != a2
            res.falhas.append(
                Falha(
                    "cardinalidade_invertida" if invertida else "cardinalidade",
                    rotulo,
                    f"gabarito: {card_gab}; avaliado: {det.cardinalidade_avaliada}",
                )
            )

    for k, tr in enumerate(avaliado.relacionamentos):
        if k not in rels_usados:
            res.falhas.append(Falha("extra_relacionamento", _rotulo_rel(tr)))

    res.pontos_obtidos = (sum(d.pontos for d in res.entidades)
                          + sum(d.pontos for d in res.relacionamentos))
    res.nota = 100.0 * res.pontos_obtidos / res.pontos_maximos if res.pontos_maximos else 0.0
    esperados = len(res.relacionamentos)
    encontrados = sum(d.relacionamento_avaliado is not None for d in res.relacionamentos)
    lados_corretos = sum(d.lados_corretos for d in res.relacionamentos)
    res.metricas_relacionamentos = {
        "relacionamentos_esperados": esperados,
        "relacionamentos_encontrados": encontrados,
        "relacionamentos_omitidos": esperados - encontrados,
        "relacionamentos_extras": sum(f.tipo == "extra_relacionamento" for f in res.falhas),
        "relacionamentos_cardinalidade_correta": sum(
            d.relacionamento_avaliado is not None and d.lados_corretos == 2
            for d in res.relacionamentos
        ),
        "lados_cardinalidade_corretos": lados_corretos,
        "lados_cardinalidade_esperados": 2 * esperados,
        "cobertura_relacionamentos_pct": 100.0 * encontrados / esperados if esperados else None,
        "acerto_cardinalidades_pct": 100.0 * lados_corretos / (2 * esperados) if esperados else None,
    }
    return res


# ==============================================================================
# 6. VERIFICAÇÃO DE COMPILAÇÃO NO PLANTUML
# ==============================================================================


def localizar_plantuml(comando_usuario: Optional[str] = None) -> Optional[List[str]]:
    """Retorna o comando para chamar o PlantUML, ou None se não for encontrado."""
    if comando_usuario:
        return shlex.split(comando_usuario)
    env = os.environ.get("PLANTUML_CMD")
    if env:
        return shlex.split(env)
    exe = shutil.which("plantuml")
    if exe:
        return [exe]
    jar_local = Path(__file__).resolve().parent / "plantuml.jar"
    jar = os.environ.get("PLANTUML_JAR") or (str(jar_local) if jar_local.is_file() else None)
    if jar and shutil.which("java"):
        return ["java", "-jar", jar]
    return None


def compilar_plantuml(codigo: str, comando: List[str], timeout: int = 120) -> Tuple[bool, str]:
    """
    Verifica a sintaxe com `plantuml -checkonly` (não gera imagem).
    Código de saída 0 = compilou; 200 = erro de sintaxe; 100 = nenhum diagrama encontrado.
    """
    with tempfile.TemporaryDirectory() as pasta:
        arquivo = os.path.join(pasta, "diagrama.puml")
        with open(arquivo, "w", encoding="utf-8") as f:
            f.write(codigo)
        try:
            proc = subprocess.run(
                comando + ["-checkonly", arquivo], capture_output=True, text=True, timeout=timeout
            )
        except (OSError, subprocess.TimeoutExpired) as e:
            return False, f"falha ao executar o PlantUML: {e}"
    saida = "\n".join(
        l for l in (proc.stdout + "\n" + proc.stderr).splitlines() if l.strip() and not l.startswith("Picked up")
    )
    return proc.returncode == 0, saida.strip()


# ==============================================================================
# 7. EXECUÇÃO: UM DIAGRAMA OU LOTE (LLM x NÍVEL DE DETALHAMENTO)
# ==============================================================================


@dataclass
class Config:
    limiar: float = 0.85
    comando_compilador: Optional[List[str]] = None
    verificar_compilacao: bool = True
    # A falha de compilação é informada, mas não impede a avaliação do parser.
    pontuar_sem_compilar: bool = True


@dataclass
class Execucao:
    arquivo: str = ""
    llm: str = "-"
    nivel: str = "-"
    compilou: Optional[bool] = None  # None = não verificado
    mensagem_compilacao: str = ""
    interpretavel: Optional[bool] = None  # None = não tentado
    erro: str = ""
    resultado: Optional[ResultadoAvaliacao] = None
    avisos: List[str] = field(default_factory=list)


def ler_arquivo_puml(caminho: str) -> str:
    with open(caminho, encoding="utf-8-sig") as f:
        return f.read()


def avaliar_diagrama(
    codigo_bruto: str, gabarito: DiagramaER, cfg: Config, arquivo: str = "", llm: str = "-", nivel: str = "-"
) -> Execucao:
    ex = Execucao(arquivo=arquivo, llm=llm, nivel=nivel)
    codigo = extrair_plantuml(codigo_bruto)

    if cfg.verificar_compilacao and cfg.comando_compilador:
        ex.compilou, ex.mensagem_compilacao = compilar_plantuml(codigo, cfg.comando_compilador)
    if ex.compilou is False and not cfg.pontuar_sem_compilar:
        return ex

    try:
        diagrama = PlantUMLParser.parse(codigo, tolerar_referencias_ausentes=True)
    except ErroPlantUML as e:
        ex.interpretavel = False
        ex.erro = str(e)
        return ex
    ex.interpretavel = True
    ex.avisos = diagrama.avisos
    ex.resultado = avaliar_er(gabarito, diagrama, cfg.limiar)
    return ex


EXTENSOES_LOTE = {".puml", ".plantuml", ".pu", ".txt", ".md"}
PREFIXO_RESULTADO = "Resultado_do_"


def listar_execucoes(pasta: str) -> List[Tuple[str, str, str]]:
    """Lista (caminho, llm, nivel) de pasta/<llm>/<nivel>/arquivo."""
    base = Path(pasta)
    itens = []
    for p in sorted(base.rglob("*")):
        # os arquivos Resultado_do_*.txt gerados pelo script não são entrada
        if p.is_file() and p.suffix.lower() in EXTENSOES_LOTE and not p.name.startswith(PREFIXO_RESULTADO):
            partes = p.relative_to(base).parts
            llm = partes[0] if len(partes) >= 2 else "-"
            nivel = partes[1] if len(partes) >= 3 else "-"
            itens.append((str(p), llm, nivel))
    return itens


def avaliar_lote(gabarito: DiagramaER, pasta: str, cfg: Config) -> List[Execucao]:
    return [
        avaliar_diagrama(ler_arquivo_puml(c), gabarito, cfg, arquivo=c, llm=llm, nivel=nivel)
        for c, llm, nivel in listar_execucoes(pasta)
    ]


def avaliar_arquivos(
    caminho_gabarito: str, caminho_avaliado: str, cfg: Optional[Config] = None
) -> Execucao:
    """Atalho para uso como biblioteca."""
    cfg = cfg or Config(verificar_compilacao=False)
    gab = PlantUMLParser.parse(extrair_plantuml(ler_arquivo_puml(caminho_gabarito)))
    return avaliar_diagrama(ler_arquivo_puml(caminho_avaliado), gab, cfg, arquivo=caminho_avaliado)


# ==============================================================================
# 8. RELATÓRIOS
# ==============================================================================

ROTULO_FALHA = {
    "omissao_entidade": "Entidade omitida",
    "omissao_atributo": "Atributo omitido",
    "omissao_relacionamento": "Relacionamento omitido",
    "tipo_entidade": "Tipo de entidade incorreto",
    "tipo_atributo": "Tipo de atributo incorreto",
    "cardinalidade": "Cardinalidade incorreta",
    "cardinalidade_invertida": "Cardinalidade invertida",
    "extra_entidade": "Entidade extra (possível alucinação)",
    "extra_atributo": "Atributo extra (possível alucinação)",
    "extra_relacionamento": "Relacionamento extra (possível alucinação)",
}


def formatar_execucao(ex: Execucao) -> str:
    comp = {True: "sim", False: "NÃO", None: "não verificado"}[ex.compilou]
    linhas = [f"Compila no PlantUML: {comp}"]
    linhas.extend(f"Aviso de interpretação: {aviso}" for aviso in ex.avisos)
    if ex.compilou is False and ex.mensagem_compilacao:
        linhas.append(f"  {ex.mensagem_compilacao}")
    if ex.erro:
        linhas.append(f"Não foi possível interpretar o diagrama: {ex.erro}")
    if ex.resultado is None:
        linhas.append("NOTA: não calculada")
        return "\n".join(linhas)

    res = ex.resultado
    linhas += [f"NOTA FINAL: {res.nota:.2f}% (atributos, entidades fracas, relacionamentos e cardinalidades)",
               f"PONTOS: {res.pontos_obtidos:g} / {res.pontos_maximos:g}", ""]
    linhas.append(f"Dicionário: versão {res.versao_sinonimos} | SHA256 {res.hash_sinonimos}")
    linhas.append("Entidades e atributos")
    for d in res.entidades:
        if d.entidade_avaliada is None:
            linhas.append(f"  [x] {d.entidade_gabarito}: NÃO ENCONTRADA (0.00 / {d.pontos_max:.2f})")
            continue
        linhas.append(
            f"  [+] {d.entidade_gabarito} <- {d.entidade_avaliada} "
            f"(sim. {d.similaridade:.2f}; {d.criterio_correspondencia}) {d.pontos:.2f} / {d.pontos_max:.2f}"
        )
        linhas.append(f"        tipo forte/fraca: {'ok' if d.tipo_correto else 'ERRO'}")
        for a in d.atributos:
            if a.atributo_avaliado is None:
                linhas.append(f"        - {a.atributo_gabarito}: NÃO ENCONTRADO")
            else:
                r = ", ".join(f"{k}={'ok' if v else 'ERRO'}" for k, v in a.acertos.items())
                linhas.append(
                    f"        - {a.atributo_gabarito} <- {a.atributo_avaliado} "
                    f"(sim. {a.similaridade:.2f}; {a.criterio_correspondencia}) [{r}] +{a.pontos:.2f}"
                )
    linhas.append("")
    linhas.append("Relacionamentos e cardinalidades (incluídos na nota)")
    m = res.metricas_relacionamentos
    linhas.append(
        f"  Encontrados: {m['relacionamentos_encontrados']}/{m['relacionamentos_esperados']} | "
        f"Omitidos: {m['relacionamentos_omitidos']} | Extras: {m['relacionamentos_extras']}"
    )
    linhas.append(
        f"  Lados corretos: {m['lados_cardinalidade_corretos']}/{m['lados_cardinalidade_esperados']} | "
        f"Cobertura: {_fmt(m['cobertura_relacionamentos_pct'])}% | "
        f"Acerto de cardinalidades: {_fmt(m['acerto_cardinalidades_pct'])}%"
    )
    for d in res.relacionamentos:
        if d.relacionamento_avaliado is None:
            linhas.append(f"  [x] {d.relacionamento_gabarito}: NÃO ENCONTRADO")
        else:
            linhas.append(
                f"  [+] {d.relacionamento_gabarito} <- {d.relacionamento_avaliado} "
                f"lados corretos: {d.lados_corretos}/2 | pontos: {d.pontos:g}/2"
            )
            linhas.append(f"        gabarito: {d.cardinalidade_gabarito} | avaliado: {d.cardinalidade_avaliada}")
    if res.falhas:
        linhas += ["", "Falhas identificadas"]
        for f in res.falhas:
            extra = f" — {f.detalhe}" if f.detalhe else ""
            linhas.append(f"  * {ROTULO_FALHA[f.tipo]}: {f.elemento}{extra}")
        c = res.contagem_falhas()
        linhas.append(
            f"  Resumo: {c['omissoes']} omissão(ões), {c['erros_tipo']} erro(s) de tipo, "
            f"{c['erros_cardinalidade']} erro(s) de cardinalidade, {c['extras']} elemento(s) extra(s)"
        )
    if res.divergencias_estruturais:
        linhas += ["", "Diferenças estruturais em relação ao gabarito"]
        linhas.extend(f"  * {d}" for d in res.divergencias_estruturais)
    return "\n".join(linhas)


def caminho_resultado(arquivo_avaliado: str) -> Path:
    """Resultado_do_<nome do arquivo avaliado, sem extensão>.txt, na mesma pasta do arquivo."""
    p = Path(arquivo_avaliado)
    return p.with_name(f"{PREFIXO_RESULTADO}{p.stem}.txt")


def salvar_resultado(ex: Execucao, caminho_gabarito: str, limiar: float) -> Path:
    """Grava o relatório da avaliação em Resultado_do_<arquivo>.txt e devolve o caminho."""
    destino = caminho_resultado(ex.arquivo)
    cabecalho = [
        f"Arquivo avaliado: {ex.arquivo}",
        f"Gabarito: {caminho_gabarito}",
        f"Limiar de similaridade: {limiar}",
        "-" * 60,
        "",
    ]
    destino.write_text("\n".join(cabecalho) + formatar_execucao(ex) + "\n", encoding="utf-8-sig")
    return destino


def _salvar(ex: Execucao, caminho_gabarito: str, limiar: float) -> Optional[Path]:
    try:
        return salvar_resultado(ex, caminho_gabarito, limiar)
    except OSError as e:
        print(f"Aviso: não foi possível salvar o resultado de {ex.arquivo}: {e}", file=sys.stderr)
        return None


def _linha_execucao(ex: Execucao) -> Dict[str, object]:
    c = ex.resultado.contagem_falhas() if ex.resultado else {k: "" for k in CATEGORIAS_FALHA}
    return {
        "arquivo": ex.arquivo,
        "llm": ex.llm,
        "nivel": ex.nivel,
        "compilou": {True: "sim", False: "nao", None: "nao_verificado"}[ex.compilou],
        "interpretavel": {True: "sim", False: "nao", None: ""}[ex.interpretavel],
        "avisos": " | ".join(ex.avisos),
        "nota": f"{ex.resultado.nota:.2f}" if ex.resultado else "",
        "versao_sinonimos": ex.resultado.versao_sinonimos if ex.resultado else "",
        "hash_sinonimos": ex.resultado.hash_sinonimos if ex.resultado else "",
        "divergencias_estruturais": " | ".join(ex.resultado.divergencias_estruturais) if ex.resultado else "",
        "pontos_obtidos": ex.resultado.pontos_obtidos if ex.resultado else "",
        "pontos_maximos": ex.resultado.pontos_maximos if ex.resultado else "",
        **c,
        **(ex.resultado.metricas_relacionamentos if ex.resultado else {
            k: "" for k in avaliar_er(DiagramaER(), DiagramaER()).metricas_relacionamentos
        }),
        "erro": ex.erro or ex.mensagem_compilacao.replace("\n", " | "),
    }


def resumir(execucoes: List[Execucao]) -> List[Dict[str, object]]:
    """Tabela comparativa: uma linha por (LLM, nível de detalhamento)."""
    grupos: Dict[Tuple[str, str], List[Execucao]] = {}
    for ex in execucoes:
        grupos.setdefault((ex.llm, ex.nivel), []).append(ex)

    linhas = []
    for (llm, nivel), exs in sorted(grupos.items()):
        verificadas = [e for e in exs if e.compilou is not None]
        taxa = 100.0 * sum(1 for e in verificadas if e.compilou) / len(verificadas) if verificadas else None
        avaliadas = [e for e in exs if e.resultado is not None]
        notas = [e.resultado.nota for e in avaliadas]
        linha: Dict[str, object] = {
            "llm": llm,
            "nivel": nivel,
            "execucoes": len(exs),
            "taxa_compilacao": taxa,
            "avaliadas": len(avaliadas),
            "nota_media": statistics.mean(notas) if notas else None,
            "desvio_padrao": (statistics.stdev(notas) if len(notas) > 1 else 0.0) if notas else None,
            "nota_min": min(notas) if notas else None,
            "nota_max": max(notas) if notas else None,
        }
        for cat in CATEGORIAS_FALHA:
            vals = [_contagem_falhas_lote(e.resultado)[cat] for e in avaliadas]
            linha[f"{cat}_por_diagrama"] = statistics.mean(vals) if vals else None
        vals_compostos = [_contagem_falhas_lote(e.resultado)["atributos_compostos"] for e in avaliadas]
        linha["atributos_compostos_por_diagrama"] = statistics.mean(vals_compostos) if vals_compostos else None
        vals_separados = [_contagem_falhas_lote(e.resultado)["atributos_separados"] for e in avaliadas]
        linha["atributos_separados_por_diagrama"] = statistics.mean(vals_separados) if vals_separados else None
        for metrica in ("cobertura_relacionamentos_pct", "acerto_cardinalidades_pct"):
            vals = [e.resultado.metricas_relacionamentos[metrica] for e in avaliadas
                    if e.resultado.metricas_relacionamentos[metrica] is not None]
            linha[f"{metrica}_media"] = statistics.mean(vals) if vals else None
        linhas.append(linha)
    return linhas


def _contagem_falhas_lote(resultado: ResultadoAvaliacao) -> Dict[str, int]:
    """Conta causas para agregação, separando equivalências por atributo composto."""
    contagem = resultado.contagem_falhas()
    equivalentes = set(resultado.atributos_compostos_equivalentes)
    separados = set(resultado.atributos_separados_equivalentes)
    componentes_separados = set(resultado.componentes_separados_equivalentes)
    compensadas = sum(
        1 for f in resultado.falhas
        if f.tipo == "omissao_atributo" and f.elemento in equivalentes | separados
    )
    extras_separados = sum(
        1 for f in resultado.falhas
        if f.tipo == "extra_atributo" and f.elemento in componentes_separados
    )
    contagem["omissoes"] = max(0, contagem["omissoes"] - compensadas)
    contagem["extras"] = max(0, contagem["extras"] - extras_separados)
    contagem["atributos_compostos"] = len(equivalentes)
    contagem["atributos_separados"] = len(separados)
    return contagem


def _fmt(v: object, casas: int = 1) -> str:
    if v is None:
        return "-"
    if isinstance(v, float):
        return f"{v:.{casas}f}"
    return str(v)


def formatar_resumo(linhas: List[Dict[str, object]]) -> str:
    cab = ["LLM", "Nível", "Exec.", "Compila %", "Aval.", "Nota média", "DP", "Mín", "Máx",
           "Omis.", "Simples/comp.", "Comp./simples", "Tipo", "Card.", "Extras", "Rel. %", "Card. %"]
    corpo = [
        [
            str(l["llm"]), str(l["nivel"]), _fmt(l["execucoes"]), _fmt(l["taxa_compilacao"]), _fmt(l["avaliadas"]),
            _fmt(l["nota_media"]), _fmt(l["desvio_padrao"]), _fmt(l["nota_min"]), _fmt(l["nota_max"]),
            _fmt(l["omissoes_por_diagrama"]), _fmt(l["atributos_compostos_por_diagrama"]),
            _fmt(l["atributos_separados_por_diagrama"]),
            _fmt(l["erros_tipo_por_diagrama"]),
            _fmt(l["erros_cardinalidade_por_diagrama"]), _fmt(l["extras_por_diagrama"]),
            _fmt(l["cobertura_relacionamentos_pct_media"]), _fmt(l["acerto_cardinalidades_pct_media"]),
        ]
        for l in linhas
    ]
    larg = [max(len(r[i]) for r in [cab] + corpo) for i in range(len(cab))]
    fmt = lambda r: "  ".join(c.ljust(larg[i]) for i, c in enumerate(r))
    return "\n".join(
        [fmt(cab), fmt(["-" * w for w in larg])] + [fmt(r) for r in corpo]
        + ["", "Nota = pontos corretos / pontos máximos do gabarito × 100. Omis./Tipo/Card./Extras = média de falhas por diagrama avaliado. Simples/comp. = simples agrupados em composto; Comp./simples = composto separado em simples. Essas diferenças não são omissões/extras agregados.\nRel. % = cobertura média; Card. % = acerto médio dos lados esperados; relacionamentos e cardinalidades também compõem a nota."]
    )


def formatar_detalhes_lote(execucoes: List[Execucao]) -> str:
    """Tabela com o resultado individual de cada arquivo do lote."""
    cab = ["Arquivo", "LLM", "Nível", "Compila", "Avaliado", "Nota", "Pontos"]
    corpo = []
    for ex in execucoes:
        if ex.resultado is None:
            nota, pontos = "-", "-"
        else:
            nota = f"{ex.resultado.nota:.2f}%"
            pontos = f"{ex.resultado.pontos_obtidos:g}/{ex.resultado.pontos_maximos:g}"
        corpo.append([
            Path(ex.arquivo).name,
            str(ex.llm),
            str(ex.nivel),
            {True: "sim", False: "NÃO", None: "não verificado"}[ex.compilou],
            {True: "sim", False: "não", None: "não"}[ex.interpretavel],
            nota,
            pontos,
        ])
    larg = [max(len(r[i]) for r in [cab] + corpo) for i in range(len(cab))]
    fmt = lambda r: "  ".join(c.ljust(larg[i]) for i, c in enumerate(r))
    return "\n".join([fmt(cab), fmt(["-" * w for w in larg])] + [fmt(r) for r in corpo])


def _falhas_causa_lote(ex: Execucao, tipos: Tuple[str, ...]) -> List[object]:
    """Obtém falhas de uma causa, incluindo subtipos das características."""
    if tipos == ("atributo_composto_equivalente",):
        return list(ex.resultado.atributos_compostos_equivalentes)
    if tipos == ("atributo_composto_separado",):
        return list(ex.resultado.atributos_separados_equivalentes)
    if tipos and tipos[0] == "restricao_atributo":
        chave = tipos[1]
        return [
            f for f in ex.resultado.falhas
            if f.tipo == "tipo_atributo"
            and re.search(rf"(?:^|;\s*){re.escape(chave)}:", f.detalhe)
        ]
    falhas = [f for f in ex.resultado.falhas if f.tipo in tipos]
    if tipos == ("omissao_atributo",):
        equivalentes = set(ex.resultado.atributos_compostos_equivalentes) | set(ex.resultado.atributos_separados_equivalentes)
        falhas = [f for f in falhas if f.elemento not in equivalentes]
    if tipos == ("extra_atributo",):
        componentes = set(ex.resultado.componentes_separados_equivalentes)
        falhas = [f for f in falhas if f.elemento not in componentes]
    return falhas


def formatar_causas_lote(execucoes: List[Execucao]) -> str:
    """Resume quantos arquivos apresentaram cada causa de perda de pontos."""
    grupos = [
        ("Entidades omitidas", ("omissao_entidade",)),
        ("Atributos omitidos", ("omissao_atributo",)),
        ("Atributos simples agrupados em composto", ("atributo_composto_equivalente",)),
        ("Atributos compostos separados em simples", ("atributo_composto_separado",)),
        ("Relacionamentos omitidos", ("omissao_relacionamento",)),
        ("Tipos de entidade incorretos", ("tipo_entidade",)),
        ("Tipos de atributo incorretos", ("tipo_atributo",)),
        ("Chaves primárias incorretas", ("restricao_atributo", "identificador")),
        ("Marcação multivalorada incorreta", ("restricao_atributo", "multivalorado")),
        ("Marcação composta incorreta", ("restricao_atributo", "composto")),
        ("Marcação derivada incorreta", ("restricao_atributo", "derivado")),
        ("Cardinalidades incorretas", ("cardinalidade", "cardinalidade_invertida")),
        ("Entidades extras", ("extra_entidade",)),
        ("Atributos extras", ("extra_atributo",)),
        ("Relacionamentos extras", ("extra_relacionamento",)),
    ]
    linhas = ["CAUSAS E DIFERENÇAS AGREGADAS"]
    avaliadas = [ex for ex in execucoes if ex.resultado is not None]
    tabela = [["Categoria", "Arquivos afetados", "Ocorrências"]]
    for rotulo, tipos in grupos:
        afetados = [
            ex for ex in avaliadas
            if _falhas_causa_lote(ex, tipos)
        ]
        ocorrencias = sum(
            len(_falhas_causa_lote(ex, tipos))
            for ex in avaliadas
        )
        tabela.append([rotulo, str(len(afetados)), str(ocorrencias)])
    larguras = [max(len(linha[i]) for linha in tabela) for i in range(3)]
    formatar_linha = lambda linha: "  ".join(
        valor.ljust(larguras[i]) if i == 0 else valor.rjust(larguras[i])
        for i, valor in enumerate(linha)
    )
    linhas.extend([formatar_linha(tabela[0]), formatar_linha(["-" * n for n in larguras])])
    linhas.extend(formatar_linha(linha) for linha in tabela[1:])
    linhas.append("")
    linhas.append("Arquivos afetados por causa:")
    for rotulo, tipos in grupos:
        nomes = [
            Path(ex.arquivo).name for ex in avaliadas
            if _falhas_causa_lote(ex, tipos)
        ]
        if nomes:
            linhas.append(f"  {rotulo}: {', '.join(nomes)}")
    if not avaliadas:
        linhas.append("  Nenhum arquivo foi avaliado.")
    return "\n".join(linhas)


def formatar_relatorio_lote(execucoes: List[Execucao], resumo: List[Dict[str, object]]) -> str:
    """Combina resultados individuais completos e o resumo estatístico do lote."""
    partes = [
        "RELATÓRIO CONSOLIDADO DO LOTE",
        "=" * 60,
        "",
        "RESULTADO INDIVIDUAL DE CADA ARQUIVO",
        formatar_detalhes_lote(execucoes),
        "",
        formatar_causas_lote(execucoes),
        "",
        "RESUMO POR GRUPO",
        formatar_resumo(resumo),
        "",
        "DETALHAMENTO INDIVIDUAL",
    ]
    for ex in execucoes:
        partes.extend([
            "",
            f"--- {ex.arquivo} ---",
            formatar_execucao(ex),
        ])
    return "\n".join(partes) + "\n"


def _gravar_csv(caminho: str, linhas: List[Dict[str, object]]) -> None:
    if not linhas:
        return
    with open(caminho, "w", newline="", encoding="utf-8-sig") as f:
        w = csv.DictWriter(f, fieldnames=list(linhas[0].keys()))
        w.writeheader()
        w.writerows(linhas)


# ==============================================================================
# 9. LINHA DE COMANDO
# ==============================================================================


def main(argv: Optional[List[str]] = None) -> int:
    ap = argparse.ArgumentParser(
        description="Avalia diagramas ER (PlantUML) gerados por LLMs contra um gabarito (PlantUML)."
    )
    ap.add_argument("gabarito", help="arquivo .puml com o modelo de referência")
    ap.add_argument("avaliado", nargs="?", help="arquivo .puml a ser avaliado (modo de um diagrama)")
    ap.add_argument("--lote", metavar="PASTA", help="avalia pasta/<llm>/<nivel>/*.puml")
    ap.add_argument("--saida", metavar="PREFIXO", help="grava PREFIXO_detalhado.csv e PREFIXO_resumo.csv (lote)")
    ap.add_argument("--limiar", type=float, default=0.85, help="similaridade mínima entre nomes (padrão: 0.85)")
    ap.add_argument("--plantuml", metavar="CMD", help='comando do PlantUML, ex.: "java -jar plantuml.jar"')
    ap.add_argument("--sem-compilar", action="store_true", help="não verifica a compilação no PlantUML")
    grupo_compilacao = ap.add_mutually_exclusive_group()
    grupo_compilacao.add_argument(
        "--pontuar-sem-compilar", dest="pontuar_sem_compilar", action="store_true",
        help="pontua também diagramas que não compilam (padrão)"
    )
    grupo_compilacao.add_argument(
        "--nao-pontuar-sem-compilar", dest="pontuar_sem_compilar", action="store_false",
        help="não calcula a nota quando o PlantUML reprovar a compilação"
    )
    ap.set_defaults(pontuar_sem_compilar=True)
    ap.add_argument("--json", action="store_true", help="saída em JSON (modo de um diagrama)")
    args = ap.parse_args(argv)

    if bool(args.avaliado) == bool(args.lote):
        ap.error("informe o arquivo a avaliar OU --lote PASTA (apenas um dos dois)")

    cfg = Config(
        limiar=args.limiar,
        verificar_compilacao=not args.sem_compilar,
        pontuar_sem_compilar=args.pontuar_sem_compilar,
    )
    if cfg.verificar_compilacao:
        cfg.comando_compilador = localizar_plantuml(args.plantuml)
        if cfg.comando_compilador is None:
            print(
                "Aviso: PlantUML não encontrado; a compilação NÃO será verificada. "
                "Use --plantuml \"java -jar plantuml.jar\" ou defina PLANTUML_JAR.",
                file=sys.stderr,
            )

    try:
        gab = PlantUMLParser.parse(extrair_plantuml(ler_arquivo_puml(args.gabarito)))
    except (OSError, ErroPlantUML) as e:
        print(f"Erro no gabarito: {e}", file=sys.stderr)
        return 2

    if args.lote:
        if not os.path.isdir(args.lote):
            print(f"Pasta não encontrada: {args.lote}", file=sys.stderr)
            return 2
        execucoes = avaliar_lote(gab, args.lote, cfg)
        if not execucoes:
            print("Nenhum arquivo encontrado na pasta.", file=sys.stderr)
            return 2
        for ex in execucoes:
            _salvar(ex, args.gabarito, cfg.limiar)
        resumo = resumir(execucoes)
        print("RESULTADO INDIVIDUAL DE CADA ARQUIVO")
        print(formatar_detalhes_lote(execucoes))
        print()
        print(formatar_resumo(resumo))
        print(f"\nO resultado de cada diagrama foi salvo ao lado dele, em {PREFIXO_RESULTADO}<nome do arquivo>.txt")
        relatorio_lote = f"{args.saida}.txt" if args.saida else str(Path(args.lote) / "Resultado_do_lote.txt")
        Path(relatorio_lote).write_text(
            formatar_relatorio_lote(execucoes, resumo), encoding="utf-8-sig"
        )
        print(f"Relatório consolidado do lote salvo em: {relatorio_lote}")
        if args.saida:
            _gravar_csv(f"{args.saida}_detalhado.csv", [_linha_execucao(e) for e in execucoes])
            _gravar_csv(f"{args.saida}_resumo.csv", [{k: ("" if v is None else v) for k, v in l.items()} for l in resumo])
            print(f"\nGravado: {args.saida}_detalhado.csv e {args.saida}_resumo.csv")
        return 0

    try:
        ex = avaliar_diagrama(ler_arquivo_puml(args.avaliado), gab, cfg, arquivo=args.avaliado)
    except OSError as e:
        print(f"Erro ao ler o arquivo: {e}", file=sys.stderr)
        return 2
    destino = _salvar(ex, args.gabarito, cfg.limiar)
    if args.json:
        print(json.dumps(asdict(ex), ensure_ascii=False, indent=2))
    else:
        print(formatar_execucao(ex))
    if destino:
        print(f"\nResultado salvo em: {destino}", file=sys.stderr if args.json else sys.stdout)
    return 0


if __name__ == "__main__":
    sys.exit(main())
