# Avaliador automático de diagramas ER

Ferramenta para avaliar diagramas entidade-relacionamento (DER) gerados por modelos de linguagem (LLMs). As respostas são fornecidas em PlantUML e comparadas com um gabarito por análise estrutural, normalização de nomes, contexto da entidade e dicionário de sinônimos.

O projeto é uma adaptação experimental da abordagem de Ramachandran et al. para comparar LLMs na geração de DERs com diferentes níveis de complexidade estrutural.

## Experimento

São utilizados dois cenários independentes:

- `cenario_01`: sistema bancário, cenário complexo;
- `cenario_02`: gestão de projetos de pesquisa, cenário simples.

Para cada cenário, são avaliados três LLMs, com dez execuções por modelo. O conjunto experimental contém 60 diagramas.

O avaliador compara entidades, atributos, chaves primárias, atributos multivalorados/compostos/derivados, entidades fracas, relacionamentos e cardinalidades.

## Limitações do recorte

O modelo avaliado não inclui herança ou generalização (ISA), atributos de relacionamentos, chaves estrangeiras como critério de pontuação do DER ou conversão para esquema relacional.

A nota mede a aderência ao gabarito de cada cenário. Uma representação alternativa semanticamente válida pode divergir do gabarito e, por isso, deve ser analisada com revisão humana.

## Estrutura principal

```text
avaliador_er.py              avaliador automático
sinonimos_er.json            dicionário contextual de sinônimos
gabarito_01.puml             gabarito do cenário complexo
gabarito_02.puml             gabarito do cenário simples
gabarito.puml                cópia de compatibilidade do cenário complexo
prompt_cenario_complexo.txt  enunciado do cenário complexo
prompt_cenario_simples.txt   enunciado do cenário simples
plantuml.jar                 compilador opcional
respostas/                   respostas dos LLMs e relatórios de lote
```

## Avaliação individual

```powershell
python avaliador_er.py gabarito_01.puml resposta.puml
python avaliador_er.py gabarito_02.puml resposta.puml
```

O comando testa a compilação quando `plantuml.jar` e Java estão disponíveis. Mesmo que a compilação falhe, a avaliação estrutural e a nota continuam sendo calculadas por padrão; o relatório registra o aviso.

Para não verificar a compilação:

```powershell
python avaliador_er.py gabarito_01.puml resposta.puml --sem-compilar
```

Para não pontuar quando o PlantUML reprovar:

```powershell
python avaliador_er.py gabarito_01.puml resposta.puml --nao-pontuar-sem-compilar
```

## Avaliação em lote

```powershell
python avaliador_er.py gabarito_01.puml --lote respostas\gpt\cenario_01
```

Para escolher o prefixo dos relatórios:

```powershell
python avaliador_er.py gabarito_01.puml --lote respostas\gpt\cenario_01 --saida resultados_cenario_01
```

O modo lote gera tabela individual no terminal, relatório consolidado `.txt`, relatórios individuais, arquivos `.csv` quando `--saida` é usado, médias, desvios padrão e resumo das causas.

## Verificação do PlantUML

O arquivo `plantuml.jar` pode ficar ao lado de `avaliador_er.py`. Java deve estar disponível no `PATH`.

Também é possível informar o comando diretamente:

```powershell
python avaliador_er.py gabarito_01.puml resposta.puml --plantuml "java -jar C:\caminho\plantuml.jar"
```

Se o compilador não for encontrado, o relatório informa `não verificado`. Isso é diferente de `não compilou`.

## Reprodutibilidade

Não altere prompts, gabaritos ou o dicionário de sinônimos entre condições experimentais sem registrar a alteração. As respostas brutas devem ser preservadas, mesmo quando não compilam ou apresentam modelagens alternativas.

## Referência metodológica

O avaliador é inspirado no mecanismo de pontuação para diagramas ER apresentado por Ramachandran et al. A implementação é uma adaptação específica para DERs em PlantUML e não constitui reprodução literal do pseudocódigo original.
