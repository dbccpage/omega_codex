# G18 — kill. Statement, hypotheses, countermodel

Do not convert this kill into a positive theorem that some enlarged programme is open or closed. The obstruction is that the two records are not the same record.

## Statement killed

The archive 151 and the live-folder 151 are one count.

## Records

Let the archive record be the line pair opened at `WDP_DERIVATION_DAG.md:23` and `:36`:

- core label: total 68, remaining 0, parts \((50, 18)\) under the names `PROVED_LEAN` and `DEFINITION`
- 151-label: total 151, remaining 0, parts \((114, 33, 2, 2)\) under `PROVED_LEAN`, `DEFINITION`, `ADMITTED_PRIMITIVE`, `SOURCE_RECORD`

Let the live record be `dag/derivations/06_wdp/README.md:6` and `:51`:

- total 151, buckets \((63, 88)\) under `DERIVED` and `OWED`
- status breakdown summing to 151, including `OPEN_PROOF_OBLIGATION` mapped to 40

## Arithmetic that does not identify them

\[
114+33+2+2 = 151, \qquad 63+88 = 151, \qquad 50+18 = 68.
\]

The status breakdown \(1+46+59+3+40+1+1 = 151\) is internal to the live sentence. It is not the archive tuple.

The records differ because \(0 \ne 88\) and \((114,33,2,2) \ne (63,88)\). Equal sums do not make the tuples equal.

## What Lean and Python exhibit

Lean does not equate the records. A sufficient obstruction is the pair of natural numbers already stored: archive remaining \(0\) and live owed \(88\), together with the two tuples above. No declaration should say those tuples are equal.

Python stores both labels, including the words `0 Remaining` and `OPEN_PROOF_OBLIGATION` 40, and asserts that the labels name different records. Asserting \(151 = 151\) is not that assertion.

## Countermodel

Identify the counts. Then the archive sentence "0 Remaining" would be the live sentence "88 `OWED`", and the live 40 `OPEN_PROOF_OBLIGATION` would be one of the archive status names. Neither substitution preserves the opened lines. That is the failed reading.

The kill does not itself prove that the underlying node-identifier sets are disjoint or equal. That comparison was not made. A stronger reading that names a bijection between the rows is a different claim and is not established by the inequality of the labels.
