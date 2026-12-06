# G22. `(14*14) < 8*(5*5)`

AuthorityEffect: None. Side draft under `grok/team_3_bell/proposals/G22/`. It does not discharge a DAG row, a register row, or a frozen archive sentence.

## Terms

The parties share two positive integers, `14` and `5`, and the integer comparison

`14 * 14 < 8 * (5 * 5)`.

No correlator row, no state, and no square root is an input. The check has force only for this comparison.

## What the parties can check

Compute both sides: `14 * 14 = 196` and `5 * 5 = 25`, so `8 * 25 = 200`. Then `196 < 200`.

Clearing a positive denominator gives the same comparison in the rationals. `(14/5)^2 = 196/25` and `8 = 200/25`, so `(14/5)^2 < 8` if and only if `196 < 200`. The archived integer statement of this shape is `rational_quantum_witness_bound` at `C:\Users\a343o\source\repos\omega_codex_1\atlas\archive\001_witnessed_difference_programme\lean4\WitnessedDifference\ReconstructionClassification.lean` lines 20–21. The comment on line 20 bundles this comparison with `14/5 > 2`. The theorem on line 21 does not. This sheet is only line 21's comparison. It does not import that file.

The header at lines 1–3 of that file says the general rational positivity and Tsirelson operator theorem is not mechanized there.

## What the check does not support

- It does not support a Hilbert product. The integers are not correlators, and they are not traces.
- It does not support naming `√2` or `2√2`. The numeral `8` becomes `(2√2)^2` only if a square-root term is added. This sheet does not add it.
- It does not support Tsirelson attainment. A strict integer gap under `8` is not the existence of a model whose combination equals `2√2`. It is also not membership in a quantum set. Monograph §19.11, at `C:\Users\a343o\source\repos\omega_codex_1\atlas\archive\001_witnessed_difference_programme\witnessed_difference_programme.md` lines 7885–7886, says a value below `2√2` does not by itself place a model in the quantum set.
- It does not support Born uniqueness.
- It does not support the other integer comparison `14 > 2*5`. A squared gap and a gap above `2` are different statements. See the countermodel.
- It does not identify the Q2 row, the Wigner row, the §19.11 row, or the constant-loss isotropic score. Those objects are not integer comparisons. Equal talk of the numeral `14/5` does not make a proposition into a 4-tuple.
