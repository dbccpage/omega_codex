# G28

AuthorityEffect: None. Reader 2, Team 3. Equal sums do not identify the five 14/5 objects.

## What the parties can check

The five objects are:

1. The Q2 correlator tuple `(3/5, 3/5, 4/5, −4/5)`.
2. The constant-loss isotropic score: loss `3/20` on every setting, table score `14/5`.
3. The section 19.11 correlator tuple `(4/5, 4/5, 4/5, −2/5)`.
4. The two integer inequalities `14 * 14 < 8 * 25` and `14 > 2 * 5`, kept as two statements.
5. The Wigner correlator tuple `(3/5, 4/5, 4/5, −3/5)`.

Objects 1, 3, and 5 are the three correlator tuples. They are pairwise unequal. Each has CHSH sum `14/5`. They can share that sum. Sharing it does not make them one object.

Object 2 shares the numeral `14/5` as a table score and does not share the shape of a correlator tuple. Object 4 does not mention a correlator. The first inequality compares `196` and `200`. The second compares `14` and `10`, because `2 * 5 = 10`. The source writes the second as `(14 : Int) > 2 * 5`. That is the same integer comparison as `14 > 10`, and it is still not the comparison `196 < 200`. The two inequalities stay two statements. Folding them into one conjunction does not turn the conjunction into a 4-tuple, a table score, or a density matrix.

No Pauli product is formed in this packet. The sums are the CHSH combination on tuples that are already written down.

## Terms

The parties share rational arithmetic, the CHSH combination `e00 + e01 + e10 − e11`, coordinatewise equality of 4-tuples, and the two integer comparisons as separate propositions. A proposition is not a tuple. A score is not a tuple. Terms are the shared rows required for this distinction to count. They are not a quantum representation.

## What the check does not support

The check does not support identifying any two of the five objects because each can be parked next to `14/5` or next to a cleared form of that fraction. It does not support reading `14 * 14 < 8 * 25` as a density matrix, as `ρ`, or as the sixteen Q2 cells. It does not support reading `chsh(1, 1, 1, −1) = 4` as the quantum bound. It does not attain `2√2` and does not select the Born rule.

`14 > 2 * 5` says a scaled numerator sits above the classical number `2` after clearing the denominator `5`. It does not say which tuple produced the numerator. The PR value `4` is also above `2`, and `4 * 4 > 8`, so "above 2" is not this pair of inequalities either.

## Sources opened

- `fm/lean/Math/WitnessedDifference/ReconstructionClassification.lean`, lines 1–4 and 20–23 (the two `decide` theorems, and the header that the general rational positivity/Tsirelson operator theorem is not mechanized in that file).
- `fm/lean/Archive/RationalChshGluing.lean`, lines 178 and 293–294.
- `atlas/archive/001_witnessed_difference_programme/witnessed_difference_programme.md`, lines 7880–7886.
- `atlas/archive/001_witnessed_difference_programme/evidence/q2_reconstruction_package_receipt.json`, lines 15–20 and 39.
- `code/rust/sciences/physics/quantum_physics/verification/quantum_import_finite_maps/finite_qm_expressibility_and_measurement.rs`, lines 1041–1042.
- `documentation/grok_passes/grok_passes_5_plus_results.md`, lines 22, 47, and 127.
