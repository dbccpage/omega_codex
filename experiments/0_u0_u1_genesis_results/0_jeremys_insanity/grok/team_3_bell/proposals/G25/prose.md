# G25. The Wigner sum is `14/5`, and the tuple is not the Q2 tuple

AuthorityEffect: None. Side draft under `grok/team_3_bell/proposals/G25/`. It does not discharge a DAG row, a register row, or a frozen archive sentence.

## Terms

The parties share two ordered 4-tuples of rationals and one combination rule, `E00 + E01 + E10 - E11`.

- Q2 data: `(3/5, 3/5, 4/5, -4/5)`.
- Wigner data: `(3/5, 4/5, 4/5, -3/5)`.

The check adds the second row and compares the rows as ordered tuples. It does not build either row from operators.

## What the parties can check

`3/5 + 4/5 + 4/5 - (-3/5) = 3/5 + 4/5 + 4/5 + 3/5 = 14/5`.

Clearing the positive denominator, `3 + 4 + 4 - (-3) = 14`.

The tuples differ as ordered 4-tuples because the second components differ: `3/5 ≠ 4/5`. They agree at the first component, both `3/5`. Agreement of one coordinate is not equality of the tuples. Difference of the tuples is not difference of every coordinate.

The Wigner 4-tuple is the value asserted at `C:\Users\a343o\source\repos\omega_codex_1\code\rust\sciences\physics\quantum_physics\verification\quantum_import_finite_maps\finite_qm_expressibility_and_measurement.rs` line 1041, and the sum `14/5` is asserted at line 1042. A separate Rust line, `C:\Users\a343o\source\repos\omega_codex_1\code\rust\wdp\dag_witnesses.rs` lines 453–455, adds `3/5 + 4/5 + 4/5 - (-3/5)` and compares the sum with `14/5`, with no operators in that addition. This sheet is that addition plus the tuple comparison. It is not the trace block at lines 611–616 of the expressibility file.

The operator strings in that file at lines 598–605 are a different recipe from the Q2 note's `B1 = (3Z - 4X)/5`. This sheet does not multiply either recipe. The recorded tuples already differ, so the sheets are not identified by the shared sum `14/5`.

## What the check does not support

- It does not support a Hilbert product. No 16-by-16 matrix from the Wigner block is multiplied here, and no Pauli matrix from the Q2 note is multiplied here.
- It does not support reading the Rust flag `wf_respects_tsirelson_quantum_bound` at line 1045 as Tsirelson attainment. The flag is set at line 621 by `s_wf_sq < 8`. That is a squared gap of the same shape as `196 < 200`. A gap under `8` is not attainment of `2√2`, and it is not a proof of the quantum set.
- It does not support Born uniqueness.
- It does not support identifying either tuple with §19.11 `(4/5, 4/5, 4/5, -2/5)`, with the constant loss `3/20`, or with the two integer comparisons `14*14 < 8*(5*5)` and `14 > 2*5`.
- Equal sums do not identify the models. Both tuples combine to `14/5`, and the tuples are not equal.
