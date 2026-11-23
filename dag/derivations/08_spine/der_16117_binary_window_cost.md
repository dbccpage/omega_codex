# DER-16117: Two binary fields are the exact price of three readings

- **Statement** Exactly the widths of at least two binary fields admit a surjective three-way reading of the words of that width. The two-field construction uses the carried pair quotient. An integer face value fixed by a reflection and sent to its negation by the same reflection is zero.
- **Holds On (Terms)** `S0_lean_core_host`.
- **Discharges / Extends** DER-29 supplies `pairToFin3`. DER-56 supplies the single-`Bool` obstruction used at width one. This node records that width threshold and the vanishing identity for OWE-06. It does not discharge OWE-06.
- **Counterexamples / Excluded Scope** countermodel: width one has two Boolean words, and each of the nine readings into three labels misses a label. obstructs: a single binary field supplying a surjective three-way reading. countermodel: face value `1` with swapped value `-1` meets the alternating equation and misses reflection invariance. obstructs: reading the vanishing identity as the claim that an alternating sign is zero without the reflection equation. Pair-formation and the oriented face sign stay owed terms on OWE-06.
- **Lean / Rust / Receipt Pointers** [Lean](../../../lean4/WitnessedDifference/BinaryWindowCost.lean) · [Rust census](../../../code/rust/src/spine/succession/binary_window_cost.rs) · [test target](../../../code/rust/tests/spine/succession.rs) · [receipt](evidence/lean_receipts/der_16117.json)

## Census

`minimum_two_fields` states `ThreeReadings n ↔ 2 ≤ n`. A three-reading is a map from Boolean words of length `n` onto `Fin 3`.

The Rust census takes widths `0` through `16` as its comparison class and the width as its cost. Widths `0` and `1` are listed in full: one word and three maps at width `0`, two words and nine maps at width `1`, and every map misses a label. Widths `2` through `16` check the Lean padding: the first two fields go through `pairToFin3`, and the witness for a label is that pair followed by `n - 2` copies of `false`. This checks the construction on that class. It does not replace the Lean statement for every natural width.

`invariant_alternating_face_zero` states that if `read b a c = read a b c` and `read b a c = -read a b c`, then `read a b c = 0`. The census checks the integer identity `v = -v` if and only if `v = 0` for every integer from `-256` through `256`. On that class the value `1` is alternating against `-1` and is not reflection-invariant, so alternation alone does not force zero.

The Lean file has those two theorems. The receipt `der_16117.json` records Lean 4.33.0 with `propext` and `Quot.sound`. This note does not add a theorem, and it does not mark OWE-06 discharged.
