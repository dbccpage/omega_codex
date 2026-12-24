# DER-16117: Two binary fields are the exact price of three readings

- **Statement** Exactly the widths of at least two binary fields admit a surjective three-way reading of the words of that width. The two-field construction uses the carried pair quotient. An integer face value fixed by a reflection and sent to its negation by the same reflection is zero.
- **Holds On (Terms)** `S0_lean_core_host`.
- **Discharges / Extends** DER-29 supplies `pairToFin3`. DER-56 supplies the single-`Bool` obstruction used at width one. This node records that width threshold and the vanishing identity for OWE-06. It does not discharge OWE-06.
- **Counterexamples / Excluded Scope** countermodel: width one has two Boolean words, and each of the nine readings into three labels misses a label. obstructs: a single binary field supplying a surjective three-way reading. countermodel: face value `1` with swapped value `-1` meets the alternating equation and misses reflection invariance. obstructs: reading the vanishing identity as the claim that an alternating sign is zero without the reflection equation. Pair-formation and the oriented face sign stay owed terms on OWE-06.
- **Lean / Rust / Receipt Pointers** [Lean](../../../fm/lean/Math/WitnessedDifference/BinaryWindowCost.lean) · [Rust census](../../../code/rust/math/information_theory/succession/binary_window_cost.rs) · [test target](../../../code/rust/tests/spine/succession.rs) · [receipt](evidence/lean_receipts/der_16117.json)

## Census

`minimum_two_fields` states `ThreeReadings n ↔ 2 ≤ n`. A three-reading is a map from Boolean words of length `n` onto `Fin 3`.

The Rust census takes widths `0` through `16` as its comparison class and the width as its cost. Widths `0` and `1` are listed in full: one word and three maps at width `0`, two words and nine maps at width `1`, and every map misses a label. Widths `2` through `16` check the Lean padding: the first two fields go through `pairToFin3`, and the witness for a label is that pair followed by `n - 2` copies of `false`. This checks the construction on that class. It does not replace the Lean statement for every natural width.

`invariant_alternating_face_zero` states that if `read b a c = read a b c` and `read b a c = -read a b c`, then `read a b c = 0`. The census checks the integer identity `v = -v` if and only if `v = 0` for every integer from `-256` through `256`. On that class the value `1` is alternating against `-1` and is not reflection-invariant, so alternation alone does not force zero.

The Lean file has those two theorems. The receipt `der_16117.json` records Lean 4.33.0 with `propext` and `Quot.sound`. This note does not add a theorem, and it does not mark OWE-06 discharged.

## Atlas summary

Source: [der_16117_binary_window_cost.md](atlas_summaries/der_16117_binary_window_cost.md).

The Lean module `WitnessedDifference.BinaryWindowCost` states two results and no others.

`minimum_two_fields` says that Boolean words of width `n` admit a surjective reading onto three labels if and only if `n ≥ 2`. The reading in the positive direction sends the first two fields through the carried pair quotient `pairToFin3` and sends every shorter word to `0`. The witness for a label is that pair followed by `false` in the remaining fields.

`invariant_alternating_face_zero` says that an integer-valued ordered face reading which is unchanged by swapping its first two arguments, and which is also sent to its negation by that swap, has value `0`.

The Rust census is `code/rust/math/information_theory/succession/binary_window_cost.rs`, compiled by the existing test target `code/rust/tests/spine/succession.rs`.

- Task: hit three labels with one reading of the words of a fixed width. Comparison class: widths `0` through `16`. Cost: the width. Widths `0` and `1` have no such reading; the list is complete there (three maps, then nine). Widths `2` through `16` are hit by the pair-quotient padding. The Lean biconditional for every natural width stays with Lean.
- Task: decide when a reflection-invariant alternating integer coefficient is zero. Comparison class: integers from `-256` through `256`. The only value fixed by negation on that class is `0`. The pair `(1, -1)` is alternating and not invariant, so a nonzero alternating sign is not forced to zero by alternation alone.

OWE-06 remains a priced obligation. Pair-formation and the oriented face sign stay owed terms. The dossier is `dag/derivations/08_spine/der_16117_binary_window_cost.md`. The Lean receipt is `dag/derivations/08_spine/evidence/lean_receipts/der_16117.json`.
