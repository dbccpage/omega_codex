# DER-16117: Rust census of the binary-window cost

The Lean module `WitnessedDifference.BinaryWindowCost` states two results and no others.

`minimum_two_fields` says that Boolean words of width `n` admit a surjective reading onto three labels if and only if `n ≥ 2`. The reading in the positive direction sends the first two fields through the carried pair quotient `pairToFin3` and sends every shorter word to `0`. The witness for a label is that pair followed by `false` in the remaining fields.

`invariant_alternating_face_zero` says that an integer-valued ordered face reading which is unchanged by swapping its first two arguments, and which is also sent to its negation by that swap, has value `0`.

The Rust census is `code/rust/math/information_theory/succession/binary_window_cost.rs`, compiled by the existing test target `code/rust/tests/spine/succession.rs`.

- Task: hit three labels with one reading of the words of a fixed width. Comparison class: widths `0` through `16`. Cost: the width. Widths `0` and `1` have no such reading; the list is complete there (three maps, then nine). Widths `2` through `16` are hit by the pair-quotient padding. The Lean biconditional for every natural width stays with Lean.
- Task: decide when a reflection-invariant alternating integer coefficient is zero. Comparison class: integers from `-256` through `256`. The only value fixed by negation on that class is `0`. The pair `(1, -1)` is alternating and not invariant, so a nonzero alternating sign is not forced to zero by alternation alone.

OWE-06 remains a priced obligation. Pair-formation and the oriented face sign stay owed terms. The dossier is `dag/derivations/08_spine/der_16117_binary_window_cost.md`. The Lean receipt is `dag/derivations/08_spine/evidence/lean_receipts/der_16117.json`.
