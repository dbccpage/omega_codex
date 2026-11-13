# DER-338 · Minimum repair with a hidden chord

Fix the four outer bits and the editable-edge mask of [DER-337](editable_chord_square.md).
The hidden chord has two possible bits. A deterministic decoder chooses a
permitted flip set from its report. It must attain the minimum number of flips
for each completion.

The two completions have the same finite minimum exactly when their visible
side parities differ and each side has an editable outer edge. The shared
minimum is one. For every mask, the sets of successful edits for the two
completions are disjoint because a fixed edit adds the same face-parity changes
to both completions.

If both completions are feasible, a report admits a decoder that returns a
minimum edit exactly when it separates them. Reading the chord or either
full face parity separates them. Outer parity is invariant under changing the
chord bit, and the minimum cost is constant on each equal-minimum pair.
Exactly two distinct report values are needed on a fixed feasible pair.

- [DAG JSON, node DER-338](../../../dag/derivation_dag.json) and [written derivation](../../../dag/derivations/03_finite_obstruction/der_338_hidden_chord_square.md).
- Lean [`HiddenChordSquare`](../../../lean4/WitnessedDifference/HiddenChordSquare.lean) proves `equal_finite_cost_iff`, `no_common_edit`, `observation_resolves_iff`, and `one_bit_observations`. The [receipt](../../../lean4/WitnessedDifference/HiddenChordSquare.verification.json) records per-theorem axioms within `propext` and `Quot.sound`.
- Rust [`test_editable_chord_square`](../../../code/rust/checks/checks_g08/tests/test_editable_chord_square.rs) compares the parity calculation and the [Lean census](../../../lean4/HiddenChordSquareCensus.lean) with direct vertex-label search on both completions of all 512 visible-record and mask pairs. Both completions are feasible in 392 pairs, including 144 equal-minimum pairs.
- [Archived Atlas source](../../finite_obstruction_calculus/local_green_global_red/hidden_chord_square.md).
