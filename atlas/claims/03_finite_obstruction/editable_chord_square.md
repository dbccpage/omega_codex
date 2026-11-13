# DER-342 · Minimum repair on the editable chord-square

Fix the square of DER-133 with two triangular faces sharing a chord. Give each
of its five edges a bit and supply a mask of edges whose bits may be flipped.
The task is to find an edit after which each edge bit is the XOR of its two
vertex labels. The comparison class is every subset of permitted edges and the
cost is the number of flips.

A fitting vertex labeling exists exactly when both face parities are zero.
The three edge types toggle the first parity, the second parity, or both.
Thus the minimum is zero at zero defect, one when an editable edge toggles
exactly the nonzero defect, and two when that type is unavailable and both
other types are available. The remaining cases are infeasible.

The two faces admit separate repairs while the whole graph is infeasible
exactly when only the chord is editable and the initial face parities differ.
At parities `(1, 0)`, allowing the chord and one outer edge of the second
face gives a minimum of two flips. Either permitted first flip breaks the
initially flat second face.

- [DAG JSON, node DER-342](../../../dag/derivation_dag.json) and [written derivation](../../../dag/derivations/03_finite_obstruction/der_342_editable_chord_square.md).
- Lean [`EditableChordSquare`](../../../lean4/WitnessedDifference/EditableChordSquare.lean) proves `assembles_iff_vertex_labels`, `minimumCost_spec`, `local_false_green_iff`, and `repair_requires_breaking_flat_face`. The [receipt](../../../lean4/WitnessedDifference/EditableChordSquare.verification.json) records per-theorem axioms within `propext` and `Quot.sound`.
- Rust [`test_editable_chord_square`](../../../code/rust/checks/checks_g08/tests/test_editable_chord_square.rs) checks all 1,024 assignment–mask pairs against direct vertex-label search. It also compares the [Lean census](../../../lean4/EditableChordSquareCensus.lean) to that baseline.
- [Archived Atlas source](../../finite_obstruction_calculus/local_green_global_red/editable_chord_square.md).
