# U0 to Everettian QM

program_id: everettian-qm
role: program

This is a reading line over the folder's relative-state route. It is separate from the double-slit program and from the dynamics program. It does not supply the derivation the folder README refuses.

## Start

The shared U0 comparison is the pair of maps D: X → X → R and Z: R → Prop in [virtual work from primitive difference](../ana_001_to_dynamics/virtual_work_from_difference.md). N(x, y) := Z(D(x, y)) is the zero test. A mark and that zero test do not, in this folder, produce complex amplitudes, the exponent 2, a tensor product, or a partial trace.

The Everett notes start once those structures are imported. [everett_from_weights_math_only.md](../ana_001_to_everettian_qm/everett_from_weights_math_only.md) labels complex amplitudes, the exponent 2, unitary mixing, the tensor product, the partial trace, and the prediction map's trace rule as imports. The folder statement of the bound is in [the package README](../archive/README.md) and is repeated below. The route that the notes do trace is weights, then amplitudes, then records, then relative states, and then the question whether worlds are required.

The two-route reading is the one in [the Everett folder README](../ana_001_to_everettian_qm/README.md): two routes, one exit, and a record. Each strip is a fresh run of the same two-route experiment. An unread path record suppresses interference at the exit. In an ideal reversible experiment, controlling every record permits a joint test that reveals the coherence again. Loss of contrast in the exit counts alone has several possible causes.

## Steps

1. Phase-blind weights. A weight is a point w of the probability simplex. The lift π sends a normalized complex vector c to w_i = |c_i|^2. The note records that the exponent is not selected by the weight algebra. Linear mixing that preserves normalization and still interferes is stated only for exponent 2, and that selection is conditional on linearity and norm preservation, both imports. The real dimension count in the note says the relative phases are invisible to w.

2. Mixing, and the failure of a weight-only update. For a unitary U, the readout P_k = |(Uc)_k|^2 splits into a function of the weights plus a pairwise cross term that depends on relative phase. The two alternatives c_± = (1, ±1) / √2 have the same weights and different readouts under the Hadamard. No function of w reproduces both. The note's fiber criterion says a report answers a question exactly when equal reports give equal answers. Row-sparsity is the boundary: descent through the square report holds exactly when every row has at most one nonzero entry. The added data are the pairwise relative phases. The third-order Sorkin combination vanishes.

3. Two-route records. Write Ψ = Σ_i c_i |i⟩ ⊗ |E_i⟩ with record overlaps G_ij = ⟨E_j|E_i⟩. The reduced state on the system multiplies the off-diagonal c_i conjugate(c_j) by G_ij, and the diagonal entries remain the weights for every G. For two alternatives the interference term carries the overlap. A perfect record, G = I, makes the readout a function of the weights alone: the interference term of the mixing expansion is multiplied by G_ij = 0. The note separates that fact from collapse. For an orthogonal record the relative phase is absent from the system reduced state and retained in the joint state, and a joint observable recovers it. Conditioning on an eraser outcome restores fringes inside each subensemble; the sum of the subensembles stays flat.

4. Relative states, with no further import beyond the isometry the note already uses. Measurement from a ready record state is the isometry |i⟩ ⊗ |E_0⟩ ↦ |i⟩ ⊗ |E_i⟩. The state of E relative to |i⟩, for c_i ≠ 0, is |E_i⟩. Including an observer who reads the record gives Ψ' = Σ_i c_i |i⟩ |E_i⟩ |O_i⟩. Each term is an eigenvector of the record observable Σ_i i |O_i⟩⟨O_i| with one definite value. No term records every i at once. A local observable on the system alone misses the cross terms once the observer states are orthogonal. Orthogonal records suffice for the same suppression. The joint state still carries the phase, as in the decoherence-versus-collapse calculation.

5. Refinement preserves the parent weight. Branch counting reproduces the Born weights exactly when a finite equal-weight fine-graining exists, which the note gives for rational weights and refuses for the exhibited irrational pair ((5 + √5) / 10, (5 − √5) / 10). The note says this blocks naive branch counting and does not refute Everett. The decomposition into terms is not canonical: the same vector is Σ |i⟩|i⟩ / √2 in the computational basis and in the |±⟩ basis. Record orthogonality is what the note uses to pick terms, and it is stated as approximate.

6. Worlds. Let W be the predicate that every term c_i |i⟩ |E_i⟩ |O_i⟩ with c_i ≠ 0 is an actual world. The note's prediction map Pred sends a state, a unitary, and a measurement to the trace probabilities. W is not an argument of Pred, so adjoining W and adjoining its negation leave Pred unchanged. That is a statement about the formula. Worlds are not needed and not excluded. The note's own negative list matches that verdict: no refutation of W, no proof that W is the only consistent reading, no derivation of the branch measure from branch structure, and no exact preferred basis. [where_to_contest_multiverse_realism.md](../ana_001_to_everettian_qm/where_to_contest_multiverse_realism.md) says you can decline the reading and you cannot refute it: the world-predicate is not an argument of the trace, and relabelling the terms as worlds adds no prediction. The audit sentence in [everett_draft_audit.md](../ana_001_to_everettian_qm/everett_draft_audit.md) is the same verdict: collapse is not needed for the predictions; worlds are not needed and not excluded.

## Terms

Parties to this line agree on the imported objects the Everett note marks as imports: complex amplitudes, the exponent 2, unitary mixing, the tensor product, the partial trace, factorization of system, record, and observer, stable orthogonal records, and the trace form of Pred. The relative-state step uses a nonzero coefficient and the displayed isometry. The worlds verdict uses only whether W appears in the arguments of Pred.

The two-route sheets add the ideal-control terms named in the Everett README: a preparation, a measurement rule, and a reversible record. Probabilities at the dark exit are part of that sheet's stated content. They are not recomputed here.

Agent-level notions are not arguments of Pred. The note gives them the same status as W: they change no prediction.

## Checked and paper

Rows tagged derived in the Everett note are numerically checked by [check_everett.py](../ana_001_to_everettian_qm/check_everett.py), as that note's header states. The unequal-weight fringe scan, the weighted trace distance, and the rational unitary dilation of the dephasing channel are in [test_measurement_boundaries.py](../ana_001_to_everettian_qm/test_measurement_boundaries.py). The Everett README points at the native Rust checks in [measurement.rs](../../../code/rust/tests/tfqm_everett/measurement.rs). This program does not rerun those checks.

The reduced-state formula is a written derivation in the note under the imported tensor and partial-trace structure. The note says the DAG node for that contact is computationally checked, and that its Lean item is a literal identity, so the note does not label the general formula as a kernel theorem. Kernel names in the note's evidence table belong to the repositories that note cites. They are not rerun here.

The worlds sentence is a statement about the formula of Pred, which the note tags as derived from that formula. It is not a physical trial and not a refutation.

## Bound

This program does not derive Born probabilities, Everett's interpretation, Bell correlations, or physical laws from marks alone.

The relative-state route is what the folder provides. Marks alone do not derive Everett's interpretation. Worlds are not needed and not excluded, and this program does not close either side. The historical sentence in [start_here.md](../archive/start_here.md) stays in place. This program is new text beside that package.

The double-slit account, including the three non-establishments for that experiment, is the separate double-slit program.

## Sources

- [virtual_work_from_difference.md](../ana_001_to_dynamics/virtual_work_from_difference.md), U0 comparison
- [everett/README.md](../ana_001_to_everettian_qm/README.md), two-route records
- [everett_from_weights_math_only.md](../ana_001_to_everettian_qm/everett_from_weights_math_only.md), §§0–7
- [everett_draft_audit.md](../ana_001_to_everettian_qm/everett_draft_audit.md), worlds verdict
- [where_to_contest_multiverse_realism.md](../ana_001_to_everettian_qm/where_to_contest_multiverse_realism.md)
- [check_everett.py](../ana_001_to_everettian_qm/check_everett.py)
- [test_measurement_boundaries.py](../ana_001_to_everettian_qm/test_measurement_boundaries.py)
- [measurement.rs](../../../code/rust/tests/tfqm_everett/measurement.rs)
