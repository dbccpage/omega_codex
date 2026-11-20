# Formal sources for the Everett archive

The two archived papers cite finite results about readouts and records. For example, two inputs with identical path weights can have different readouts after mixing. The theorem about a decoder on the image of a report states when the output can be recovered from that report. These results use specified amplitudes, readout maps or equivalence relations. The physical interpretation remains an additional choice. [Measurement archive](everett_measurement_archive.md)

The source index locates six foundation manuscripts by byte identity in Omega. It also compares the named TFQM DAG nodes at the November 1 revision used by the double-slit research receipt and at the migration pin. The abbreviated `DS-QM094` has one matching node at each revision, `DS-QM094-EVERETT-RELATIVE-STATE-CONTACT`. One status changes. The earlier DAG marks `L1-IMP-COMPLEX-FIELD` as `CONDITIONAL` and the migration pin marks it `PROVED_LEAN`. The statement still supplies the real, complex or quaternionic matrix-carrier restriction and the composite dimension condition. The retained registry statements distinguish computational checks, conditional results, imported structure and formal proofs. [Manuscripts, DAG snapshots and theorem statements](everett_proof_sources.json)

The dedicated target lists the ten cited modules and seven local dependencies, with Lean 4.35.0 and the pinned TFQM Mathlib revision. Each module's score-file digest matches its source. The table distinguishes an explicit empty axiom list from a missing per-declaration report. A matching report requires both the fully qualified name and the SHA-256 of the pinned module. This pass searched the TFQM campaign receipts and ran zero Lean builds. [Lean target](../../../../lean4/tfqm_everett_sources/lakefile.toml)

One example where that distinction matters is `phase_damping_coherence_three_steps`. Its source states that twice the real off-diagonal entry after three damping steps equals (3/5)³. The Rust measurement test independently obtains 27/250 for that entry. The structured axiom table in the historical receipt lists a different declaration. The module build output in that same receipt explicitly reports `propext`, `Classical.choice` and `Quot.sound` for the three-step damping theorem. [Rust replay](../../../../code/rust/tests/tfqm_everett/measurement.rs)

| Declaration | Historical axiom report |
|---|---|
| [`HilbertWalk.PhaseFiber.relative_phase_in_fiber`](../../../../lean4/PhaseFiber.lean#L44) | [`Quot.sound`](../../evidence/lean_receipts/lean_replay_campaign_finite_qm_core.json) |
| [`SuperpositionQuotientFiber.fiber_exceeds_global_gauge_orbit`](../../../../lean4/QuotientFiber.lean#L53) | No matching report in the scanned receipt directory |
| [`Superposition.beam_splitter_interference_expansion`](../../../../lean4/Superposition.lean#L64) | No matching report in the scanned receipt directory |
| [`Superposition.sorkin_third_order_interference_vanishes`](../../../../lean4/Superposition.lean#L96) | No matching report in the scanned receipt directory |
| [`InterferenceNonL1Resource.deficit_eq_cross_term`](../../../../lean4/InterferenceDeficit.lean#L33) | [`Quot.sound`, `propext`](../../evidence/lean_receipts/lean_replay_campaign_finite_qm_structure.json) |
| [`InterferenceNonL1Resource.L1_cannot_compute_interference`](../../../../lean4/InterferenceDeficit.lean#L46) | [Empty list](../../evidence/lean_receipts/lean_replay_campaign_finite_qm_structure.json) |
| [`HilbertWalk.InterferenceNonDescent.no_descent_through_fiber`](../../../../lean4/InterferenceNonDescent.lean#L48) | [`Quot.sound`](../../evidence/lean_receipts/lean_replay_campaign_finite_qm_core.json) |
| [`HilbertWalk.InterferenceNonDescent.mix_separates`](../../../../lean4/InterferenceNonDescent.lean#L35) | [Empty list](../../evidence/lean_receipts/lean_replay_campaign_finite_qm_core.json) |
| [`PhaseBlindFiber.no_descent`](../../../../lean4/PhaseBlindFiber.lean#L124) | [`Classical.choice`, `Quot.sound`, `propext`](../../evidence/lean_receipts/pfp_batch01_lean_replay.json) |
| [`ReportFiberDescent.unique_decoder_iff`](../../../../lean4/ReportFiberDescent.lean#L9) | [`Classical.choice`, `Quot.sound`](../../evidence/lean_receipts/campaign_pgw-wdp-bridge-report-fiber-observer_lean_replay.json) |
| [`ReportFiberDescent.postprocess_obstruction`](../../../../lean4/ReportFiberDescent.lean#L29) | [Empty list](../../evidence/lean_receipts/campaign_pgw-wdp-bridge-report-fiber-observer_lean_replay.json) |
| [`BornRedundancy.descent_compatible_iff_row_sparse`](../../../../lean4/BornRedundancy.lean#L299) | [`Quot.sound`, `propext`](../../evidence/lean_receipts/lean_replay_campaign_l1_to_l2.json) |
| [`HilbertWalk.RationalSector.rational_finegraining_exists`](../../../../lean4/RationalSector.lean#L26) | [Empty list](../../evidence/lean_receipts/lean_replay_campaign_finite_qm_dynamics.json) |
| [`HilbertWalk.RationalSector.witness_poly_has_no_candidate_rational_root`](../../../../lean4/RationalSector.lean#L73) | [Empty list](../../evidence/lean_receipts/lean_replay_campaign_finite_qm_dynamics.json) |
| [`FiniteQFTAndGravity.phase_damping_coherence_three_steps`](../../../../lean4/FiniteQFTAndGravity.lean#L524) | [`propext`, `Classical.choice`, `Quot.sound`](../../evidence/lean_receipts/lean_replay_campaign_finite_qcd.json) |
