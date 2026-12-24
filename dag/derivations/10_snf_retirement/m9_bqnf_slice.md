# Lean BQNF slice

Milestone m9. Date read: 2026-11-16, revised 2026-11-17. Comparison base: origin/main 2d0b4ca302e5de4a207d7a393d41955a83eb9a82.

The worktree Lean pin stays leanprover/lean4:v4.33.0 in lean-toolchain. The source package pin is leanprover/lean4:v4.35.0. The source package was not copied in bulk. The source lean-toolchain, lakefile.toml, lake-manifest.json, and lean4/.gitkeep are receipt rows and are not registered as modules. The library SnfRetirement is in the lakefile defaultTargets, so a plain `lake build` checks both modules.

Two modules. atlas/ANA-005-SMPLX/000_normal_forms/lean4/SnfRetirement/BqnfSlice.lean ports the seven Atlas.Bqnf theorems. atlas/ANA-005-SMPLX/000_normal_forms/lean4/SnfRetirement/ExternalBqnf.lean imports it and ports the external BQNF file: 21 theorems. The port renames the source structure Edge to Arrow (and the face fields e01, e12, e20 to a01, a12, a20), uses the slice's residual for the source repair_op and V3 for Cycle3Vertex, and keeps RepairExact carrying a potential as in the source. Where the source states a closed instance, the port states the general law: zero_defect_preserves for every circulation and extension flag, and the (SUM, COUNT) soundness theorems for every history rather than the fixed histories.

Nodes. All sit on band B-GEO and off rungs R1 through R7, each with one requires_admission link from OWE-01. Each lists code/rust/checks/checks_g03/bqnf_slice.rs under rust_modules.

- DER-10000 residual_zero_of_exact. exact_repair_vanishes is the same cancellation and is not a second node.
- DER-10001 circulation_of_coboundary. circulation_coboundary_zero is the same cancellation.
- DER-10002 nonzero_circulation_rules_out_potential (the source non_exact_circulation_unrepairable).
- DER-10003 d1_d0_of_declared_face.
- DER-10004 groupSum_append and insert_agrees_with_recomputed_group_sum.
- DER-10005 d1_d0_does_not_determine_group_sum. Its two conjuncts are independent: the second is a closed fact about two one-row lists.
- DER-10006 zero_defect_preserves.
- DER-10007 d1t_d0_cancellation, repair_composition, repair_identity, repair_preserves_d1t. Discharges OWE-4546.
- DER-10008 circulation_invariant_under_repairs. With DER-10002 it discharges OWE-3387.
- DER-10009 histories_share_mean_three, updated_means_distinct, report_insufficiency_scalar_mean. Discharges OWE-3389.
- DER-10010 listSum_append, extended_representation_separates_fibers, extended_insert_sound, extended_update_sound, extended_delete_sound, empty_sum_count_delete_is_refused. Discharges OWE-3388.
- DER-10011 exact_zero_circulation_is_not_the_zero_potential, balanced_defect_has_zero_circulation, zero_potential_does_not_cancel_balanced_defect, balanced_defect_is_exact. Discharges OWE-4547.
- DER-10012 obstruction_routes_to_extension, unextended_obstruction_retains_remainder. Discharges OWE-4548.

The six historical obligations OWE-3387, OWE-3388, OWE-3389, OWE-4546, OWE-4547 and OWE-4548 keep their ids and statements; their status_detail is now DISCHARGED_PROOF_OBLIGATION, their statements open with the discharging node, and an extends_to link runs from each discharging node.

distinct_of_witnessed_difference matches irrefl_witness_ne on DER-01 and is not restated.

Receipt paths: lean4/.gitkeep, ../../../fm/lean/lake-manifest.json, ../../../fm/lean/lakefile.toml, lean4/lean-toolchain, lean4/SimplexNf.lean, lean4/SimplexNf/Axioms.lean, lean4/SimplexNf/BqnfSlice.lean, lean4/SimplexNf/ExternalBqnf.lean.

The axiom report (axioms_report.txt, 28 theorems) stays inside propext and Quot.sound. Four theorems depend on no axioms.
