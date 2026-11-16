# Lean BQNF slice

Milestone m9. Date read: 2026-11-16. Comparison base: b5b912bc70c2239dc96226c8404f0730475d2ff4.

The worktree Lean pin stays leanprover/lean4:v4.33.0 in lean-toolchain. The source package pin is leanprover/lean4:v4.35.0. The source package was not copied in bulk. The source lean-toolchain, lakefile.toml, lake-manifest.json, and lean4/.gitkeep are receipt rows and are not registered as modules.

DER-10000 through DER-10006 sit on band B-GEO and off rungs R1 through R7. Each has one requires_admission edge from OWE-01. That edge is an admission edge and does not place the node on a rung. No edge leaves these nodes, so none of them sits on a spine path.

DER-10000 is residual_zero_of_exact. exact_repair_vanishes is the same residual cancellation and is not a second node. DER-10001 is circulation_of_coboundary. circulation_coboundary_zero is the same 3-cycle cancellation. DER-10002 is nonzero_circulation_rules_out_potential. The repair-invariance form stays on OWE-3387. DER-10003 is d1_d0_of_declared_face. The triangle form d1_d0_cancellation and the repair composition, identity, and d1 preservation laws stay on OWE-4546. DER-10004 is groupSum_append together with insert_agrees_with_recomputed_group_sum. The (SUM, COUNT) fibre separation and the empty-delete refusal stay on OWE-3388. DER-10005 is d1_d0_does_not_determine_group_sum. DER-10006 is zero_defect_preserves in the external return route. The balanced defect with zero circulation that the zero potential does not cancel stays on OWE-4547. The extension route and the retained remainder stay on OWE-4548. Scalar-mean histories stay on OWE-3389.

distinct_of_witnessed_difference matches irrefl_witness_ne. DER-102 states pointed initiality, not that separation, so the receipt links to DER-01, the node that carries irrefl_witness_ne. This milestone does not restate that separation.

OWE-3387, OWE-3388, OWE-3389, OWE-4546, OWE-4547, and OWE-4548 were not edited.

A result that exists only on this branch was not on origin/main at b5b912bc70c2239dc96226c8404f0730475d2ff4.

Receipt paths: lean4/.gitkeep, lean4/lake-manifest.json, lean4/lakefile.toml, lean4/lean-toolchain, lean4/SimplexNf.lean, lean4/SimplexNf/Axioms.lean, lean4/SimplexNf/BqnfSlice.lean, lean4/SimplexNf/ExternalBqnf.lean.

The axiom report stays inside propext and Quot.sound. zero_defect_preserves depends on no axioms.
