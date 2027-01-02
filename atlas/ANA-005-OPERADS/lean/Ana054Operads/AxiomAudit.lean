import Init
import OmegaEngine.Moscow.Operads
import Ana054Operads.Crosswalk
import Ana054Operads.PlanarGraftSystem
import Ana054Operads.SymmetricOperadSpec
import Ana054Operads.Foundations
import Ana054Operads.WorkflowSkeleton

/-!
# ANA-054-OPERADS — axiom audit for the staged Lean glue

AuthorityEffect: None. authorized_by: None.

`#print axioms` for every theorem added by the crosswalk, for the graft-system
instance, for the Moscow owner theorems underneath, and for every repaired
theorem/countermodel in `Ana054Operads.Foundations` (R01–R10).
Target footprint: ⊆ {propext, Quot.sound}; no `sorryAx`, no custom axioms,
no `Classical.choice`.
-/

open Ana054Operads

-- Crosswalk checks (proof term = the named owner declaration in each case).
#print axioms Crosswalk.check_colour_cardinality
#print axioms Crosswalk.check_arity_def
#print axioms Crosswalk.check_wellformed_bool_iff
#print axioms Crosswalk.check_terms_combine_assoc
#print axioms Crosswalk.check_identity_arity
#print axioms Crosswalk.check_identity_output
#print axioms Crosswalk.check_identity_wellformed
#print axioms Crosswalk.check_identity_not_spoofed
#print axioms Crosswalk.check_graft_leaf_left
#print axioms Crosswalk.check_graft_leaf_right
#print axioms Crosswalk.check_graft_output
#print axioms Crosswalk.check_graft_none_of_oob
#print axioms Crosswalk.check_graft_none_of_mismatch
#print axioms Crosswalk.check_composeAt_ok_sound
#print axioms Crosswalk.check_graft_seq_assoc
#print axioms Crosswalk.check_graft_par_assoc
#print axioms Crosswalk.check_normalize_left_unit
#print axioms Crosswalk.check_normalize_graft_left_unit
#print axioms Crosswalk.check_normalize_graft_right_unit
#print axioms Crosswalk.check_refines_iff_erase
#print axioms Crosswalk.check_erase_preserves_graft
#print axioms Crosswalk.check_erase_preserves_seq_assoc
#print axioms Crosswalk.check_erase_preserves_par_assoc
#print axioms Crosswalk.check_inputperm_id_comp
#print axioms Crosswalk.check_inputperm_comp_id
#print axioms Crosswalk.check_inputperm_comp_assoc
#print axioms Crosswalk.check_inputperm_inv_comp
#print axioms Crosswalk.check_inputperm_comp_inv
#print axioms Crosswalk.check_routeInputs_id
#print axioms Crosswalk.check_routeInputs_comp
#print axioms Crosswalk.check_graftReindexed_equivariant
#print axioms Crosswalk.check_graftReindexed_seq_assoc
#print axioms Crosswalk.check_graftReindexed_par_assoc

-- The instantiated planar graft system.
#print axioms moscowPlanarGraftSystem

-- Owner theorems underneath.
#print axioms OmegaEngine.Moscow.Operads.graftAt_seq_assoc
#print axioms OmegaEngine.Moscow.Operads.graftAt_par_assoc
#print axioms OmegaEngine.Moscow.Operads.normalize_graftAt_left_unit
#print axioms OmegaEngine.Moscow.Operads.normalize_graftAt_right_unit
#print axioms OmegaEngine.Moscow.Operads.Subcolours.eraseTree_preserves_graftAt
#print axioms OmegaEngine.Moscow.Operads.WolandSwarm.graftReindexed_equivariant_and_wellTyped

-- Foundational theorems and finite countermodels (ANA-005-OPERADS, R01–R10).
#print axioms Foundations.skill_apply_sound
#print axioms Foundations.sound_not_implies_progress_or_total
#print axioms Foundations.sound_not_implies_domain_safe
#print axioms Foundations.sound_not_implies_refusal_correct
#print axioms Foundations.bare_post_witness_can_violate_preserves
#print axioms Foundations.skill_compose_joint_witness_sound
#print axioms Foundations.skill_compose_wellTyped
#print axioms Foundations.invariant_preserved_under_composition
#print axioms Foundations.compose_three_stage_custody
#print axioms Foundations.role_common_representation_pattern
#print axioms Foundations.role_common_representation_rule_iff
#print axioms Foundations.HList.splitAppend_append
#print axioms Foundations.HList.append_splitAppend
#print axioms Foundations.evalTree_identity_left
#print axioms Foundations.graftAt_to_graftWit
#print axioms Foundations.evalTree_graftWit
#print axioms Foundations.evalTree_graftAt
#print axioms Foundations.mem_treeTerms_graftAt
#print axioms Foundations.mem_treeTermsList_graftChildren
#print axioms Foundations.evalTree_unary_graft_eq_composeSkill
#print axioms Foundations.planar_compose_sound
#print axioms Foundations.planar_graft_preserves_slice_and_contractive
#print axioms Foundations.skillApprox_locally_sound
#print axioms Foundations.skillExactCertify_locally_sound
#print axioms Foundations.hidden_intermediate_obligation_breaks_composite
#print axioms Foundations.local_valid_rules_globally_incompatible
#print axioms Foundations.local_valid_trees_violate_global_slice
#print axioms Foundations.prohibitionRule_iff_not_forbidden
#print axioms Foundations.claimRefutation_refutes_universal
#print axioms Foundations.rule_violation_vs_refutation_distinct
#print axioms Foundations.detection_does_not_imply_repair
#print axioms Foundations.detector_cleared_wellTyped_non_unique
#print axioms Foundations.rename_clears_detector_leaves_obstruction
#print axioms Foundations.antipattern_context_dependent
#print axioms Foundations.anti_after_helpful_nonempty_countermodel
#print axioms Foundations.anti_helpful_recognizer_overlap_nonempty
#print axioms Foundations.lossy_detector_no_recovery_involution
#print axioms Foundations.anti_involution_and_removal_countermodels
#print axioms Foundations.obstruction_iff_transfer
#print axioms Foundations.obstruction_descends_realized_fiber_iff
#print axioms Foundations.obstruction_factors_of_fiber_constant_with_section
#print axioms Foundations.obstruction_pair_blocks_descent
#print axioms Foundations.faithful_subcolour_erasure_preserves_graft
#print axioms Foundations.lossy_repr_breaks_witness_transfer
#print axioms Foundations.antibody_two_signal_and_treg_scoping
#print axioms Foundations.treg_threshold_is_supplied_policy
#print axioms Foundations.cannot_admit_without_independent_verification
#print axioms Foundations.consensus_fixture_pr_insufficient_witness
#print axioms Foundations.admitted_always_authority_none
#print axioms Foundations.cannot_admit_same_producer_verifier
#print axioms Foundations.cannot_admit_identical_fixtures
#print axioms Foundations.cannot_admit_stale_candidate
#print axioms Foundations.provenance_admitted_always_authority_none

-- Workflow skeletons (PR #2020, repaired).
#print axioms WorkflowOutcome.agg_refused_left
#print axioms WorkflowOutcome.obl_refused_left
#print axioms WorkflowOutcome.obl_refused_right
#print axioms WorkflowOutcome.obl_discharged
#print axioms WorkflowOutcome.obl_never_promotes_unknown_to_absence
#print axioms WorkflowOutcome.obl_unit_left
#print axioms WorkflowOutcome.obl_unit_right
#print axioms WorkflowOutcome.agg_unit_left
#print axioms WorkflowOutcome.seqExec_unit_left
#print axioms WorkflowOutcome.obl_assoc
#print axioms WorkflowOutcome.agg_assoc
#print axioms WorkflowOutcome.seqExec_assoc
#print axioms WorkflowOutcome.seqExec_refused_left
#print axioms WorkflowOutcome.seqExec_unknown_left
#print axioms WorkflowOutcome.seqExec_of_discharged
#print axioms counterexample_witnessed_candidate_unknown_verification
#print axioms counterexample_two_refusals
#print axioms counterexample_local_success_global_unresolved
#print axioms summarize_omits_demand
#print axioms counterexample_two_demands
#print axioms summarize_two_demands_absence
#print axioms guardedGraft_none_of_guard_false
#print axioms guardedGraft_output
#print axioms guardedGraft_and
#print axioms MutationKill.sensitive
#print axioms mutationKill_guard_removed
#print axioms hostCheck_sound
#print axioms hostCheck_refuses_wrong_det
#print axioms receiptBinding_of_recompute
#print axioms no_binding_of_digest_mismatch
#print axioms planning_pipeline_unresolved_verification
#print axioms summarize_deterministic
#print axioms keysUnique_accepts_distinct
#print axioms keysUnique_refuses_duplicate
#print axioms keysUnique_iff
