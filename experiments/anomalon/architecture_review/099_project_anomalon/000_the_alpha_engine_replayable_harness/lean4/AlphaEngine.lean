import AlphaEngine.Grades
import AlphaEngine.Kernel
import AlphaEngine.Phases
import AlphaEngine.Branch
import AlphaEngine.Lift
import BoundedAgency
import VerticalIntegration

#print axioms AlphaEngine.Branch.selected_sub_ties
#print axioms AlphaEngine.Branch.fabricated_never_selected
#print axioms AlphaEngine.Branch.branch_record_grade
#print axioms AlphaEngine.Branch.branch_cannot_support_derivation
#print axioms AlphaEngine.Branch.recordChoice_leaves_regime
#print axioms AlphaEngine.Lift.attach_bd_self
#print axioms AlphaEngine.Lift.omega_is_boundary_after_attach
#print axioms AlphaEngine.Lift.attach_bd_other
#print axioms AlphaEngine.Lift.bsum_attach_of_not_mem
#print axioms AlphaEngine.Lift.d2_zero_new_cell
#print axioms AlphaEngine.Lift.replay_single
#print axioms AlphaEngine.Lift.replay_nil

#print axioms AlphaEngine.Grades.representation_cannot_support_derivation
#print axioms AlphaEngine.Grades.derivation_supports_representation
#print axioms AlphaEngine.Grades.equal_grade_supports
#print axioms AlphaEngine.Grades.supports_iff_rank_le
#print axioms AlphaEngine.Grades.supports_trans
#print axioms AlphaEngine.Kernel.supply_no_op
#print axioms AlphaEngine.Kernel.replay_nil
#print axioms AlphaEngine.Kernel.replay_supply_nil
#print axioms AlphaEngine.Kernel.admitDatum_mem
#print axioms AlphaEngine.Kernel.admitDatum_already_admitted
#print axioms AlphaEngine.Kernel.admitForm_zero
#print axioms AlphaEngine.Kernel.admitInst_unknown
#print axioms AlphaEngine.Kernel.admitInst_unknown_on_empty
#print axioms AlphaEngine.Kernel.admitInst_arity_mismatch
#print axioms AlphaEngine.Kernel.admitInst_args_oob
#print axioms AlphaEngine.Kernel.admitRuleAll_unknown
#print axioms AlphaEngine.Kernel.admitRuleAll_unknown_on_empty
#print axioms AlphaEngine.Kernel.impose_not_lt
#print axioms AlphaEngine.Kernel.impose_not_strict
#print axioms AlphaEngine.Kernel.impose_j_not_lt
#print axioms AlphaEngine.Kernel.impose_oob_on_empty
#print axioms AlphaEngine.Kernel.replay_cons
#print axioms AlphaEngine.Kernel.replay_singleton
#print axioms AlphaEngine.Kernel.replay_two
#print axioms AlphaEngine.Kernel.replay_short_two_data
#print axioms AlphaEngine.Kernel.replay_readmit_short
#print axioms AlphaEngine.Phases.proposal_record_leaves_regime
#print axioms AlphaEngine.Phases.unauthorized_apply_eq_none
#print axioms AlphaEngine.Phases.authorized_supply_still_noop
#print axioms AlphaEngine.Phases.granted_applyAuthorized_eq_step?

#print axioms X303BoundedAgency.viability_preservation
#print axioms X303BoundedAgency.causal_action_selection_soundness
#print axioms X303BoundedAgency.state_preservation_on_refusal
#print axioms X303BoundedAgency.fuel_monotonicity
#print axioms X303BoundedAgency.licensed_action_preserves_viability
#print axioms X303BoundedAgency.zero_unilateral_authority

#print axioms X310VerticalIntegration.end_to_end_commutation
#print axioms X310VerticalIntegration.pipeline_preservation
#print axioms X310VerticalIntegration.spacelike_non_signaling_preservation
#print axioms X310VerticalIntegration.refusal_pipeline_preservation
#print axioms X310VerticalIntegration.codec_roundtrip_identity
#print axioms X310VerticalIntegration.tvd_non_signaling_exact_zero
#print axioms X310VerticalIntegration.arity_mismatch_not_wellFormed
#print axioms X310VerticalIntegration.grounding_firewall_soundness
#print axioms X310VerticalIntegration.solve_primal_sound
#print axioms X310VerticalIntegration.solve_dual_sound
#print axioms X310VerticalIntegration.farkas_duality_soundness
