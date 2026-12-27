import NormalFormsCore

namespace Reasoning.FiniteNormalFormObligations

-- OWE-4368
theorem bqnf_zero_defect_preserves : type_of% @NormalForms.bqnf_zero_defect_preserves :=
  @NormalForms.bqnf_zero_defect_preserves

theorem bqnf_exact_defect_repairs : type_of% @NormalForms.bqnf_exact_defect_repairs :=
  @NormalForms.bqnf_exact_defect_repairs

theorem non_destructive_deletion_preserves_extremum : type_of% @NormalForms.non_destructive_deletion_preserves_extremum :=
  @NormalForms.non_destructive_deletion_preserves_extremum

theorem destructive_deletion_without_cochain_forces_recompute : type_of% @NormalForms.destructive_deletion_without_cochain_forces_recompute :=
  @NormalForms.destructive_deletion_without_cochain_forces_recompute

theorem deleted_extremum_route (q : NormalForms.PriorityQueueCochain) :
    NormalForms.non_invertible_aggregate_repair_routing { deleted_is_extremum := true, cochain := some q } =
      (if q.has_elements then NormalForms.BQNFTerminalRoute.Repair else .Recompute) := by
  rfl

-- OWE-4369
theorem post_deletion_max (xs ys : List Nat)
    (h : NormalForms.extremum2Cochain xs = NormalForms.extremum2Cochain ys) :
    NormalForms.maxL (NormalForms.eraseMax xs) = NormalForms.maxL (NormalForms.eraseMax ys) :=
  congrArg Prod.snd h

-- OWE-4370
theorem quantile_within_tolerance_repairs : type_of% @NormalForms.quantile_within_tolerance_repairs :=
  @NormalForms.quantile_within_tolerance_repairs

theorem quantile_exceeding_tolerance_forces_recompute : type_of% @NormalForms.quantile_exceeding_tolerance_forces_recompute :=
  @NormalForms.quantile_exceeding_tolerance_forces_recompute

theorem empty_quantile_sketch_forces_recompute : type_of% @NormalForms.empty_quantile_sketch_forces_recompute :=
  @NormalForms.empty_quantile_sketch_forces_recompute

theorem missing_quantile_sketch_forces_recompute : type_of% @NormalForms.missing_quantile_sketch_forces_recompute :=
  @NormalForms.missing_quantile_sketch_forces_recompute

-- OWE-4371
theorem observer_leq_refl : type_of% @NormalForms.observer_leq_refl :=
  @NormalForms.observer_leq_refl

theorem observer_leq_trans : type_of% @NormalForms.observer_leq_trans :=
  @NormalForms.observer_leq_trans

theorem scope_firewall_precedence : type_of% @NormalForms.scope_firewall_precedence :=
  @NormalForms.scope_firewall_precedence

theorem missing_evidence_conservative_invalidation : type_of% @NormalForms.missing_evidence_conservative_invalidation :=
  @NormalForms.missing_evidence_conservative_invalidation

theorem sla_budget_step_routing_fresh : type_of% @NormalForms.sla_budget_step_routing_fresh :=
  @NormalForms.sla_budget_step_routing_fresh

theorem sla_budget_step_routing_stale : type_of% @NormalForms.sla_budget_step_routing_stale :=
  @NormalForms.sla_budget_step_routing_stale

-- OWE-4372
theorem hodge_orthogonal_decomposition : type_of% @NormalForms.hodge_orthogonal_decomposition :=
  @NormalForms.hodge_orthogonal_decomposition

-- OWE-4373
theorem bssnf_gauge_sign_elimination : type_of% @NormalForms.bssnf_gauge_sign_elimination :=
  @NormalForms.bssnf_gauge_sign_elimination

-- OWE-4374
theorem micnf_involutive_cancellation : type_of% @NormalForms.micnf_involutive_cancellation :=
  @NormalForms.micnf_involutive_cancellation

-- OWE-4375
theorem zfnf_rational_duality_gap_zero : type_of% @NormalForms.zfnf_rational_duality_gap_zero :=
  @NormalForms.zfnf_rational_duality_gap_zero

theorem zfnf_positive_gap_escalates : type_of% @NormalForms.zfnf_positive_gap_escalates :=
  @NormalForms.zfnf_positive_gap_escalates

-- OWE-4376
theorem eqnf_kernel_quotient_invariance : type_of% @NormalForms.eqnf_kernel_quotient_invariance :=
  @NormalForms.eqnf_kernel_quotient_invariance

-- OWE-4377
theorem chase_partition_refinement_preserves_distinguished_row : type_of% @NormalForms.chase_partition_refinement_preserves_distinguished_row :=
  @NormalForms.chase_partition_refinement_preserves_distinguished_row

theorem chase_monotonicity_distinguished_row_exists : type_of% @NormalForms.chase_monotonicity_distinguished_row_exists :=
  @NormalForms.chase_monotonicity_distinguished_row_exists

end Reasoning.FiniteNormalFormObligations
