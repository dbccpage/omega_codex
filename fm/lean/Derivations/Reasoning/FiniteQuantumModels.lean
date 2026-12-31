import Aleph.Sciences.Quantum.DerivationDagQMClosure

namespace Reasoning.GradeOne.FiniteQuantumModels

/-- A deterministic product table carrying one weight at its chosen pair. -/
def atPair (zero : α) (i j : Bool) (weight : α) (x y : Bool) : α :=
  if x = i && y = j then weight else zero

-- OWE-4424
theorem four_nonnegative_product_tables {α : Type} (zero : α) (add : α → α → α)
    (nonneg : α → Prop) (leftZero : ∀ a, add zero a = a)
    (rightZero : ∀ a, add a zero = a) (t : Bool → Bool → α)
    (positive : ∀ i j, nonneg (t i j)) :
    ∃ weights : Bool → Bool → α, (∀ i j, nonneg (weights i j)) ∧
      ∀ x y, add (add (atPair zero false false (weights false false) x y)
        (atPair zero false true (weights false true) x y))
        (add (atPair zero true false (weights true false) x y)
        (atPair zero true true (weights true true) x y)) = t x y := by
  refine ⟨t, positive, ?_⟩
  intro x y
  cases x <;> cases y <;> simp [atPair, leftZero, rightZero]

-- OWE-4425
theorem ds_qm094_everett_reduced_state_overlap_isometric_refinement_and_collapse_refutation :
    (type_of% @_root_.QuantumMechanics.DerivationDagQMClosure.ds_qm094_everett_reduced_state_overlap_isometric_refinement_and_collapse_refutation) :=
  @_root_.QuantumMechanics.DerivationDagQMClosure.ds_qm094_everett_reduced_state_overlap_isometric_refinement_and_collapse_refutation

-- OWE-4426
theorem ds_qm101_threshold_repair_image_monotonicity_and_nogo_suppression_corollary :
    (type_of% @_root_.QuantumMechanics.DerivationDagQMClosure.ds_qm101_threshold_repair_image_monotonicity_and_nogo_suppression_corollary) :=
  @_root_.QuantumMechanics.DerivationDagQMClosure.ds_qm101_threshold_repair_image_monotonicity_and_nogo_suppression_corollary

-- OWE-4430
theorem l1_qm122_leftover_mnc_eight_extra_finish_table_and_dilation_classifications :
    (type_of% @_root_.QuantumMechanics.DerivationDagQMClosure.l1_qm122_leftover_mnc_eight_extra_finish_table_and_dilation_classifications) :=
  @_root_.QuantumMechanics.DerivationDagQMClosure.l1_qm122_leftover_mnc_eight_extra_finish_table_and_dilation_classifications

-- OWE-4431
theorem fq_embedding_relativity_and_entropy_baker_dichotomy_closure :
    (type_of% @_root_.QuantumMechanics.DerivationDagQMClosure.fq_embedding_relativity_and_entropy_baker_dichotomy_closure) :=
  @_root_.QuantumMechanics.DerivationDagQMClosure.fq_embedding_relativity_and_entropy_baker_dichotomy_closure

-- OWE-4432
theorem fq_tensor_projection_rival_and_u1_connectedness_shadow_closure :
    (type_of% @_root_.QuantumMechanics.DerivationDagQMClosure.fq_tensor_projection_rival_and_u1_connectedness_shadow_closure) :=
  @_root_.QuantumMechanics.DerivationDagQMClosure.fq_tensor_projection_rival_and_u1_connectedness_shadow_closure

-- OWE-4435
theorem fq_entropy_purity_and_ds_qm034_051_cayley_clifford_witness :
    (type_of% @_root_.QuantumMechanics.DerivationDagQMClosure.fq_entropy_purity_and_ds_qm034_051_cayley_clifford_witness) :=
  @_root_.QuantumMechanics.DerivationDagQMClosure.fq_entropy_purity_and_ds_qm034_051_cayley_clifford_witness

-- OWE-4438
theorem wdp_growth_subcomplex_monotone_laws :
    (type_of% @_root_.QuantumMechanics.DerivationDagQMClosure.wdp_growth_subcomplex_monotone) ∧
    (type_of% @_root_.QuantumMechanics.DerivationDagQMClosure.wdp_two_simplex_attachment_preserves_phi1) :=
  ⟨@_root_.QuantumMechanics.DerivationDagQMClosure.wdp_growth_subcomplex_monotone,
   @_root_.QuantumMechanics.DerivationDagQMClosure.wdp_two_simplex_attachment_preserves_phi1⟩

-- OWE-4440
theorem ds_qm094_everett_relative_state_and_qm101_threshold_five_obligations :
    (type_of% @_root_.QuantumMechanics.DerivationDagQMClosure.ds_qm094_everett_relative_state_and_qm101_threshold_five_obligations) :=
  @_root_.QuantumMechanics.DerivationDagQMClosure.ds_qm094_everett_relative_state_and_qm101_threshold_five_obligations

-- OWE-4442
theorem pg_wdp_genesis_bridge_o03_o05_coherence_readout_and_standing_separation :
    (type_of% @_root_.QuantumMechanics.DerivationDagQMClosure.pg_wdp_genesis_bridge_o03_o05_coherence_readout_and_standing_separation) :=
  @_root_.QuantumMechanics.DerivationDagQMClosure.pg_wdp_genesis_bridge_o03_o05_coherence_readout_and_standing_separation

-- OWE-4444
theorem l1_gs001_and_wdp_ch08_replica_extensivity_vs_homogeneity :
    (type_of% @_root_.QuantumMechanics.DerivationDagQMClosure.l1_gs001_and_wdp_ch08_replica_extensivity_vs_homogeneity) :=
  @_root_.QuantumMechanics.DerivationDagQMClosure.l1_gs001_and_wdp_ch08_replica_extensivity_vs_homogeneity

-- OWE-4445
theorem fq_gap_tensor_uniqueness_min_vs_max_tensor_and_covariance :
    (type_of% @_root_.QuantumMechanics.DerivationDagQMClosure.fq_gap_tensor_uniqueness_min_vs_max_tensor_and_covariance) :=
  @_root_.QuantumMechanics.DerivationDagQMClosure.fq_gap_tensor_uniqueness_min_vs_max_tensor_and_covariance

-- OWE-4447
theorem fq_entropy_renyi_purity_dichotomy_and_qm122_six_import_drop_one_census :
    (type_of% @_root_.QuantumMechanics.DerivationDagQMClosure.fq_entropy_renyi_purity_dichotomy_and_qm122_six_import_drop_one_census) :=
  @_root_.QuantumMechanics.DerivationDagQMClosure.fq_entropy_renyi_purity_dichotomy_and_qm122_six_import_drop_one_census

-- OWE-4449
theorem ds_qm063_032_034_destructive_interference_and_cayley_vs_euler_norm :
    (type_of% @_root_.QuantumMechanics.DerivationDagQMClosure.ds_qm063_032_034_destructive_interference_and_cayley_vs_euler_norm) :=
  @_root_.QuantumMechanics.DerivationDagQMClosure.ds_qm063_032_034_destructive_interference_and_cayley_vs_euler_norm

-- OWE-4452
theorem l1_and_ds_imported_assumption_separation_certificates :
    (type_of% @_root_.QuantumMechanics.DerivationDagQMClosure.l1_and_ds_imported_assumption_separation_certificates) :=
  @_root_.QuantumMechanics.DerivationDagQMClosure.l1_and_ds_imported_assumption_separation_certificates

-- OWE-4454
theorem qm121_ladder_rungs_2_to_6_certificate :
    (type_of% @_root_.QuantumMechanics.DerivationDagQMClosure.qm121_ladder_rungs_2_to_6_certificate) :=
  @_root_.QuantumMechanics.DerivationDagQMClosure.qm121_ladder_rungs_2_to_6_certificate

-- OWE-4457
theorem qm030_ungraded_overcount_witness :
    (type_of% @_root_.QuantumMechanics.DerivationDagQMClosure.qm030_ungraded_overcount_witness) :=
  @_root_.QuantumMechanics.DerivationDagQMClosure.qm030_ungraded_overcount_witness

-- OWE-4458
theorem qm040_commutator_nonzero_and_trace_zero :
    (type_of% @_root_.QuantumMechanics.DerivationDagQMClosure.qm040_commutator_nonzero_and_trace_zero) :=
  @_root_.QuantumMechanics.DerivationDagQMClosure.qm040_commutator_nonzero_and_trace_zero

-- OWE-4459
theorem qm093_cochain_d1_d0_zero_laws :
    (type_of% @_root_.QuantumMechanics.DerivationDagQMClosure.qm093_cochain_d1_d0_zero) ∧
    (type_of% @_root_.QuantumMechanics.DerivationDagQMClosure.qm064_triangle_holonomy_gauge_invariant) :=
  ⟨@_root_.QuantumMechanics.DerivationDagQMClosure.qm093_cochain_d1_d0_zero,
   @_root_.QuantumMechanics.DerivationDagQMClosure.qm064_triangle_holonomy_gauge_invariant⟩

-- OWE-4460
theorem qm090_authority_firewall_zero_defect_iff :
    (type_of% @_root_.QuantumMechanics.DerivationDagQMClosure.qm090_authority_firewall_zero_defect_iff) :=
  @_root_.QuantumMechanics.DerivationDagQMClosure.qm090_authority_firewall_zero_defect_iff

-- OWE-4461
theorem qm110_111_lqg_gr_kinematical_witness :
    (type_of% @_root_.QuantumMechanics.DerivationDagQMClosure.qm110_111_lqg_gr_kinematical_witness) :=
  @_root_.QuantumMechanics.DerivationDagQMClosure.qm110_111_lqg_gr_kinematical_witness

-- OWE-4462
theorem qm212_majorana_clifford_relations :
    (type_of% @_root_.QuantumMechanics.DerivationDagQMClosure.qm212_majorana_clifford_relations) :=
  @_root_.QuantumMechanics.DerivationDagQMClosure.qm212_majorana_clifford_relations

-- OWE-4464
theorem traceObligation_append_laws :
    (type_of% @_root_.QuantumMechanics.DerivationDagQMClosure.traceObligation_append) ∧
    (type_of% @_root_.QuantumMechanics.DerivationDagQMClosure.declare_then_assert_cost_floor) :=
  ⟨@_root_.QuantumMechanics.DerivationDagQMClosure.traceObligation_append,
   @_root_.QuantumMechanics.DerivationDagQMClosure.declare_then_assert_cost_floor⟩

-- OWE-4465
theorem fq_u1_transport_n_torsion_and_sign_separation :
    (type_of% @_root_.QuantumMechanics.DerivationDagQMClosure.fq_u1_transport_n_torsion_and_sign_separation) :=
  @_root_.QuantumMechanics.DerivationDagQMClosure.fq_u1_transport_n_torsion_and_sign_separation

-- OWE-4466
theorem fq_gap_u1_circle_pythagorean_half_exponent_obstruction :
    (type_of% @_root_.QuantumMechanics.DerivationDagQMClosure.fq_gap_u1_circle_pythagorean_half_exponent_obstruction) :=
  @_root_.QuantumMechanics.DerivationDagQMClosure.fq_gap_u1_circle_pythagorean_half_exponent_obstruction

-- OWE-4467
theorem fq_qm207_231_finite_map_controls_master_certificate :
    (type_of% @_root_.QuantumMechanics.DerivationDagQMClosure.fq_qm207_231_finite_map_controls_master_certificate) :=
  @_root_.QuantumMechanics.DerivationDagQMClosure.fq_qm207_231_finite_map_controls_master_certificate

-- OWE-4469
theorem l1_gs001_replica_and_phi1_quotient_invariance :
    (type_of% @_root_.QuantumMechanics.DerivationDagQMClosure.l1_gs001_replica_and_phi1_quotient_invariance) :=
  @_root_.QuantumMechanics.DerivationDagQMClosure.l1_gs001_replica_and_phi1_quotient_invariance

-- OWE-4470
theorem fq_gap_stone_aliasing_and_real_embedding_conjugate :
    (type_of% @_root_.QuantumMechanics.DerivationDagQMClosure.fq_gap_stone_aliasing_and_real_embedding_conjugate) :=
  @_root_.QuantumMechanics.DerivationDagQMClosure.fq_gap_stone_aliasing_and_real_embedding_conjugate

-- OWE-4473
theorem genesis_to_wdp_bridge_preserves_and_reflects :
    (type_of% @_root_.QuantumMechanics.DerivationDagQMClosure.genesis_to_wdp_bridge_preserves_and_reflects) :=
  @_root_.QuantumMechanics.DerivationDagQMClosure.genesis_to_wdp_bridge_preserves_and_reflects

end Reasoning.GradeOne.FiniteQuantumModels
