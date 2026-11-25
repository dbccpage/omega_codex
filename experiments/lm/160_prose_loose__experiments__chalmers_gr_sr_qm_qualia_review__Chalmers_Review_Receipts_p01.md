# prose bundle for loose/experiments/chalmers_gr_sr_qm_qualia_review/Chalmers_Review_Receipts

Part 1. Unique sources: 25.

## `experiments/chalmers_gr_sr_qm_qualia_review/Chalmers_Review_Receipts/Chalmers_Review_Receipts/README.md`

- original: `experiments/chalmers_gr_sr_qm_qualia_review/Chalmers_Review_Receipts/Chalmers_Review_Receipts/README.md`
- sha256: `85bb596826704e721485855b0cf0f35577696cb4b7b4b4f1bd060069bb3b4f0b`
- words: 374

```markdown
# Chalmers correctness and synthesis review receipts

Review date: November 25, 2026.

Start with Chalmers_Correctness_and_Synthesis_Review.md.

## Contents

- sources/: all 17 supplied files, copied without content changes.
- review/: three independent Lean audit modules (17 additional theorem declarations) and the exact Python physics recheck.
- evidence/: source SHA-256 manifest, original compilation receipt, exact physics recheck receipt, and compiler logs.
- run_lean_audit.py: reproduces compilation without changing the sources or the archived evidence.

## Scope

The review independently compiled all twelve supplied Lean files with Lean 4.33.0:
286 public theorem declarations, zero errors, zero warnings. Printed axiom
inventories stay within propext and Quot.sound.

The referenced archived FiniteProjection.lean, original Python and Rust suites,
DAG modules, and original repository package gate were not supplied and are not
included or represented as independently rechecked.

The independent review modules establish interpretive limits and a corrected
SR endpoint example; they are not patches to the submitted files.

## Reproduce Lean checks

Install the official Lean 4.33.0 release, then run from any directory:

    python3 run_lean_audit.py --lean /absolute/path/to/lean-4.33.0-linux/bin/lean

If the correct lean executable is already on PATH:

    python3 run_lean_audit.py

New logs and object files are written to reproduction-results/, leaving the
archived evidence unchanged.

## Reproduce exact physics checks

The recorded environment used Python 3.12.14 and SymPy 1.14.0.
With SymPy available:

    python3 review/physics_exact_recheck.py

The generated JSON is written beside that script; the archived review-run
receipt remains in evidence/physics_exact_recheck.json.

The script checks operator-level GHZ ideal/loss probabilities, all eight ZZX
postmeasurement branches, and the hidden-cut discrimination spectrum and
Breidbart measurement attainment. The analytic general-measurement bound is
explained in the report. This host computation does not enlarge the formal
coverage of any submitted Lean theorem.

## Review source entry points

- ReggeExistenceAudit.lean: positive stiffness and identical loads do not ensure
  an integer equilibrium at a fixed denominator; the source theorem correctly
  assumes one already exists.
- SRAdmissibilityAudit.lean: original SR witness has invalid stored duration;
  a valid endpoint-only witness pair gives a repair; unrestricted records do
  not enforce quantum probability bounds.
- PresenceAudit.lean: certified-case trichotomy is conditional; external bridge
  flags do not establish noncircularity; the enacted predicate ignores the
  controller; changing encounter flags changes the selected presence value
  without changing public trace.

No original source file was modified. No repository changes, PR comments, or
external messages were posted.


```

## `experiments/chalmers_gr_sr_qm_qualia_review/Chalmers_Review_Receipts/Chalmers_Review_Receipts/evidence/lean_compilation_receipt.json`

- original: `experiments/chalmers_gr_sr_qm_qualia_review/Chalmers_Review_Receipts/Chalmers_Review_Receipts/evidence/lean_compilation_receipt.json`
- sha256: `d1ad09629407af8118b6d176d6294fe883609c5c8e15045c6b4c1917b8918dd5`
- words: 2005

```json
{
  "lean_version": "Lean (version 4.33.0, x86_64-unknown-linux-gnu, commit d8b18978322de05a8f3dba51ef03cf5461676c17, Release)",
  "files": [
    {
      "file": "ChalmersCore.lean",
      "sha256": "487c4be0d434f23a44ea7f912516cc976693bccb66c2ba2e0842fe299bfd88fa",
      "returncode": 0,
      "seconds": 2.47,
      "public_theorems": 5,
      "axiom_lines": [
        "'Chalmers.Core.core_schema_fiber_constancy_iff' does not depend on any axioms",
        "'Chalmers.Core.core_mRefl_108_transition_count' depends on axioms: [propext]",
        "'Chalmers.Core.core_enacted_carrier_pi_shadow_commutation_and_erasure' depends on axioms: [propext]",
        "'Chalmers.Core.core_publicly_grounded_bridge_preserves_null_lifts' does not depend on any axioms",
        "'Chalmers.Core.core_qualia_stalk_schema_and_encounter_terms' depends on axioms: [propext]"
      ],
      "warnings": 0,
      "errors": []
    },
    {
      "file": "ContinuingCorrectionJunction.lean",
      "sha256": "a974ac0cf015c9fbb8661beeb8c4217cdaccc77f47c9e7004c8ea28e3599bfe2",
      "returncode": 0,
      "seconds": 1.96,
      "public_theorems": 21,
      "axiom_lines": [
        "'Chalmers.ContinuingCorrectionJunction.local_identity_iff' does not depend on any axioms",
        "'Chalmers.ContinuingCorrectionJunction.reading_iff_answer' does not depend on any axioms",
        "'Chalmers.ContinuingCorrectionJunction.path_has_one_junction' depends on axioms: [propext]",
        "'Chalmers.ContinuingCorrectionJunction.disjoint_has_no_junction' does not depend on any axioms",
        "'Chalmers.ContinuingCorrectionJunction.fin3_no_fixed_point_free_involution' depends on axioms: [propext]",
        "'Chalmers.ContinuingCorrectionJunction.fin3_no_surjective_equivariant_split' depends on axioms: [propext]",
        "'Chalmers.ContinuingCorrectionJunction.pathFill_not_end_exchange_equivariant' depends on axioms: [propext]",
        "'Chalmers.ContinuingCorrectionJunction.fin3_census_27_8_4_0' depends on axioms: [propext]",
        "'Chalmers.ContinuingCorrectionJunction.split_with_return_characterizes_anchored_four_to_two' does not depend on any axioms",
        "'Chalmers.ContinuingCorrectionJunction.look2_flip_swaps_return_copy_bit' does not depend on any axioms",
        "'Chalmers.ContinuingCorrectionJunction.bool_pair_256_equivariant_census' does not depend on any axioms",
        "'Chalmers.ContinuingCorrectionJunction.bool_pair_split_report_minimal_four_to_two' does not depend on any axioms",
        "'Chalmers.ContinuingCorrectionJunction.look1_to_look2_junction_inherits_obstruction_on_fixed_verdict' depends on axioms: [propext,",
        "'Chalmers.ContinuingCorrectionJunction.two_look_junction_uncurried_half_score_vs_carried_locus' depends on axioms: [propext,",
        "'Chalmers.ContinuingCorrectionJunction.rim_live_access_vs_occluded_replay_and_motor_recoil_separation' depends on axioms: [propext]",
        "'Chalmers.ContinuingCorrectionJunction.continuing_correction_gate_separates_from_static_homeostat' does not depend on any axioms",
        "'Chalmers.ContinuingCorrectionJunction.self_audit_identifies_faultZ_without_repairing_active_policy' does not depend on any axioms",
        "'Chalmers.ContinuingCorrectionJunction.repair_from_audit_beats_always_direct_and_audit_blind_on_varied_warrant' does not depend on any axioms",
        "'Chalmers.ContinuingCorrectionJunction.lifted_trace_projects_to_base' does not depend on any axioms",
        "'Chalmers.ContinuingCorrectionJunction.two_look_junction_dark_copy_product_invariant' depends on axioms: [propext]",
        "'Chalmers.ContinuingCorrectionJunction.bit_coupled_readout_breaks_dark_copy_parity' does not depend on any axioms"
      ],
      "warnings": 0,
      "errors": []
    },
    {
      "file": "GhzBellSeparation.lean",
      "sha256": "1c1ba296afeb22bcc295ef5f1ec15f3de2a4cdb7b4fb4d0452d0dcf43c72f2ba",
      "returncode": 0,
      "seconds": 4.51,
      "public_theorems": 39,
      "axiom_lines": [
        "'Chalmers.GhzBellSeparation.strategy_conditions_match_target_parity' does not depend on any axioms",
        "'Chalmers.GhzBellSeparation.all_local_strategies_count' does not depend on any axioms",
        "'Chalmers.GhzBellSeparation.all_local_strategies_complete' depends on axioms: [propext]",
        "'Chalmers.GhzBellSeparation.all_local_strategies_bounded_bool' does not depend on any axioms",
        "'Chalmers.GhzBellSeparation.local_strategy_wins_le_three' does not depend on any axioms",
        "'Chalmers.GhzBellSeparation.local_strategy_three_attained' does not depend on any axioms",
        "'Chalmers.GhzBellSeparation.no_local_strategy_wins_all_four' does not depend on any axioms",
        "'Chalmers.GhzBellSeparation.sequential_travelling_probe_wins_all_four' does not depend on any axioms",
        "'Chalmers.GhzBellSeparation.weighted_strategy_wins_le_three_mul' does not depend on any axioms",
        "'Chalmers.GhzBellSeparation.weighted_strategy_wins_int_le_three_mul' depends on axioms: [propext]",
        "'Chalmers.GhzBellSeparation.weighted_convex_ghz_bound' depends on axioms: [propext]",
        "'Chalmers.GhzBellSeparation.weighted_convex_ghz_bound_int' depends on axioms: [propext]",
        "'Chalmers.GhzBellSeparation.QSqrt2.sqrt2_sq' does not depend on any axioms",
        "'Chalmers.GhzBellSeparation.QSqrt2.add_comm' depends on axioms: [propext]",
        "'Chalmers.GhzBellSeparation.QSqrt2.add_assoc' depends on axioms: [propext]",
        "'Chalmers.GhzBellSeparation.QSqrt2.add_left_neg' depends on axioms: [propext]",
        "'Chalmers.GhzBellSeparation.QSqrt2.mul_comm' depends on axioms: [propext]",
        "'Chalmers.GhzBellSeparation.QSqrt2.mul_one' depends on axioms: [propext]",
        "'Chalmers.GhzBellSeparation.QSqrt2.left_distrib' depends on axioms: [propext, Quot.sound]",
        "'Chalmers.GhzBellSeparation.QSqrt2.is_non_neg_iff_cases' depends on axioms: [propext]",
        "'Chalmers.GhzBellSeparation.two_d_axis_involution' does not depend on any axioms",
        "'Chalmers.GhzBellSeparation.two_breidbart_axis_involution' does not depend on any axioms",
        "'Chalmers.GhzBellSeparation.ghz_quantum_correlators_and_numerator' does not depend on any axioms",
        "'Chalmers.GhzBellSeparation.sqrt2_gt_one' does not depend on any axioms",
        "'Chalmers.GhzBellSeparation.ghz_quantum_exceeds_local_bound' does not depend on any axioms",
        "'Chalmers.GhzBellSeparation.ghz_cue_branch_parity_and_dephasing_control' does not depend on any axioms",
        "'Chalmers.GhzBellSeparation.fixed_ports_three_quarters' does not depend on any axioms",
        "'Chalmers.GhzBellSeparation.fixed_port_mixture_three_quarters' depends on axioms: [propext, Quot.sound]",
        "'Chalmers.GhzBellSeparation.revealed_cut_hits_unity' does not depend on any axioms",
        "'Chalmers.GhzBellSeparation.clock_carries_zero_cue_bias' does not depend on any axioms",
        "'Chalmers.GhzBellSeparation.hidden_cut_clock_hierarchy' does not depend on any axioms",
        "'Chalmers.GhzBellSeparation.strict_two_hop_probe_wins_all_four' does not depend on any axioms",
        "'Chalmers.GhzBellSeparation.blocked_two_hop_probe_reduces_to_local_bound' does not depend on any axioms",
        "'Chalmers.GhzBellSeparation.ghz_zzx_setting_erases_cue_sign' does not depend on any axioms",
        "'Chalmers.GhzBellSeparation.s_blind_two_hop_probe_bounded_by_three_quarters' depends on axioms: [propext, Quot.sound]",
        "'Chalmers.GhzBellSeparation.missed_click_fallback_offset_vs_fair_attenuation' depends on axioms: [propext, Quot.sound]",
        "'Chalmers.GhzBellSeparation.ghz_deterministic_zero_fallback_loss_reversal_and_threshold' does not depend on any axioms",
        "'Chalmers.GhzBellSeparation.ghz_asymmetric_zero_fallback_closed_form_and_cue_invariance' depends on axioms: [propext,",
        "'Chalmers.GhzBellSeparation.state_dependent_loss_breaks_fair_fallback_attenuation' depends on axioms: [propext,"
      ],
      "warnings": 0,
      "errors": []
    },
    {
      "file": "ManyShadowsUnifiedCarrier.lean",
      "sha256": "8dd433de9839b042784a6d3c7839c4e363e94b1b75437f8ab0b8a1bc5dbddfba",
      "returncode": 0,
      "seconds": 0.48,
      "public_theorems": 16,
      "axiom_lines": [
        "'Chalmers.ManyShadowsUnifiedCarrier.pi_concrete_inhabited_and_well_typed' depends on axioms: [propext]",
        "'Chalmers.ManyShadowsUnifiedCarrier.four_shadows_share_local_global_obstruction' depends on axioms: [propext]",
        "'Chalmers.ManyShadowsUnifiedCarrier.obstructions_use_stripped_local_projections' depends on axioms: [propext]",
        "'Chalmers.ManyShadowsUnifiedCarrier.mind_locus_write_preserves_qm_nosignaling' depends on axioms: [propext]",
        "'Chalmers.ManyShadowsUnifiedCarrier.local_frame_regauging_preserves_qm_visibility_and_mind_trace' depends on axioms: [propext]",
        "'Chalmers.ManyShadowsUnifiedCarrier.ghz_and_reflective_separation_coexist_on_pi' depends on axioms: [propext]",
        "'Chalmers.ManyShadowsUnifiedCarrier.disjoint_causal_swap_commutes_across_all_shadows' depends on axioms: [propext]",
        "'Chalmers.ManyShadowsUnifiedCarrier.drop_qm_phase_collapses_to_local_ceiling' does not depend on any axioms",
        "'Chalmers.ManyShadowsUnifiedCarrier.drop_sr_causal_collapses_proper_time_asymmetry' does not depend on any axioms",
        "'Chalmers.ManyShadowsUnifiedCarrier.erase_gr_connection_loses_holonomy_and_readout_recovery' depends on axioms: [propext]",
        "'Chalmers.ManyShadowsUnifiedCarrier.drop_mind_locus_write_collapses_freshness_retention' does not depend on any axioms",
        "'Chalmers.ManyShadowsUnifiedCarrier.n2_no_terms_free_all_shadow_isomorphism' depends on axioms: [propext]",
        "'Chalmers.ManyShadowsUnifiedCarrier.pi_kraus_product_lift_preserves_all_branch_weights' does not depend on any axioms",
        "'Chalmers.ManyShadowsUnifiedCarrier.pi_kraus_factors_iff_full_selective_trace_invariant' does not depend on any axioms",
        "'Chalmers.ManyShadowsUnifiedCarrier.pi_kraus_event_factors_iff_event_invariant' does not depend on any axioms",
        "'Chalmers.ManyShadowsUnifiedCarrier.pi_kraus_example_factors_and_leak_controls' depends on axioms: [propext]"
      ],
      "warnings": 0,
      "errors": []
    },
    {
      "file": "EnactedProcessCalculus.lean",
      "sha256": "04bdc0472e58bd94fa0962559facf32904df51149ff5703512443d16c7a27044",
      "returncode": 0,
      "seconds": 6.98,
      "public_theorems": 43,
      "axiom_lines": [
        "'Chalmers.EnactedProcessCalculus.gaussInt_ext' does not depend on any axioms",
        "'Chalmers.EnactedProcessCalculus.gVec4_ext' does not depend on any axioms",
        "'Chalmers.EnactedProcessCalculus.gMat4_ext' does not depend on any axioms",
        "'Chalmers.EnactedProcessCalculus.cnotQW_involutive' does not depend on any axioms",
        "'Chalmers.EnactedProcessCalculus.cnotQW_eq_conjMat4' depends on axioms: [propext]",
        "'Chalmers.EnactedProcessCalculus.cnot_echo_endpoint_identity_and_intermediate_collision' depends on axioms: [propext,",
        "'Chalmers.EnactedProcessCalculus.disjoint_swap_preserves_incidence_and_channel' depends on axioms: [propext]",
        "'Chalmers.EnactedProcessCalculus.walsh_summand_cancellation_not_enacted_occurrence' does not depend on any axioms",
        "'Chalmers.EnactedProcessCalculus.phase_echo_actual_vs_projected_gap' does not depend on any axioms",
        "'Chalmers.EnactedProcessCalculus.branch_flag_preserves_visibility_vs_which_way_erasure' depends on axioms: [propext]",
        "'Chalmers.EnactedProcessCalculus.clock_record_visibility_exact_angles' does not depend on any axioms",
        "'Chalmers.EnactedProcessCalculus.rindler_vs_schwarzschild_static_hold_clock_collision' does not depend on any axioms",
        "'Chalmers.EnactedProcessCalculus.c5_bell_local_ceiling_four_vs_quantum_six' depends on axioms: [propext, Quot.sound]",
        "'Chalmers.EnactedProcessCalculus.backward_closure_stabilizes_le_codim' depends on axioms: [propext]",
        "'Chalmers.EnactedProcessCalculus.backward_closure_plateau_permanent_and_minimal' depends on axioms: [propext]",
        "'Chalmers.EnactedProcessCalculus.adaptive_tree_leaf_prob_agrees_on_invariant_closure' does not depend on any axioms",
        "'Chalmers.EnactedProcessCalculus.two_qubit_cnot_pullback_exits_local_subspace' does not depend on any axioms",
        "'Chalmers.EnactedProcessCalculus.two_qubit_selective_measurement_separates_unitary_only_blind_pair' does not depend on any axioms",
        "'Chalmers.EnactedProcessCalculus.mMul_assoc' depends on axioms: [propext, Quot.sound]",
        "'Chalmers.EnactedProcessCalculus.mId_mul' depends on axioms: [propext, Quot.sound]",
        "'Chalmers.EnactedProcessCalculus.mMul_id' depends on axioms: [propext, Quot.sound]",
        "'Chalmers.EnactedProcessCalculus.mMul_zero' depends on axioms: [propext, Quot.sound]",
        "'Chalmers.EnactedProcessCalculus.mZero_mul' depends on axioms: [propext, Quot.sound]",
        "'Chalmers.EnactedProcessCalculus.mMul_sub' depends on axioms: [propext, Quot.sound]",
        "'Chalmers.EnactedProcessCalculus.mSub_mul' depends on axioms: [propext, Quot.sound]",
        "'Chalmers.EnactedProcessCalculus.linear_continuation_defect_factorization_and_covariance' depends on axioms: [propext,",
        "'Chalmers.EnactedProcessCalculus.defect_depends_on_reconstruction_section' depends on axioms: [propext, Quot.sound]",
        "'Chalmers.EnactedProcessCalculus.marginal_product_nonlinear_yet_locally_covariant' depends on axioms: [propext,",
        "'Chalmers.EnactedProcessCalculus.active_syndrome_repair_sustains_capacity_vs_passive_trace' depends on axioms: [propext,",
        "'Chalmers.EnactedProcessCalculus.s3_group_laws' depends on axioms: [propext]",
        "'Chalmers.EnactedProcessCalculus.repS3_id' depends on axioms: [propext, Quot.sound]",
        "'Chalmers.EnactedProcessCalculus.repS3_comp' depends on axioms: [propext, Quot.sound]",
        "'Chalmers.EnactedProcessCalculus.repS3_orthogonal' depends on axioms: [propext, Quot.sound]",
        "'Chalmers.EnactedProcessCalculus.signS3_nontrivial_hom_and_commutator_loss' depends on axioms: [propext]",
        "'Chalmers.EnactedProcessCalculus.enacted_interferometer_full_compatibility_and_gauge_invariance' depends on axioms: [propext,",
        "'Chalmers.EnactedProcessCalculus.enacted_interferometer_commutator_vs_shadow_and_mutant_rejection' depends on axioms: [propext]",
        "'Chalmers.EnactedProcessCalculus.five_way_transport_diagnostic_separation' depends on axioms: [propext]",
        "'Chalmers.EnactedProcessCalculus.coupled_stiffness_action_vs_zero_stiffness_degeneracy' depends on axioms: [propext,",
        "'Chalmers.EnactedProcessCalculus.branching_fission_not_equivalence' depends on axioms: [propext]",
        "'Chalmers.EnactedProcessCalculus.merge_origin_recovery_iff_retained' does not depend on any axioms",
        "'Chalmers.EnactedProcessCalculus.report_copy_vs_fresh_use_occurrence' does not depend on any axioms",
        "'Chalmers.EnactedProcessCalculus.freeze_thaw_vs_transcript_reload_separation' does not depend on any axioms",
        "'Chalmers.EnactedProcessCalculus.scalar_summary_collides_adverbial_modes' does not depend on any axioms"
      ],
      "warnings": 0,
      "errors": []
    },
    {
      "file": "Prop2DarkCopyResolution.lean",
      "sha256": "1857b4b1283efa8b3cf73d676f97754bb67c7d93893d198c0dbe5bb5040bff54",
      "returncode": 0,
      "seconds": 1.1,
      "public_theorems": 30,
      "axiom_lines": [
        "'Chalmers.Prop2DarkCopyResolution.lifted_mealy_trace_eq_base' does not depend on any axioms",
        "'Chalmers.Prop2DarkCopyResolution.lifted_mealy_dark_copy_invariant' does not depend on any axioms",
        "'Chalmers.Prop2DarkCopyResolution.classify_mode_exact' does not depend on any axioms",
        "'Chalmers.Prop2DarkCopyResolution.mRefl_dark_copy_all_traces_invariant' depends on axioms: [propext]",
        "'Chalmers.Prop2DarkCopyResolution.mRefl_self_audit_detects_perturb_yet_invariant_across_dark_bit' depends on axioms: [propext]",
        "'Chalmers.Prop2DarkCopyResolution.gr_bind_separates_swapped_pairs_yet_dark_copy_invariant' does not depend on any axioms",
        "'Chalmers.Prop2DarkCopyResolution.sd08_cross_basis_count_invariant_preserves_dark_copy' depends on axioms: [propext]",
        "'Chalmers.Prop2DarkCopyResolution.compatible_null_lift_iff_in_image' does not depend on any axioms",
        "'Chalmers.Prop2DarkCopyResolution.physical_parity_stalk_preserves_null_lift' does not depend on any axioms",
        "'Chalmers.Prop2DarkCopyResolution.excluding_u_over_parity_excludes_comparator' does not depend on any axioms",
        "'Chalmers.Prop2DarkCopyResolution.factors_through_fst_iff_dark_lit_equal' does not depend on any axioms",
        "'Chalmers.Prop2DarkCopyResolution.non_factoring_stalk_iff_dark_lit_not_all_equal' does not depend on any axioms",
        "'Chalmers.Prop2DarkCopyResolution.fin_any_bool_eq_true_iff' depends on axioms: [propext]",
        "'Chalmers.Prop2DarkCopyResolution.finite_non_factoring_stalk_iff_exists_witness' depends on axioms: [propext]",
        "'Chalmers.Prop2DarkCopyResolution.no_u_factoring_stalk_separates_dark_copy' does not depend on any axioms",
        "'Chalmers.Prop2DarkCopyResolution.pullback_separation_entails_non_factoring_stalk' does not depend on any axioms",
        "'Chalmers.Prop2DarkCopyResolution.product_factors_preserve_all_step_traces' does not depend on any axioms",
        "'Chalmers.Prop2DarkCopyResolution.trace_separation_entails_non_product_coupling' does not depend on any axioms",
        "'Chalmers.Prop2DarkCopyResolution.e_flip_only_preserves_physical_traces' does not depend on any axioms",
        "'Chalmers.Prop2DarkCopyResolution.pullback_product_rebracket_coexistence' does not depend on any axioms",
        "'Chalmers.Prop2DarkCopyResolution.factors_as_product_iff_physical_and_keeps_bit' does not depend on any axioms",
        "'Chalmers.Prop2DarkCopyResolution.physical_factors_trace_eq_base' does not depend on any axioms",
        "'Chalmers.Prop2DarkCopyResolution.physical_factors_iff_full_trace_invariant' depends on axioms: [propext]",
        "'Chalmers.Prop2DarkCopyResolution.product_factors_iff_full_trace_given_keeps_bit' depends on axioms: [propext]",
        "'Chalmers.Prop2DarkCopyResolution.mute_readout_coupled_step_witness' depends on axioms: [propext]",
        "'Chalmers.Prop2DarkCopyResolution.designated_null_vs_all_null_separation' does not depend on any axioms",
        "'Chalmers.Prop2DarkCopyResolution.non_product_readout_separates_witness' does not depend on any axioms",
        "'Chalmers.Prop2DarkCopyResolution.reprobing_invariance_countermodel' does not depend on any axioms",
        "'Chalmers.Prop2DarkCopyResolution.referential_lexical_revision_separates_omega1_omega2_yet_preserves_dark_copy' does not depend on any axioms",
        "'Chalmers.Prop2DarkCopyResolution.coherence_clause_allows_unnoticed_gap_without_law' does not depend on any axioms"
      ],
      "warnings": 0,
      "errors": []
    },
    {
      "file": "QualiaThreeWayVerdict.lean",
      "sha256": "8f9280ed1196fb358f3682d5bf383195fb4023d0ded695c49b774d7d38770305",
      "returncode": 0,
      "seconds": 1.4,
      "public_theorems": 26,
      "axiom_lines": [
        "'Chalmers.QualiaThreeWayVerdict.publicly_grounded_bridge_cannot_separate_dark_twin' does not depend on any axioms",
        "'Chalmers.QualiaThreeWayVerdict.separation_requires_supplied_bridge_premise' does not depend on any axioms",
        "'Chalmers.QualiaThreeWayVerdict.no_zero_step_replacement_chain' does not depend on any axioms",
        "'Chalmers.QualiaThreeWayVerdict.noticing_sync_iff_cross_fiber_term' does not depend on any axioms",
        "'Chalmers.QualiaThreeWayVerdict.gradual_replacement_fading_qualia_requires_noticing_bridge_term' does not depend on any axioms",
        "'Chalmers.QualiaThreeWayVerdict.fork_a_four_gate_characterization' does not depend on any axioms",
        "'Chalmers.QualiaThreeWayVerdict.non_projectable_intrinsic_step_breaks_physical_determinism_or_signals' does not depend on any axioms",
        "'Chalmers.QualiaThreeWayVerdict.bundle_trace_descends' depends on axioms: [propext]",
        "'Chalmers.QualiaThreeWayVerdict.projectable_bundle_with_fiber_involution_admits_inverted_twin' depends on axioms: [propext]",
        "'Chalmers.QualiaThreeWayVerdict.twisted_non_product_bundle_admits_deck_inversion' depends on axioms: [propext]",
        "'Chalmers.QualiaThreeWayVerdict.carrier_factors_iff_stable' does not depend on any axioms",
        "'Chalmers.QualiaThreeWayVerdict.russellian_intrinsic_monism_blocks_product_typing_iff_quiddity_coupled' does not depend on any axioms",
        "'Chalmers.QualiaThreeWayVerdict.rigid_intrinsic_bundle_criterion_and_comparator_separation' depends on axioms: [propext]",
        "'Chalmers.QualiaThreeWayVerdict.rigid_deterministic_lift_isomorphic_to_quotient_or_has_dead_states' depends on axioms: [propext,",
        "'Chalmers.QualiaThreeWayVerdict.disguised_acquaintance_index_is_equivalent_to_external_terms_row' depends on axioms: [propext]",
        "'Chalmers.QualiaThreeWayVerdict.phenomenal_presence_independent_of_public_operational_theory' depends on axioms: [propext]",
        "'Chalmers.QualiaThreeWayVerdict.first_person_encounter_terms_uniquely_close_stalk' depends on axioms: [propext]",
        "'Chalmers.QualiaThreeWayVerdict.qualia_three_way_pairwise_exclusive' depends on axioms: [propext]",
        "'Chalmers.QualiaThreeWayVerdict.qualia_three_way_exhaustion_and_conditional_independence_on_pi' depends on axioms: [propext]",
        "'Chalmers.QualiaThreeWayVerdict.arbitrary_extension_bivalence_fails' depends on axioms: [propext]",
        "'Chalmers.QualiaThreeWayVerdict.fork_a_lit_extension_and_regressions' depends on axioms: [propext]",
        "'Chalmers.QualiaThreeWayVerdict.fork_b_quiddity_witness_and_constant_carrier_rejection' depends on axioms: [propext]",
        "'Chalmers.QualiaThreeWayVerdict.flat_true_tidal_false_not_fiber_bivalent' depends on axioms: [propext]",
        "'Chalmers.QualiaThreeWayVerdict.rigid_reset_bundle_satisfies_strong_block_with_product_section' depends on axioms: [propext]",
        "'Chalmers.QualiaThreeWayVerdict.wrong_supplied_stepU_breaks_stepProjectable_without_nondeterminism' does not depend on any axioms",
        "'Chalmers.QualiaThreeWayVerdict.um06_four_pillar_qualia_stalk_and_local_global_obstruction' depends on axioms: [propext]"
      ],
      "warnings": 0,
      "errors": []
    },
    {
      "file": "PreregisteredTabletopSeal.lean",
      "sha256": "b1de8ec1d44bfa1be1e647e56152bac945e0a7fd1d58bf805f74264a5f9f8cef",
      "returncode": 0,
      "seconds": 3.76,
      "public_theorems": 37,
      "axiom_lines": [
        "'Chalmers.PreregisteredTabletopSeal.frameCommitmentTuple_injective_metadata' depends on axioms: [propext]",
        "'Chalmers.PreregisteredTabletopSeal.unsealScheduledResponse_admits_cannotTell_and_rejects_noticedLater' does not depend on any axioms",
        "'Chalmers.PreregisteredTabletopSeal.sealGateScheduled_rejects_anchor_metadata_or_late_commit' does not depend on any axioms",
        "'Chalmers.PreregisteredTabletopSeal.der16571_proxy_disagrees_and_answer_recovery' depends on axioms: [propext]",
        "'Chalmers.PreregisteredTabletopSeal.postselectionFree_rejects_dropped_or_gap' does not depend on any axioms",
        "'Chalmers.PreregisteredTabletopSeal.zeroCovGate_iff_ge_two' does not depend on any axioms",
        "'Chalmers.PreregisteredTabletopSeal.pairedZeroCov_iff' does not depend on any axioms",
        "'Chalmers.PreregisteredTabletopSeal.regression_r4_singleton_residual_pair_rejected' does not depend on any axioms",
        "'Chalmers.PreregisteredTabletopSeal.regression_r5_single_condition_cell_universal_rejection' depends on axioms: [Quot.sound]",
        "'Chalmers.PreregisteredTabletopSeal.Opponent.seal_violation_rejected' does not depend on any axioms",
        "'Chalmers.PreregisteredTabletopSeal.Opponent.retrospective_forgery_rejected' does not depend on any axioms",
        "'Chalmers.PreregisteredTabletopSeal.Opponent.preregistered_dry_run_accepted' does not depend on any axioms",
        "'Chalmers.PreregisteredTabletopSeal.Opponent.wrong_denominator_rejected' does not depend on any axioms",
        "'Chalmers.PreregisteredTabletopSeal.Opponent.incomplete_rows_rejected' does not depend on any axioms",
        "'Chalmers.PreregisteredTabletopSeal.Opponent.missed_click_postselection_rejected' does not depend on any axioms",
        "'Chalmers.PreregisteredTabletopSeal.Opponent.full_denominator_controls_accepted' does not depend on any axioms",
        "'Chalmers.PreregisteredTabletopSeal.Opponent.missed_click_exact_counts' does not depend on any axioms",
        "'Chalmers.PreregisteredTabletopSeal.Opponent.nonzero_covariance_rejected' does not depend on any axioms",
        "'Chalmers.PreregisteredTabletopSeal.Opponent.paired_error_attack_rejected' does not depend on any axioms",
        "'Chalmers.PreregisteredTabletopSeal.Opponent.paired_error_control_accepted' does not depend on any axioms",
        "'Chalmers.PreregisteredTabletopSeal.Opponent.initial_word_postselection_rejected' does not depend on any axioms",
        "'Chalmers.PreregisteredTabletopSeal.Opponent.initial_word_control_accepted' does not depend on any axioms",
        "'Chalmers.PreregisteredTabletopSeal.Opponent.initial_word_exact_counts' does not depend on any axioms",
        "'Chalmers.PreregisteredTabletopSeal.Opponent.yoked_replay_leakage_rejected' does not depend on any axioms",
        "'Chalmers.PreregisteredTabletopSeal.Opponent.blinded_replay_control_accepted' does not depend on any axioms",
        "'Chalmers.PreregisteredTabletopSeal.Opponent.yoked_replay_exact_counts' does not depend on any axioms",
        "'Chalmers.PreregisteredTabletopSeal.TrialArm_protocol_bindings' does not depend on any axioms",
        "'Chalmers.PreregisteredTabletopSeal.verifyIssuedSchedule_rejects_digest_mismatch' depends on axioms: [propext]",
        "'Chalmers.PreregisteredTabletopSeal.dryRunTrialArmGate_iff_and_live_block' depends on axioms: [propext]",
        "'Chalmers.PreregisteredTabletopSeal.clean_scheduled_arms_accepted_and_live_blocked' depends on axioms: [propext]",
        "'Chalmers.PreregisteredTabletopSeal.regression_r1_sd04b_singleton_self_declared_no_replay_rejected' depends on axioms: [propext]",
        "'Chalmers.PreregisteredTabletopSeal.regression_r2_anchor_metadata_mutation_same_digest_rejected' depends on axioms: [propext]",
        "'Chalmers.PreregisteredTabletopSeal.regression_r3_valid_cannotTell_accepted_and_retained_in_denominator' depends on axioms: [propext]",
        "'Chalmers.PreregisteredTabletopSeal.regression_r4_singleton_cell_submission_rejected' depends on axioms: [propext]",
        "'Chalmers.PreregisteredTabletopSeal.regression_r5_single_condition_per_cell_submission_rejected' depends on axioms: [propext]",
        "'Chalmers.PreregisteredTabletopSeal.regression_r6_m_orb_pad_schedule_condition_cloning_rejected' depends on axioms: [propext]",
        "'Chalmers.PreregisteredTabletopSeal.regression_r7_empty_schedule_rows_rejected_all_three_arms' depends on axioms: [propext]"
      ],
      "warnings": 0,
      "errors": []
    },
    {
      "file": "ReflectiveRevisionBoundary.lean",
      "sha256": "554d2e2a5c45e6f48aeafbac03b8d47ab95a819d64561a6e75ccbfedbcbcfe97",
      "returncode": 0,
      "seconds": 1.29,
      "public_theorems": 29,
      "axiom_lines": [
        "'Chalmers.ReflectiveRevisionBoundary.eval_of_fn_policy4' does not depend on any axioms",
        "'Chalmers.ReflectiveRevisionBoundary.of_fn_eval_policy4' does not depend on any axioms",
        "'Chalmers.ReflectiveRevisionBoundary.all_policies_16_count' does not depend on any axioms",
        "'Chalmers.ReflectiveRevisionBoundary.all_policies_16_complete' depends on axioms: [propext]",
        "'Chalmers.ReflectiveRevisionBoundary.policy_census_16_4_2_1' does not depend on any axioms",
        "'Chalmers.ReflectiveRevisionBoundary.unique_warrant_sensitive_function' does not depend on any axioms",
        "'Chalmers.ReflectiveRevisionBoundary.lookup_entries_four' does not depend on any axioms",
        "'Chalmers.ReflectiveRevisionBoundary.lookup_matches_public_behavior' does not depend on any axioms",
        "'Chalmers.ReflectiveRevisionBoundary.static_four_packet_allows_lookup_mimic' does not depend on any axioms",
        "'Chalmers.ReflectiveRevisionBoundary.two_packets_collide_before_reset_and_separate_after' does not depend on any axioms",
        "'Chalmers.ReflectiveRevisionBoundary.current_rec_insufficient_after_reset' does not depend on any axioms",
        "'Chalmers.ReflectiveRevisionBoundary.no_bool_summary_suffices_for_reset' does not depend on any axioms",
        "'Chalmers.ReflectiveRevisionBoundary.two_bit_summary_retains_reset_prep' does not depend on any axioms",
        "'Chalmers.ReflectiveRevisionBoundary.retention_signature_counts_2_4_8' does not depend on any axioms",
        "'Chalmers.ReflectiveRevisionBoundary.trajectory_likelihood_pushforward' does not depend on any axioms",
        "'Chalmers.ReflectiveRevisionBoundary.sum_prior_likelihood_map' does not depend on any axioms",
        "'Chalmers.ReflectiveRevisionBoundary.nt_bijection_preserves_public_joint_marginals' does not depend on any axioms",
        "'Chalmers.ReflectiveRevisionBoundary.inverted_private_labels_preserve_all_public_marginals' does not depend on any axioms",
        "'Chalmers.ReflectiveRevisionBoundary.reflective_updater_separated_from_self_tag_mimics' does not depend on any axioms",
        "'Chalmers.ReflectiveRevisionBoundary.token_only_witness_indistinguishable_on_reread_vs_fresh' does not depend on any axioms",
        "'Chalmers.ReflectiveRevisionBoundary.no_token_only_counter_counts_distinct_occurrences' depends on axioms: [propext]",
        "'Chalmers.ReflectiveRevisionBoundary.write_on_read_locus_stamp_separates_fresh_from_reread' does not depend on any axioms",
        "'Chalmers.ReflectiveRevisionBoundary.intervening_boundary_gap_separates_fresh_from_reread' does not depend on any axioms",
        "'Chalmers.ReflectiveRevisionBoundary.one_freshness_bit_necessary_and_sufficient_on_second_read' depends on axioms: [propext]",
        "'Chalmers.ReflectiveRevisionBoundary.command_id_copier_matches_all_108_named_perturb_transitions' does not depend on any axioms",
        "'Chalmers.ReflectiveRevisionBoundary.secret_gate_fault_separates_internal_probe_from_command_copier' does not depend on any axioms",
        "'Chalmers.ReflectiveRevisionBoundary.four_case_matched_movie_separates_joint_from_motor_and_frames' depends on axioms: [propext]",
        "'Chalmers.ReflectiveRevisionBoundary.rung4_two_state_last_answer_mimic_minimal' does not depend on any axioms",
        "'Chalmers.ReflectiveRevisionBoundary.raw_ballot_same_51_100_hides_phase' depends on axioms: [propext, Quot.sound]"
      ],
      "warnings": 0,
      "errors": []
    },
    {
      "file": "UnifiedPullbackObstruction.lean",
      "sha256": "8571ebb36511166f8eaf12bbdf7efcc9be0a9234047cdd7bd66dca59c21cd80f",
      "returncode": 0,
      "seconds": 0.76,
      "public_theorems": 19,
      "axiom_lines": [
        "'Chalmers.UnifiedPullbackObstruction.no_null_lift_over_iff_not_in_image' does not depend on any axioms",
        "'Chalmers.UnifiedPullbackObstruction.no_compatible_null_lift_iff_not_in_image' does not depend on any axioms",
        "'Chalmers.UnifiedPullbackObstruction.fixed_history_null_counterpart_iff' does not depend on any axioms",
        "'Chalmers.UnifiedPullbackObstruction.fiber_disjoint_iff_fiber_constant' does not depend on any axioms",
        "'Chalmers.UnifiedPullbackObstruction.fiber_disjoint_iff_predicate_extractor' does not depend on any axioms",
        "'Chalmers.UnifiedPullbackObstruction.fin_any_eq_true_iff' depends on axioms: [propext]",
        "'Chalmers.UnifiedPullbackObstruction.fiber_disjoint_iff_bool_extractor' depends on axioms: [propext]",
        "'Chalmers.UnifiedPullbackObstruction.bind_map_dist' does not depend on any axioms",
        "'Chalmers.UnifiedPullbackObstruction.bind_dist_congr' does not depend on any axioms",
        "'Chalmers.UnifiedPullbackObstruction.dark_copy_dist_eq_base' does not depend on any axioms",
        "'Chalmers.UnifiedPullbackObstruction.dark_copy_preserves_all_protocol_distributions' does not depend on any axioms",
        "'Chalmers.UnifiedPullbackObstruction.dark_copy_deterministic_trace_invariant' does not depend on any axioms",
        "'Chalmers.UnifiedPullbackObstruction.qorder_not_lt_bot' does not depend on any axioms",
        "'Chalmers.UnifiedPullbackObstruction.strict_mirroring_excludes_bot' does not depend on any axioms",
        "'Chalmers.UnifiedPullbackObstruction.weak_monotonicity_allows_constant_bot' does not depend on any axioms",
        "'Chalmers.UnifiedPullbackObstruction.finite_weak_monotonicity_collapse_witness' does not depend on any axioms",
        "'Chalmers.UnifiedPullbackObstruction.conditional_sm_requires_bridge_license' does not depend on any axioms",
        "'Chalmers.UnifiedPullbackObstruction.presence_premise_boundary_separation' does not depend on any axioms",
        "'Chalmers.UnifiedPullbackObstruction.finite_inhabited_pullback_coexistence_and_exclusion' depends on axioms: [propext]"
      ],
      "warnings": 0,
      "errors": []
    },
    {
      "file": "WitnessedSecondEndErasure.lean",
      "sha256": "2d6ccd17becb6d6b0a79ad5a1181615525776991a04415c17abb777bad8ce655",
      "returncode": 0,
      "seconds": 2.89,
      "public_theorems": 5,
      "axiom_lines": [
        "'Chalmers.WitnessedSecondEndErasure.p_equals_np_iff_second_end_erasure' does not depend on any axioms",
        "'Chalmers.WitnessedSecondEndErasure.fnModel_inP_and_inNP_iff_nonempty_decidablePred' depends on axioms: [propext]",
        "'Chalmers.WitnessedSecondEndErasure.boundedQuery_outputLength_inNP_not_inP' depends on axioms: [propext, Quot.sound]",
        "'Chalmers.WitnessedSecondEndErasure.shared_first_end_section_exists_no_swap_equivariant_section' does not depend on any axioms",
        "'Chalmers.WitnessedSecondEndErasure.second_end_erasure_instantiates_core_obstruction_schema' does not depend on any axioms"
      ],
      "warnings": 0,
      "errors": []
    },
    {
      "file": "ClosedInterferometerRegge.lean",
      "sha256": "ba1c1fa3d758600d1537acced961e5d2ee6ee92e6cddbfb7a2eb3ad5d115668b",
      "returncode": 0,
      "seconds": 19.98,
      "public_theorems": 16,
      "axiom_lines": [
        "'Chalmers.ClosedInterferometerRegge.s3_group_and_conjugacy_laws' depends on axioms: [propext]",
        "'Chalmers.ClosedInterferometerRegge.plaquette_holonomy_regauge_conjugation' depends on axioms: [propext]",
        "'Chalmers.ClosedInterferometerRegge.sr_boost_diamond_zero_curvature_holonomy' depends on axioms: [propext]",
        "'Chalmers.ClosedInterferometerRegge.gr_tidal_plaquette_regauging_invariant' depends on axioms: [propext]",
        "'Chalmers.ClosedInterferometerRegge.closed_loop_separates_sr_rindler_from_gr_tidal_across_all_vertex_regaugings' depends on axioms: [propext]",
        "'Chalmers.ClosedInterferometerRegge.interferometer_reads_assigned_connection_and_phase_controls' depends on axioms: [propext]",
        "'Chalmers.ClosedInterferometerRegge.erased_connection_loses_holonomy_and_detector_readout_recovery' depends on axioms: [propext]",
        "'Chalmers.ClosedInterferometerRegge.carroll_radial_boost_rectangle_rindler_zero_vs_schwarzschild_95_512' depends on axioms: [propext]",
        "'Chalmers.ClosedInterferometerRegge.thomas_wigner_flat_holonomy_factors_as_pure_coboundary' depends on axioms: [propext]",
        "'Chalmers.ClosedInterferometerRegge.rindler_matches_single_edge_hold_not_tidal_2cell' depends on axioms: [propext]",
        "'Chalmers.ClosedInterferometerRegge.tagged_pi_alias_and_orientation_boundary' depends on axioms: [propext]",
        "'Chalmers.ClosedInterferometerRegge.multi_hinge_bianchi_identity_and_stiffness_uniqueness' depends on axioms: [propext,",
        "'Chalmers.ClosedInterferometerRegge.bianchi_im_bt_kernel_witness_and_load_distinguishability' depends on axioms: [propext,",
        "'Chalmers.ClosedInterferometerRegge.multi_hinge_preserves_owe10704_scale_freedom_and_owe10705_zero_alpha_degeneracy' depends on axioms: [propext,",
        "'Chalmers.ClosedInterferometerRegge.refinements_share_coarse_holonomy_and_bianchi' does not depend on any axioms",
        "'Chalmers.ClosedInterferometerRegge.refinements_diverge_on_quadratic_curvature_energy' depends on axioms: [propext]"
      ],
      "warnings": 0,
      "errors": []
    }
  ]
}
```

## `experiments/chalmers_gr_sr_qm_qualia_review/Chalmers_Review_Receipts/Chalmers_Review_Receipts/evidence/physics_exact_recheck.json`

- original: `experiments/chalmers_gr_sr_qm_qualia_review/Chalmers_Review_Receipts/Chalmers_Review_Receipts/evidence/physics_exact_recheck.json`
- sha256: `4ee1fc6cc033d6d389e873c1ca8d1e9168fc0cfc4bce9c736b06ec89b8c8d626`
- words: 166

```json
{
  "status": "PASS",
  "arithmetic": "exact SymPy integers, rationals and sqrt(2); no floating point",
  "python": "3.12.14",
  "sympy": "1.14.0",
  "ghz_ideal_and_loss": [
    {
      "cue": 0,
      "ideal": "sqrt(2)/8 + 5/8",
      "eta_9_10": "1539*sqrt(2)/16000 + 483/800"
    },
    {
      "cue": 1,
      "ideal": "sqrt(2)/8 + 5/8",
      "eta_9_10": "1539*sqrt(2)/16000 + 483/800"
    }
  ],
  "zzx_postmeasurement": [
    {
      "outcome": "000",
      "probability_both_cues": "1/4",
      "unnormalized_poststates_identical": true,
      "conditional_states_identical_if_nonzero": true
    },
    {
      "outcome": "001",
      "probability_both_cues": "1/4",
      "unnormalized_poststates_identical": true,
      "conditional_states_identical_if_nonzero": true
    },
    {
      "outcome": "010",
      "probability_both_cues": "0",
      "unnormalized_poststates_identical": true,
      "conditional_states_identical_if_nonzero": true
    },
    {
      "outcome": "011",
      "probability_both_cues": "0",
      "unnormalized_poststates_identical": true,
      "conditional_states_identical_if_nonzero": true
    },
    {
      "outcome": "100",
      "probability_both_cues": "0",
      "unnormalized_poststates_identical": true,
      "conditional_states_identical_if_nonzero": true
    },
    {
      "outcome": "101",
      "probability_both_cues": "0",
      "unnormalized_poststates_identical": true,
      "conditional_states_identical_if_nonzero": true
    },
    {
      "outcome": "110",
      "probability_both_cues": "1/4",
      "unnormalized_poststates_identical": true,
      "conditional_states_identical_if_nonzero": true
    },
    {
      "outcome": "111",
      "probability_both_cues": "1/4",
      "unnormalized_poststates_identical": true,
      "conditional_states_identical_if_nonzero": true
    }
  ],
  "hidden_cut_parity_discrimination": {
    "difference": "(X+Z) tensor X / 4",
    "eigenvalues": {
      "-sqrt(2)/4": 2,
      "sqrt(2)/4": 2
    },
    "trace_norm": "sqrt(2)",
    "helstrom_bound": "sqrt(2)/4 + 1/2",
    "breidbart_x_parity_attained": "sqrt(2)/4 + 1/2"
  },
  "scope": "Independent checks of mathematical claims. Existing Lean theorem coverage remains unchanged."
}

```

## `experiments/chalmers_gr_sr_qm_qualia_review/Chalmers_Review_Receipts/Chalmers_Review_Receipts/evidence/review_summary.json`

- original: `experiments/chalmers_gr_sr_qm_qualia_review/Chalmers_Review_Receipts/Chalmers_Review_Receipts/evidence/review_summary.json`
- sha256: `c0ca6826ab985afc70bfa67c1182b15b87ad073cd7f4543f76e62bb953817277`
- words: 39

```json
{
  "review_date": "2026-11-25",
  "scope": "supplied attachments only",
  "supplied_lean_modules": 12,
  "supplied_public_theorems": 286,
  "compiled_modules_passed": 12,
  "compiler_errors": 0,
  "compiler_warnings": 0,
  "axiom_inventory": {
    "none": 158,
    "propext": 95,
    "Quot.sound,propext": 32,
    "Quot.sound": 1
  },
  "independent_audit_modules": 3,
  "independent_audit_theorems": 17,
  "original_sources_unchanged": true,
  "original_repository_gate_rerun": false,
  "missing_archived_finite_projection_rechecked": false
}

```

## `experiments/chalmers_gr_sr_qm_qualia_review/Chalmers_Review_Receipts/Chalmers_Review_Receipts/evidence/source_manifest.json`

- original: `experiments/chalmers_gr_sr_qm_qualia_review/Chalmers_Review_Receipts/Chalmers_Review_Receipts/evidence/source_manifest.json`
- sha256: `93ec329f978935bb1e5b093cea567ec08f6746f3ceb4b2bdcdd5911debc6b576`
- words: 175

```json
{
  "review_date": "2026-11-25",
  "files": [
    {
      "path": "sources/ChalmersCore.lean",
      "bytes": 33961,
      "sha256": "487c4be0d434f23a44ea7f912516cc976693bccb66c2ba2e0842fe299bfd88fa"
    },
    {
      "path": "sources/ClosedInterferometerRegge.lean",
      "bytes": 72466,
      "sha256": "ba1c1fa3d758600d1537acced961e5d2ee6ee92e6cddbfb7a2eb3ad5d115668b"
    },
    {
      "path": "sources/ContinuingCorrectionJunction.lean",
      "bytes": 35944,
      "sha256": "a974ac0cf015c9fbb8661beeb8c4217cdaccc77f47c9e7004c8ea28e3599bfe2"
    },
    {
      "path": "sources/EnactedProcessCalculus.lean",
      "bytes": 86627,
      "sha256": "04bdc0472e58bd94fa0962559facf32904df51149ff5703512443d16c7a27044"
    },
    {
      "path": "sources/GhzBellSeparation.lean",
      "bytes": 47480,
      "sha256": "1c1ba296afeb22bcc295ef5f1ec15f3de2a4cdb7b4fb4d0452d0dcf43c72f2ba"
    },
    {
      "path": "sources/ManyShadowsUnifiedCarrier.lean",
      "bytes": 27767,
      "sha256": "8dd433de9839b042784a6d3c7839c4e363e94b1b75437f8ab0b8a1bc5dbddfba"
    },
    {
      "path": "sources/PreregisteredTabletopSeal.lean",
      "bytes": 65333,
      "sha256": "b1de8ec1d44bfa1be1e647e56152bac945e0a7fd1d58bf805f74264a5f9f8cef"
    },
    {
      "path": "sources/Prop2DarkCopyResolution.lean",
      "bytes": 32670,
      "sha256": "1857b4b1283efa8b3cf73d676f97754bb67c7d93893d198c0dbe5bb5040bff54"
    },
    {
      "path": "sources/QualiaThreeWayVerdict.lean",
      "bytes": 60574,
      "sha256": "8f9280ed1196fb358f3682d5bf383195fb4023d0ded695c49b774d7d38770305"
    },
    {
      "path": "sources/README(1).md",
      "bytes": 24436,
      "sha256": "47bbd748786c00897f009ff478fcf3ebfa0259125e045a14a3ee1d85dcc16a54"
    },
    {
      "path": "sources/README(2).md",
      "bytes": 48585,
      "sha256": "20ac99bf555aa52c0a0d3677d8ff26820f0fedb301b2d79bb046975c95fc232e"
    },
    {
      "path": "sources/ReflectiveRevisionBoundary.lean",
      "bytes": 33491,
      "sha256": "554d2e2a5c45e6f48aeafbac03b8d47ab95a819d64561a6e75ccbfedbcbcfe97"
    },
    {
      "path": "sources/UnifiedPullbackObstruction.lean",
      "bytes": 18027,
      "sha256": "8571ebb36511166f8eaf12bbdf7efcc9be0a9234047cdd7bd66dca59c21cd80f"
    },
    {
      "path": "sources/WitnessedSecondEndErasure.lean",
      "bytes": 78923,
      "sha256": "2d6ccd17becb6d6b0a79ad5a1181615525776991a04415c17abb777bad8ce655"
    },
    {
      "path": "sources/paper(1).md",
      "bytes": 98729,
      "sha256": "fb82310ff44afa182c15b05958b19de982c7ce1c630bc71834e90219f14f1408"
    },
    {
      "path": "sources/paper_change_log(1).md",
      "bytes": 69911,
      "sha256": "4f0e4ab455882583c738938351b51747b7260b75adc22074bfa1a810ca1e1a4a"
    },
    {
      "path": "sources/paper_claim_ledger(1).md",
      "bytes": 96506,
      "sha256": "cb489c3df95b3f97ef941638c3de166ec21c77ff313590ffa14918f78cd300f2"
    },
    {
      "path": "review/PresenceAudit.lean",
      "bytes": 4011,
      "sha256": "e82d95cdf3eae60ed4b960d0b6917a9d81b3cfa87a10aaf3da74d5df4bbba89f"
    },
    {
      "path": "review/ReggeExistenceAudit.lean",
      "bytes": 2312,
      "sha256": "00556e3b9ca5a502c64c2e1e9a8a01106c29b326845cef7cfdfa918ecf1ba93b"
    },
    {
      "path": "review/SRAdmissibilityAudit.lean",
      "bytes": 3931,
      "sha256": "e7e1c794152c29a5f39d29e1ad35eb40c69575659f2efff6fd12ae2c6b214452"
    },
    {
      "path": "review/physics_exact_recheck.py",
      "bytes": 5539,
      "sha256": "c35bc649e1eba0d2e5fb3b4f9dba0b4fee6548e377ee0c19e0e8b36b7160b3bb"
    }
  ]
}

```

## `experiments/chalmers_gr_sr_qm_qualia_review/Chalmers_Review_Receipts/Chalmers_Review_Receipts/evidence/logs/ChalmersCore.log`

- original: `experiments/chalmers_gr_sr_qm_qualia_review/Chalmers_Review_Receipts/Chalmers_Review_Receipts/evidence/logs/ChalmersCore.log`
- sha256: `028043c2f096963693039a3b54408f3427c63ae1aabfe97dedfa5b9e0c90717e`
- words: 29

```text
'Chalmers.Core.core_schema_fiber_constancy_iff' does not depend on any axioms
'Chalmers.Core.core_mRefl_108_transition_count' depends on axioms: [propext]
'Chalmers.Core.core_enacted_carrier_pi_shadow_commutation_and_erasure' depends on axioms: [propext]
'Chalmers.Core.core_publicly_grounded_bridge_preserves_null_lifts' does not depend on any axioms
'Chalmers.Core.core_qualia_stalk_schema_and_encounter_terms' depends on axioms: [propext]

```

## `experiments/chalmers_gr_sr_qm_qualia_review/Chalmers_Review_Receipts/Chalmers_Review_Receipts/evidence/logs/ClosedInterferometerRegge.log`

- original: `experiments/chalmers_gr_sr_qm_qualia_review/Chalmers_Review_Receipts/Chalmers_Review_Receipts/evidence/logs/ClosedInterferometerRegge.log`
- sha256: `451a7d26fe4f9392886dff01fdfce8fe5354d5760826cb61be7815f1f52ec4d6`
- words: 85

```text
'Chalmers.ClosedInterferometerRegge.s3_group_and_conjugacy_laws' depends on axioms: [propext]
'Chalmers.ClosedInterferometerRegge.plaquette_holonomy_regauge_conjugation' depends on axioms: [propext]
'Chalmers.ClosedInterferometerRegge.sr_boost_diamond_zero_curvature_holonomy' depends on axioms: [propext]
'Chalmers.ClosedInterferometerRegge.gr_tidal_plaquette_regauging_invariant' depends on axioms: [propext]
'Chalmers.ClosedInterferometerRegge.closed_loop_separates_sr_rindler_from_gr_tidal_across_all_vertex_regaugings' depends on axioms: [propext]
'Chalmers.ClosedInterferometerRegge.interferometer_reads_assigned_connection_and_phase_controls' depends on axioms: [propext]
'Chalmers.ClosedInterferometerRegge.erased_connection_loses_holonomy_and_detector_readout_recovery' depends on axioms: [propext]
'Chalmers.ClosedInterferometerRegge.carroll_radial_boost_rectangle_rindler_zero_vs_schwarzschild_95_512' depends on axioms: [propext]
'Chalmers.ClosedInterferometerRegge.thomas_wigner_flat_holonomy_factors_as_pure_coboundary' depends on axioms: [propext]
'Chalmers.ClosedInterferometerRegge.rindler_matches_single_edge_hold_not_tidal_2cell' depends on axioms: [propext]
'Chalmers.ClosedInterferometerRegge.tagged_pi_alias_and_orientation_boundary' depends on axioms: [propext]
'Chalmers.ClosedInterferometerRegge.multi_hinge_bianchi_identity_and_stiffness_uniqueness' depends on axioms: [propext,
 Quot.sound]
'Chalmers.ClosedInterferometerRegge.bianchi_im_bt_kernel_witness_and_load_distinguishability' depends on axioms: [propext,
 Quot.sound]
'Chalmers.ClosedInterferometerRegge.multi_hinge_preserves_owe10704_scale_freedom_and_owe10705_zero_alpha_degeneracy' depends on axioms: [propext,
 Quot.sound]
'Chalmers.ClosedInterferometerRegge.refinements_share_coarse_holonomy_and_bianchi' does not depend on any axioms
'Chalmers.ClosedInterferometerRegge.refinements_diverge_on_quadratic_curvature_energy' depends on axioms: [propext]

```

## `experiments/chalmers_gr_sr_qm_qualia_review/Chalmers_Review_Receipts/Chalmers_Review_Receipts/evidence/logs/ContinuingCorrectionJunction.log`

- original: `experiments/chalmers_gr_sr_qm_qualia_review/Chalmers_Review_Receipts/Chalmers_Review_Receipts/evidence/logs/ContinuingCorrectionJunction.log`
- sha256: `a9476434437bd63393e7e46881a58bde513f0356dfecbe7d26ff36bd9633d796`
- words: 131

```text
'Chalmers.ContinuingCorrectionJunction.local_identity_iff' does not depend on any axioms
'Chalmers.ContinuingCorrectionJunction.reading_iff_answer' does not depend on any axioms
'Chalmers.ContinuingCorrectionJunction.path_has_one_junction' depends on axioms: [propext]
'Chalmers.ContinuingCorrectionJunction.disjoint_has_no_junction' does not depend on any axioms
'Chalmers.ContinuingCorrectionJunction.fin3_no_fixed_point_free_involution' depends on axioms: [propext]
'Chalmers.ContinuingCorrectionJunction.fin3_no_surjective_equivariant_split' depends on axioms: [propext]
'Chalmers.ContinuingCorrectionJunction.pathFill_not_end_exchange_equivariant' depends on axioms: [propext]
'Chalmers.ContinuingCorrectionJunction.fin3_census_27_8_4_0' depends on axioms: [propext]
'Chalmers.ContinuingCorrectionJunction.split_with_return_characterizes_anchored_four_to_two' does not depend on any axioms
'Chalmers.ContinuingCorrectionJunction.look2_flip_swaps_return_copy_bit' does not depend on any axioms
'Chalmers.ContinuingCorrectionJunction.bool_pair_256_equivariant_census' does not depend on any axioms
'Chalmers.ContinuingCorrectionJunction.bool_pair_split_report_minimal_four_to_two' does not depend on any axioms
'Chalmers.ContinuingCorrectionJunction.look1_to_look2_junction_inherits_obstruction_on_fixed_verdict' depends on axioms: [propext,
 Quot.sound]
'Chalmers.ContinuingCorrectionJunction.two_look_junction_uncurried_half_score_vs_carried_locus' depends on axioms: [propext,
 Quot.sound]
'Chalmers.ContinuingCorrectionJunction.rim_live_access_vs_occluded_replay_and_motor_recoil_separation' depends on axioms: [propext]
'Chalmers.ContinuingCorrectionJunction.continuing_correction_gate_separates_from_static_homeostat' does not depend on any axioms
'Chalmers.ContinuingCorrectionJunction.self_audit_identifies_faultZ_without_repairing_active_policy' does not depend on any axioms
'Chalmers.ContinuingCorrectionJunction.repair_from_audit_beats_always_direct_and_audit_blind_on_varied_warrant' does not depend on any axioms
'Chalmers.ContinuingCorrectionJunction.lifted_trace_projects_to_base' does not depend on any axioms
'Chalmers.ContinuingCorrectionJunction.two_look_junction_dark_copy_product_invariant' depends on axioms: [propext]
'Chalmers.ContinuingCorrectionJunction.bit_coupled_readout_breaks_dark_copy_parity' does not depend on any axioms

```

## `experiments/chalmers_gr_sr_qm_qualia_review/Chalmers_Review_Receipts/Chalmers_Review_Receipts/evidence/logs/EnactedProcessCalculus.log`

- original: `experiments/chalmers_gr_sr_qm_qualia_review/Chalmers_Review_Receipts/Chalmers_Review_Receipts/evidence/logs/EnactedProcessCalculus.log`
- sha256: `3d3abb0ccf3e2469a98d5a47f8b4e28aedf2b2729954212fa62edfd84be36757`
- words: 263

```text
'Chalmers.EnactedProcessCalculus.gaussInt_ext' does not depend on any axioms
'Chalmers.EnactedProcessCalculus.gVec4_ext' does not depend on any axioms
'Chalmers.EnactedProcessCalculus.gMat4_ext' does not depend on any axioms
'Chalmers.EnactedProcessCalculus.cnotQW_involutive' does not depend on any axioms
'Chalmers.EnactedProcessCalculus.cnotQW_eq_conjMat4' depends on axioms: [propext]
'Chalmers.EnactedProcessCalculus.cnot_echo_endpoint_identity_and_intermediate_collision' depends on axioms: [propext,
 Quot.sound]
'Chalmers.EnactedProcessCalculus.disjoint_swap_preserves_incidence_and_channel' depends on axioms: [propext]
'Chalmers.EnactedProcessCalculus.walsh_summand_cancellation_not_enacted_occurrence' does not depend on any axioms
'Chalmers.EnactedProcessCalculus.phase_echo_actual_vs_projected_gap' does not depend on any axioms
'Chalmers.EnactedProcessCalculus.branch_flag_preserves_visibility_vs_which_way_erasure' depends on axioms: [propext]
'Chalmers.EnactedProcessCalculus.clock_record_visibility_exact_angles' does not depend on any axioms
'Chalmers.EnactedProcessCalculus.rindler_vs_schwarzschild_static_hold_clock_collision' does not depend on any axioms
'Chalmers.EnactedProcessCalculus.c5_bell_local_ceiling_four_vs_quantum_six' depends on axioms: [propext, Quot.sound]
'Chalmers.EnactedProcessCalculus.backward_closure_stabilizes_le_codim' depends on axioms: [propext]
'Chalmers.EnactedProcessCalculus.backward_closure_plateau_permanent_and_minimal' depends on axioms: [propext]
'Chalmers.EnactedProcessCalculus.adaptive_tree_leaf_prob_agrees_on_invariant_closure' does not depend on any axioms
'Chalmers.EnactedProcessCalculus.two_qubit_cnot_pullback_exits_local_subspace' does not depend on any axioms
'Chalmers.EnactedProcessCalculus.two_qubit_selective_measurement_separates_unitary_only_blind_pair' does not depend on any axioms
'Chalmers.EnactedProcessCalculus.mMul_assoc' depends on axioms: [propext, Quot.sound]
'Chalmers.EnactedProcessCalculus.mId_mul' depends on axioms: [propext, Quot.sound]
'Chalmers.EnactedProcessCalculus.mMul_id' depends on axioms: [propext, Quot.sound]
'Chalmers.EnactedProcessCalculus.mMul_zero' depends on axioms: [propext, Quot.sound]
'Chalmers.EnactedProcessCalculus.mZero_mul' depends on axioms: [propext, Quot.sound]
'Chalmers.EnactedProcessCalculus.mMul_sub' depends on axioms: [propext, Quot.sound]
'Chalmers.EnactedProcessCalculus.mSub_mul' depends on axioms: [propext, Quot.sound]
'Chalmers.EnactedProcessCalculus.linear_continuation_defect_factorization_and_covariance' depends on axioms: [propext,
 Quot.sound]
'Chalmers.EnactedProcessCalculus.defect_depends_on_reconstruction_section' depends on axioms: [propext, Quot.sound]
'Chalmers.EnactedProcessCalculus.marginal_product_nonlinear_yet_locally_covariant' depends on axioms: [propext,
 Quot.sound]
'Chalmers.EnactedProcessCalculus.active_syndrome_repair_sustains_capacity_vs_passive_trace' depends on axioms: [propext,
 Quot.sound]
'Chalmers.EnactedProcessCalculus.s3_group_laws' depends on axioms: [propext]
'Chalmers.EnactedProcessCalculus.repS3_id' depends on axioms: [propext, Quot.sound]
'Chalmers.EnactedProcessCalculus.repS3_comp' depends on axioms: [propext, Quot.sound]
'Chalmers.EnactedProcessCalculus.repS3_orthogonal' depends on axioms: [propext, Quot.sound]
'Chalmers.EnactedProcessCalculus.signS3_nontrivial_hom_and_commutator_loss' depends on axioms: [propext]
'Chalmers.EnactedProcessCalculus.enacted_interferometer_full_compatibility_and_gauge_invariance' depends on axioms: [propext,
 Quot.sound]
'Chalmers.EnactedProcessCalculus.enacted_interferometer_commutator_vs_shadow_and_mutant_rejection' depends on axioms: [propext]
'Chalmers.EnactedProcessCalculus.five_way_transport_diagnostic_separation' depends on axioms: [propext]
'Chalmers.EnactedProcessCalculus.coupled_stiffness_action_vs_zero_stiffness_degeneracy' depends on axioms: [propext,
 Quot.sound]
'Chalmers.EnactedProcessCalculus.branching_fission_not_equivalence' depends on axioms: [propext]
'Chalmers.EnactedProcessCalculus.merge_origin_recovery_iff_retained' does not depend on any axioms
'Chalmers.EnactedProcessCalculus.report_copy_vs_fresh_use_occurrence' does not depend on any axioms
'Chalmers.EnactedProcessCalculus.freeze_thaw_vs_transcript_reload_separation' does not depend on any axioms
'Chalmers.EnactedProcessCalculus.scalar_summary_collides_adverbial_modes' does not depend on any axioms

```

## `experiments/chalmers_gr_sr_qm_qualia_review/Chalmers_Review_Receipts/Chalmers_Review_Receipts/evidence/logs/GhzBellSeparation.log`

- original: `experiments/chalmers_gr_sr_qm_qualia_review/Chalmers_Review_Receipts/Chalmers_Review_Receipts/evidence/logs/GhzBellSeparation.log`
- sha256: `d63ad8fdd8ceb8f378949bf18335ba7342f827a7130e8dc0d2b0a20dc0a832d8`
- words: 247

```text
'Chalmers.GhzBellSeparation.strategy_conditions_match_target_parity' does not depend on any axioms
'Chalmers.GhzBellSeparation.all_local_strategies_count' does not depend on any axioms
'Chalmers.GhzBellSeparation.all_local_strategies_complete' depends on axioms: [propext]
'Chalmers.GhzBellSeparation.all_local_strategies_bounded_bool' does not depend on any axioms
'Chalmers.GhzBellSeparation.local_strategy_wins_le_three' does not depend on any axioms
'Chalmers.GhzBellSeparation.local_strategy_three_attained' does not depend on any axioms
'Chalmers.GhzBellSeparation.no_local_strategy_wins_all_four' does not depend on any axioms
'Chalmers.GhzBellSeparation.sequential_travelling_probe_wins_all_four' does not depend on any axioms
'Chalmers.GhzBellSeparation.weighted_strategy_wins_le_three_mul' does not depend on any axioms
'Chalmers.GhzBellSeparation.weighted_strategy_wins_int_le_three_mul' depends on axioms: [propext]
'Chalmers.GhzBellSeparation.weighted_convex_ghz_bound' depends on axioms: [propext]
'Chalmers.GhzBellSeparation.weighted_convex_ghz_bound_int' depends on axioms: [propext]
'Chalmers.GhzBellSeparation.QSqrt2.sqrt2_sq' does not depend on any axioms
'Chalmers.GhzBellSeparation.QSqrt2.add_comm' depends on axioms: [propext]
'Chalmers.GhzBellSeparation.QSqrt2.add_assoc' depends on axioms: [propext]
'Chalmers.GhzBellSeparation.QSqrt2.add_left_neg' depends on axioms: [propext]
'Chalmers.GhzBellSeparation.QSqrt2.mul_comm' depends on axioms: [propext]
'Chalmers.GhzBellSeparation.QSqrt2.mul_one' depends on axioms: [propext]
'Chalmers.GhzBellSeparation.QSqrt2.left_distrib' depends on axioms: [propext, Quot.sound]
'Chalmers.GhzBellSeparation.QSqrt2.is_non_neg_iff_cases' depends on axioms: [propext]
'Chalmers.GhzBellSeparation.two_d_axis_involution' does not depend on any axioms
'Chalmers.GhzBellSeparation.two_breidbart_axis_involution' does not depend on any axioms
'Chalmers.GhzBellSeparation.ghz_quantum_correlators_and_numerator' does not depend on any axioms
'Chalmers.GhzBellSeparation.sqrt2_gt_one' does not depend on any axioms
'Chalmers.GhzBellSeparation.ghz_quantum_exceeds_local_bound' does not depend on any axioms
'Chalmers.GhzBellSeparation.ghz_cue_branch_parity_and_dephasing_control' does not depend on any axioms
'Chalmers.GhzBellSeparation.fixed_ports_three_quarters' does not depend on any axioms
'Chalmers.GhzBellSeparation.fixed_port_mixture_three_quarters' depends on axioms: [propext, Quot.sound]
'Chalmers.GhzBellSeparation.revealed_cut_hits_unity' does not depend on any axioms
'Chalmers.GhzBellSeparation.clock_carries_zero_cue_bias' does not depend on any axioms
'Chalmers.GhzBellSeparation.hidden_cut_clock_hierarchy' does not depend on any axioms
'Chalmers.GhzBellSeparation.strict_two_hop_probe_wins_all_four' does not depend on any axioms
'Chalmers.GhzBellSeparation.blocked_two_hop_probe_reduces_to_local_bound' does not depend on any axioms
'Chalmers.GhzBellSeparation.ghz_zzx_setting_erases_cue_sign' does not depend on any axioms
'Chalmers.GhzBellSeparation.s_blind_two_hop_probe_bounded_by_three_quarters' depends on axioms: [propext, Quot.sound]
'Chalmers.GhzBellSeparation.missed_click_fallback_offset_vs_fair_attenuation' depends on axioms: [propext, Quot.sound]
'Chalmers.GhzBellSeparation.ghz_deterministic_zero_fallback_loss_reversal_and_threshold' does not depend on any axioms
'Chalmers.GhzBellSeparation.ghz_asymmetric_zero_fallback_closed_form_and_cue_invariance' depends on axioms: [propext,
 Quot.sound]
'Chalmers.GhzBellSeparation.state_dependent_loss_breaks_fair_fallback_attenuation' depends on axioms: [propext,
 Quot.sound]

```

## `experiments/chalmers_gr_sr_qm_qualia_review/Chalmers_Review_Receipts/Chalmers_Review_Receipts/evidence/logs/ManyShadowsUnifiedCarrier.log`

- original: `experiments/chalmers_gr_sr_qm_qualia_review/Chalmers_Review_Receipts/Chalmers_Review_Receipts/evidence/logs/ManyShadowsUnifiedCarrier.log`
- sha256: `6248482fc28eb8ad877da750b0e6196a51452ece4d0d27e667beddba68478da1`
- words: 92

```text
'Chalmers.ManyShadowsUnifiedCarrier.pi_concrete_inhabited_and_well_typed' depends on axioms: [propext]
'Chalmers.ManyShadowsUnifiedCarrier.four_shadows_share_local_global_obstruction' depends on axioms: [propext]
'Chalmers.ManyShadowsUnifiedCarrier.obstructions_use_stripped_local_projections' depends on axioms: [propext]
'Chalmers.ManyShadowsUnifiedCarrier.mind_locus_write_preserves_qm_nosignaling' depends on axioms: [propext]
'Chalmers.ManyShadowsUnifiedCarrier.local_frame_regauging_preserves_qm_visibility_and_mind_trace' depends on axioms: [propext]
'Chalmers.ManyShadowsUnifiedCarrier.ghz_and_reflective_separation_coexist_on_pi' depends on axioms: [propext]
'Chalmers.ManyShadowsUnifiedCarrier.disjoint_causal_swap_commutes_across_all_shadows' depends on axioms: [propext]
'Chalmers.ManyShadowsUnifiedCarrier.drop_qm_phase_collapses_to_local_ceiling' does not depend on any axioms
'Chalmers.ManyShadowsUnifiedCarrier.drop_sr_causal_collapses_proper_time_asymmetry' does not depend on any axioms
'Chalmers.ManyShadowsUnifiedCarrier.erase_gr_connection_loses_holonomy_and_readout_recovery' depends on axioms: [propext]
'Chalmers.ManyShadowsUnifiedCarrier.drop_mind_locus_write_collapses_freshness_retention' does not depend on any axioms
'Chalmers.ManyShadowsUnifiedCarrier.n2_no_terms_free_all_shadow_isomorphism' depends on axioms: [propext]
'Chalmers.ManyShadowsUnifiedCarrier.pi_kraus_product_lift_preserves_all_branch_weights' does not depend on any axioms
'Chalmers.ManyShadowsUnifiedCarrier.pi_kraus_factors_iff_full_selective_trace_invariant' does not depend on any axioms
'Chalmers.ManyShadowsUnifiedCarrier.pi_kraus_event_factors_iff_event_invariant' does not depend on any axioms
'Chalmers.ManyShadowsUnifiedCarrier.pi_kraus_example_factors_and_leak_controls' depends on axioms: [propext]

```

## `experiments/chalmers_gr_sr_qm_qualia_review/Chalmers_Review_Receipts/Chalmers_Review_Receipts/evidence/logs/PreregisteredTabletopSeal.log`

- original: `experiments/chalmers_gr_sr_qm_qualia_review/Chalmers_Review_Receipts/Chalmers_Review_Receipts/evidence/logs/PreregisteredTabletopSeal.log`
- sha256: `700a9cc6547ea11a0a162630c375f8b635b0bbf361e0e01bf9895cef76ee1bde`
- words: 233

```text
'Chalmers.PreregisteredTabletopSeal.frameCommitmentTuple_injective_metadata' depends on axioms: [propext]
'Chalmers.PreregisteredTabletopSeal.unsealScheduledResponse_admits_cannotTell_and_rejects_noticedLater' does not depend on any axioms
'Chalmers.PreregisteredTabletopSeal.sealGateScheduled_rejects_anchor_metadata_or_late_commit' does not depend on any axioms
'Chalmers.PreregisteredTabletopSeal.der16571_proxy_disagrees_and_answer_recovery' depends on axioms: [propext]
'Chalmers.PreregisteredTabletopSeal.postselectionFree_rejects_dropped_or_gap' does not depend on any axioms
'Chalmers.PreregisteredTabletopSeal.zeroCovGate_iff_ge_two' does not depend on any axioms
'Chalmers.PreregisteredTabletopSeal.pairedZeroCov_iff' does not depend on any axioms
'Chalmers.PreregisteredTabletopSeal.regression_r4_singleton_residual_pair_rejected' does not depend on any axioms
'Chalmers.PreregisteredTabletopSeal.regression_r5_single_condition_cell_universal_rejection' depends on axioms: [Quot.sound]
'Chalmers.PreregisteredTabletopSeal.Opponent.seal_violation_rejected' does not depend on any axioms
'Chalmers.PreregisteredTabletopSeal.Opponent.retrospective_forgery_rejected' does not depend on any axioms
'Chalmers.PreregisteredTabletopSeal.Opponent.preregistered_dry_run_accepted' does not depend on any axioms
'Chalmers.PreregisteredTabletopSeal.Opponent.wrong_denominator_rejected' does not depend on any axioms
'Chalmers.PreregisteredTabletopSeal.Opponent.incomplete_rows_rejected' does not depend on any axioms
'Chalmers.PreregisteredTabletopSeal.Opponent.missed_click_postselection_rejected' does not depend on any axioms
'Chalmers.PreregisteredTabletopSeal.Opponent.full_denominator_controls_accepted' does not depend on any axioms
'Chalmers.PreregisteredTabletopSeal.Opponent.missed_click_exact_counts' does not depend on any axioms
'Chalmers.PreregisteredTabletopSeal.Opponent.nonzero_covariance_rejected' does not depend on any axioms
'Chalmers.PreregisteredTabletopSeal.Opponent.paired_error_attack_rejected' does not depend on any axioms
'Chalmers.PreregisteredTabletopSeal.Opponent.paired_error_control_accepted' does not depend on any axioms
'Chalmers.PreregisteredTabletopSeal.Opponent.initial_word_postselection_rejected' does not depend on any axioms
'Chalmers.PreregisteredTabletopSeal.Opponent.initial_word_control_accepted' does not depend on any axioms
'Chalmers.PreregisteredTabletopSeal.Opponent.initial_word_exact_counts' does not depend on any axioms
'Chalmers.PreregisteredTabletopSeal.Opponent.yoked_replay_leakage_rejected' does not depend on any axioms
'Chalmers.PreregisteredTabletopSeal.Opponent.blinded_replay_control_accepted' does not depend on any axioms
'Chalmers.PreregisteredTabletopSeal.Opponent.yoked_replay_exact_counts' does not depend on any axioms
'Chalmers.PreregisteredTabletopSeal.TrialArm_protocol_bindings' does not depend on any axioms
'Chalmers.PreregisteredTabletopSeal.verifyIssuedSchedule_rejects_digest_mismatch' depends on axioms: [propext]
'Chalmers.PreregisteredTabletopSeal.dryRunTrialArmGate_iff_and_live_block' depends on axioms: [propext]
'Chalmers.PreregisteredTabletopSeal.clean_scheduled_arms_accepted_and_live_blocked' depends on axioms: [propext]
'Chalmers.PreregisteredTabletopSeal.regression_r1_sd04b_singleton_self_declared_no_replay_rejected' depends on axioms: [propext]
'Chalmers.PreregisteredTabletopSeal.regression_r2_anchor_metadata_mutation_same_digest_rejected' depends on axioms: [propext]
'Chalmers.PreregisteredTabletopSeal.regression_r3_valid_cannotTell_accepted_and_retained_in_denominator' depends on axioms: [propext]
'Chalmers.PreregisteredTabletopSeal.regression_r4_singleton_cell_submission_rejected' depends on axioms: [propext]
'Chalmers.PreregisteredTabletopSeal.regression_r5_single_condition_per_cell_submission_rejected' depends on axioms: [propext]
'Chalmers.PreregisteredTabletopSeal.regression_r6_m_orb_pad_schedule_condition_cloning_rejected' depends on axioms: [propext]
'Chalmers.PreregisteredTabletopSeal.regression_r7_empty_schedule_rows_rejected_all_three_arms' depends on axioms: [propext]

```

## `experiments/chalmers_gr_sr_qm_qualia_review/Chalmers_Review_Receipts/Chalmers_Review_Receipts/evidence/logs/PresenceAudit.log`

- original: `experiments/chalmers_gr_sr_qm_qualia_review/Chalmers_Review_Receipts/Chalmers_Review_Receipts/evidence/logs/PresenceAudit.log`
- sha256: `c499ed74ba2ba7273e2d74ffe3dd7d9cbb6d5ecdc39763edb7cacbcf7f73770c`
- words: 43

```text
'IndependentPresenceAudit.dark_only_is_outside_all_three_forks' depends on axioms: [propext]
'IndependentPresenceAudit.dark_only_has_no_three_way_certificate' depends on axioms: [propext]
'IndependentPresenceAudit.declared_bridge_flag_alone_implies_non_circular_terms' does not depend on any axioms
'IndependentPresenceAudit.passing_gate_explicitly_uses_presence_bit' does not depend on any axioms
'IndependentPresenceAudit.enacted_predicate_ignores_reflective_controller' does not depend on any axioms
'IndependentPresenceAudit.two_distinct_ids_and_touch_suffice_for_enacted_predicate' does not depend on any axioms
'IndependentPresenceAudit.encounter_terms_alone_flip_presence_without_changing_public_trace' depends on axioms: [propext]

```

## `experiments/chalmers_gr_sr_qm_qualia_review/Chalmers_Review_Receipts/Chalmers_Review_Receipts/evidence/logs/Prop2DarkCopyResolution.log`

- original: `experiments/chalmers_gr_sr_qm_qualia_review/Chalmers_Review_Receipts/Chalmers_Review_Receipts/evidence/logs/Prop2DarkCopyResolution.log`
- sha256: `d5455f2d708f74695363c7dd2f905bbd5c36d30986a713ba014c51793dcb6370`
- words: 194

```text
'Chalmers.Prop2DarkCopyResolution.lifted_mealy_trace_eq_base' does not depend on any axioms
'Chalmers.Prop2DarkCopyResolution.lifted_mealy_dark_copy_invariant' does not depend on any axioms
'Chalmers.Prop2DarkCopyResolution.classify_mode_exact' does not depend on any axioms
'Chalmers.Prop2DarkCopyResolution.mRefl_dark_copy_all_traces_invariant' depends on axioms: [propext]
'Chalmers.Prop2DarkCopyResolution.mRefl_self_audit_detects_perturb_yet_invariant_across_dark_bit' depends on axioms: [propext]
'Chalmers.Prop2DarkCopyResolution.gr_bind_separates_swapped_pairs_yet_dark_copy_invariant' does not depend on any axioms
'Chalmers.Prop2DarkCopyResolution.sd08_cross_basis_count_invariant_preserves_dark_copy' depends on axioms: [propext]
'Chalmers.Prop2DarkCopyResolution.compatible_null_lift_iff_in_image' does not depend on any axioms
'Chalmers.Prop2DarkCopyResolution.physical_parity_stalk_preserves_null_lift' does not depend on any axioms
'Chalmers.Prop2DarkCopyResolution.excluding_u_over_parity_excludes_comparator' does not depend on any axioms
'Chalmers.Prop2DarkCopyResolution.factors_through_fst_iff_dark_lit_equal' does not depend on any axioms
'Chalmers.Prop2DarkCopyResolution.non_factoring_stalk_iff_dark_lit_not_all_equal' does not depend on any axioms
'Chalmers.Prop2DarkCopyResolution.fin_any_bool_eq_true_iff' depends on axioms: [propext]
'Chalmers.Prop2DarkCopyResolution.finite_non_factoring_stalk_iff_exists_witness' depends on axioms: [propext]
'Chalmers.Prop2DarkCopyResolution.no_u_factoring_stalk_separates_dark_copy' does not depend on any axioms
'Chalmers.Prop2DarkCopyResolution.pullback_separation_entails_non_factoring_stalk' does not depend on any axioms
'Chalmers.Prop2DarkCopyResolution.product_factors_preserve_all_step_traces' does not depend on any axioms
'Chalmers.Prop2DarkCopyResolution.trace_separation_entails_non_product_coupling' does not depend on any axioms
'Chalmers.Prop2DarkCopyResolution.e_flip_only_preserves_physical_traces' does not depend on any axioms
'Chalmers.Prop2DarkCopyResolution.pullback_product_rebracket_coexistence' does not depend on any axioms
'Chalmers.Prop2DarkCopyResolution.factors_as_product_iff_physical_and_keeps_bit' does not depend on any axioms
'Chalmers.Prop2DarkCopyResolution.physical_factors_trace_eq_base' does not depend on any axioms
'Chalmers.Prop2DarkCopyResolution.physical_factors_iff_full_trace_invariant' depends on axioms: [propext]
'Chalmers.Prop2DarkCopyResolution.product_factors_iff_full_trace_given_keeps_bit' depends on axioms: [propext]
'Chalmers.Prop2DarkCopyResolution.mute_readout_coupled_step_witness' depends on axioms: [propext]
'Chalmers.Prop2DarkCopyResolution.designated_null_vs_all_null_separation' does not depend on any axioms
'Chalmers.Prop2DarkCopyResolution.non_product_readout_separates_witness' does not depend on any axioms
'Chalmers.Prop2DarkCopyResolution.reprobing_invariance_countermodel' does not depend on any axioms
'Chalmers.Prop2DarkCopyResolution.referential_lexical_revision_separates_omega1_omega2_yet_preserves_dark_copy' does not depend on any axioms
'Chalmers.Prop2DarkCopyResolution.coherence_clause_allows_unnoticed_gap_without_law' does not depend on any axioms

```

## `experiments/chalmers_gr_sr_qm_qualia_review/Chalmers_Review_Receipts/Chalmers_Review_Receipts/evidence/logs/QualiaThreeWayVerdict.log`

- original: `experiments/chalmers_gr_sr_qm_qualia_review/Chalmers_Review_Receipts/Chalmers_Review_Receipts/evidence/logs/QualiaThreeWayVerdict.log`
- sha256: `9fd5b6708226f73b5e084cda3093dbe28bc6f2e79a996bb3f89c445c79ff5070`
- words: 151

```text
'Chalmers.QualiaThreeWayVerdict.publicly_grounded_bridge_cannot_separate_dark_twin' does not depend on any axioms
'Chalmers.QualiaThreeWayVerdict.separation_requires_supplied_bridge_premise' does not depend on any axioms
'Chalmers.QualiaThreeWayVerdict.no_zero_step_replacement_chain' does not depend on any axioms
'Chalmers.QualiaThreeWayVerdict.noticing_sync_iff_cross_fiber_term' does not depend on any axioms
'Chalmers.QualiaThreeWayVerdict.gradual_replacement_fading_qualia_requires_noticing_bridge_term' does not depend on any axioms
'Chalmers.QualiaThreeWayVerdict.fork_a_four_gate_characterization' does not depend on any axioms
'Chalmers.QualiaThreeWayVerdict.non_projectable_intrinsic_step_breaks_physical_determinism_or_signals' does not depend on any axioms
'Chalmers.QualiaThreeWayVerdict.bundle_trace_descends' depends on axioms: [propext]
'Chalmers.QualiaThreeWayVerdict.projectable_bundle_with_fiber_involution_admits_inverted_twin' depends on axioms: [propext]
'Chalmers.QualiaThreeWayVerdict.twisted_non_product_bundle_admits_deck_inversion' depends on axioms: [propext]
'Chalmers.QualiaThreeWayVerdict.carrier_factors_iff_stable' does not depend on any axioms
'Chalmers.QualiaThreeWayVerdict.russellian_intrinsic_monism_blocks_product_typing_iff_quiddity_coupled' does not depend on any axioms
'Chalmers.QualiaThreeWayVerdict.rigid_intrinsic_bundle_criterion_and_comparator_separation' depends on axioms: [propext]
'Chalmers.QualiaThreeWayVerdict.rigid_deterministic_lift_isomorphic_to_quotient_or_has_dead_states' depends on axioms: [propext,
 Quot.sound]
'Chalmers.QualiaThreeWayVerdict.disguised_acquaintance_index_is_equivalent_to_external_terms_row' depends on axioms: [propext]
'Chalmers.QualiaThreeWayVerdict.phenomenal_presence_independent_of_public_operational_theory' depends on axioms: [propext]
'Chalmers.QualiaThreeWayVerdict.first_person_encounter_terms_uniquely_close_stalk' depends on axioms: [propext]
'Chalmers.QualiaThreeWayVerdict.qualia_three_way_pairwise_exclusive' depends on axioms: [propext]
'Chalmers.QualiaThreeWayVerdict.qualia_three_way_exhaustion_and_conditional_independence_on_pi' depends on axioms: [propext]
'Chalmers.QualiaThreeWayVerdict.arbitrary_extension_bivalence_fails' depends on axioms: [propext]
'Chalmers.QualiaThreeWayVerdict.fork_a_lit_extension_and_regressions' depends on axioms: [propext]
'Chalmers.QualiaThreeWayVerdict.fork_b_quiddity_witness_and_constant_carrier_rejection' depends on axioms: [propext]
'Chalmers.QualiaThreeWayVerdict.flat_true_tidal_false_not_fiber_bivalent' depends on axioms: [propext]
'Chalmers.QualiaThreeWayVerdict.rigid_reset_bundle_satisfies_strong_block_with_product_section' depends on axioms: [propext]
'Chalmers.QualiaThreeWayVerdict.wrong_supplied_stepU_breaks_stepProjectable_without_nondeterminism' does not depend on any axioms
'Chalmers.QualiaThreeWayVerdict.um06_four_pillar_qualia_stalk_and_local_global_obstruction' depends on axioms: [propext]

```

## `experiments/chalmers_gr_sr_qm_qualia_review/Chalmers_Review_Receipts/Chalmers_Review_Receipts/evidence/logs/ReflectiveRevisionBoundary.log`

- original: `experiments/chalmers_gr_sr_qm_qualia_review/Chalmers_Review_Receipts/Chalmers_Review_Receipts/evidence/logs/ReflectiveRevisionBoundary.log`
- sha256: `d1fdb295db4e0d0fb70e42cfd6ff3d4e8ce3672eff9e35119aa4a3d34ce32c9e`
- words: 194

```text
'Chalmers.ReflectiveRevisionBoundary.eval_of_fn_policy4' does not depend on any axioms
'Chalmers.ReflectiveRevisionBoundary.of_fn_eval_policy4' does not depend on any axioms
'Chalmers.ReflectiveRevisionBoundary.all_policies_16_count' does not depend on any axioms
'Chalmers.ReflectiveRevisionBoundary.all_policies_16_complete' depends on axioms: [propext]
'Chalmers.ReflectiveRevisionBoundary.policy_census_16_4_2_1' does not depend on any axioms
'Chalmers.ReflectiveRevisionBoundary.unique_warrant_sensitive_function' does not depend on any axioms
'Chalmers.ReflectiveRevisionBoundary.lookup_entries_four' does not depend on any axioms
'Chalmers.ReflectiveRevisionBoundary.lookup_matches_public_behavior' does not depend on any axioms
'Chalmers.ReflectiveRevisionBoundary.static_four_packet_allows_lookup_mimic' does not depend on any axioms
'Chalmers.ReflectiveRevisionBoundary.two_packets_collide_before_reset_and_separate_after' does not depend on any axioms
'Chalmers.ReflectiveRevisionBoundary.current_rec_insufficient_after_reset' does not depend on any axioms
'Chalmers.ReflectiveRevisionBoundary.no_bool_summary_suffices_for_reset' does not depend on any axioms
'Chalmers.ReflectiveRevisionBoundary.two_bit_summary_retains_reset_prep' does not depend on any axioms
'Chalmers.ReflectiveRevisionBoundary.retention_signature_counts_2_4_8' does not depend on any axioms
'Chalmers.ReflectiveRevisionBoundary.trajectory_likelihood_pushforward' does not depend on any axioms
'Chalmers.ReflectiveRevisionBoundary.sum_prior_likelihood_map' does not depend on any axioms
'Chalmers.ReflectiveRevisionBoundary.nt_bijection_preserves_public_joint_marginals' does not depend on any axioms
'Chalmers.ReflectiveRevisionBoundary.inverted_private_labels_preserve_all_public_marginals' does not depend on any axioms
'Chalmers.ReflectiveRevisionBoundary.reflective_updater_separated_from_self_tag_mimics' does not depend on any axioms
'Chalmers.ReflectiveRevisionBoundary.token_only_witness_indistinguishable_on_reread_vs_fresh' does not depend on any axioms
'Chalmers.ReflectiveRevisionBoundary.no_token_only_counter_counts_distinct_occurrences' depends on axioms: [propext]
'Chalmers.ReflectiveRevisionBoundary.write_on_read_locus_stamp_separates_fresh_from_reread' does not depend on any axioms
'Chalmers.ReflectiveRevisionBoundary.intervening_boundary_gap_separates_fresh_from_reread' does not depend on any axioms
'Chalmers.ReflectiveRevisionBoundary.one_freshness_bit_necessary_and_sufficient_on_second_read' depends on axioms: [propext]
'Chalmers.ReflectiveRevisionBoundary.command_id_copier_matches_all_108_named_perturb_transitions' does not depend on any axioms
'Chalmers.ReflectiveRevisionBoundary.secret_gate_fault_separates_internal_probe_from_command_copier' does not depend on any axioms
'Chalmers.ReflectiveRevisionBoundary.four_case_matched_movie_separates_joint_from_motor_and_frames' depends on axioms: [propext]
'Chalmers.ReflectiveRevisionBoundary.rung4_two_state_last_answer_mimic_minimal' does not depend on any axioms
'Chalmers.ReflectiveRevisionBoundary.raw_ballot_same_51_100_hides_phase' depends on axioms: [propext, Quot.sound]

```

## `experiments/chalmers_gr_sr_qm_qualia_review/Chalmers_Review_Receipts/Chalmers_Review_Receipts/evidence/logs/ReggeExistenceAudit.log`

- original: `experiments/chalmers_gr_sr_qm_qualia_review/Chalmers_Review_Receipts/Chalmers_Review_Receipts/evidence/logs/ReggeExistenceAudit.log`
- sha256: `c4eba323dc07fd4117d74bc6bc1252e52d385a51464e0f312c95f2149a96fcc4`
- words: 22

```text
'Chalmers.Review.ReggeExistenceAudit.stiffness_is_strictly_positive' depends on axioms: [propext]
'Chalmers.Review.ReggeExistenceAudit.identical_load_difference_is_in_im_bt' depends on axioms: [propext]
'Chalmers.Review.ReggeExistenceAudit.no_integer_stationary_point' depends on axioms: [propext, Quot.sound]
'Chalmers.Review.ReggeExistenceAudit.im_bt_difference_does_not_imply_common_equilibrium_exists' depends on axioms: [propext,
 Quot.sound]

```

## `experiments/chalmers_gr_sr_qm_qualia_review/Chalmers_Review_Receipts/Chalmers_Review_Receipts/evidence/logs/SRAdmissibilityAudit.log`

- original: `experiments/chalmers_gr_sr_qm_qualia_review/Chalmers_Review_Receipts/Chalmers_Review_Receipts/evidence/logs/SRAdmissibilityAudit.log`
- sha256: `fd01d76fe65d407daaae1283f0e05a6eb699f15943e3e2d9f936bb4821ee0fdd`
- words: 35

```text
'IndependentReview.SRAdmissibility.original_sr_witness_is_inconsistent' does not depend on any axioms
'IndependentReview.SRAdmissibility.valid_histories_share_endpoints_and_differ_in_proper_time' does not depend on any axioms
'IndependentReview.SRAdmissibility.valid_endpoint_pair_has_no_proper_time_reconstructor' does not depend on any axioms
'IndependentReview.SRAdmissibility.original_sr_report_distinguishes_valid_endpoint_pair' does not depend on any axioms
'IndependentReview.SRAdmissibility.unchecked_record_accepts_score_above_probability_range' does not depend on any axioms

```

## `experiments/chalmers_gr_sr_qm_qualia_review/Chalmers_Review_Receipts/Chalmers_Review_Receipts/evidence/logs/UnifiedPullbackObstruction.log`

- original: `experiments/chalmers_gr_sr_qm_qualia_review/Chalmers_Review_Receipts/Chalmers_Review_Receipts/evidence/logs/UnifiedPullbackObstruction.log`
- sha256: `1197757c22752b2260813b15b7958a8fad4822c4070dbcb60065afba5bc240f4`
- words: 127

```text
'Chalmers.UnifiedPullbackObstruction.no_null_lift_over_iff_not_in_image' does not depend on any axioms
'Chalmers.UnifiedPullbackObstruction.no_compatible_null_lift_iff_not_in_image' does not depend on any axioms
'Chalmers.UnifiedPullbackObstruction.fixed_history_null_counterpart_iff' does not depend on any axioms
'Chalmers.UnifiedPullbackObstruction.fiber_disjoint_iff_fiber_constant' does not depend on any axioms
'Chalmers.UnifiedPullbackObstruction.fiber_disjoint_iff_predicate_extractor' does not depend on any axioms
'Chalmers.UnifiedPullbackObstruction.fin_any_eq_true_iff' depends on axioms: [propext]
'Chalmers.UnifiedPullbackObstruction.fiber_disjoint_iff_bool_extractor' depends on axioms: [propext]
'Chalmers.UnifiedPullbackObstruction.bind_map_dist' does not depend on any axioms
'Chalmers.UnifiedPullbackObstruction.bind_dist_congr' does not depend on any axioms
'Chalmers.UnifiedPullbackObstruction.dark_copy_dist_eq_base' does not depend on any axioms
'Chalmers.UnifiedPullbackObstruction.dark_copy_preserves_all_protocol_distributions' does not depend on any axioms
'Chalmers.UnifiedPullbackObstruction.dark_copy_deterministic_trace_invariant' does not depend on any axioms
'Chalmers.UnifiedPullbackObstruction.qorder_not_lt_bot' does not depend on any axioms
'Chalmers.UnifiedPullbackObstruction.strict_mirroring_excludes_bot' does not depend on any axioms
'Chalmers.UnifiedPullbackObstruction.weak_monotonicity_allows_constant_bot' does not depend on any axioms
'Chalmers.UnifiedPullbackObstruction.finite_weak_monotonicity_collapse_witness' does not depend on any axioms
'Chalmers.UnifiedPullbackObstruction.conditional_sm_requires_bridge_license' does not depend on any axioms
'Chalmers.UnifiedPullbackObstruction.presence_premise_boundary_separation' does not depend on any axioms
'Chalmers.UnifiedPullbackObstruction.finite_inhabited_pullback_coexistence_and_exclusion' depends on axioms: [propext]

```

## `experiments/chalmers_gr_sr_qm_qualia_review/Chalmers_Review_Receipts/Chalmers_Review_Receipts/evidence/logs/WitnessedSecondEndErasure.log`

- original: `experiments/chalmers_gr_sr_qm_qualia_review/Chalmers_Review_Receipts/Chalmers_Review_Receipts/evidence/logs/WitnessedSecondEndErasure.log`
- sha256: `7b80b5e2e36397d03147a90fb50c4713eca5adca8e604a5ea2b2e9bf9074d872`
- words: 32

```text
'Chalmers.WitnessedSecondEndErasure.p_equals_np_iff_second_end_erasure' does not depend on any axioms
'Chalmers.WitnessedSecondEndErasure.fnModel_inP_and_inNP_iff_nonempty_decidablePred' depends on axioms: [propext]
'Chalmers.WitnessedSecondEndErasure.boundedQuery_outputLength_inNP_not_inP' depends on axioms: [propext, Quot.sound]
'Chalmers.WitnessedSecondEndErasure.shared_first_end_section_exists_no_swap_equivariant_section' does not depend on any axioms
'Chalmers.WitnessedSecondEndErasure.second_end_erasure_instantiates_core_obstruction_schema' does not depend on any axioms

```

## `experiments/chalmers_gr_sr_qm_qualia_review/Chalmers_Review_Receipts/Chalmers_Review_Receipts/sources/paper(1).md`

- original: `experiments/chalmers_gr_sr_qm_qualia_review/Chalmers_Review_Receipts/Chalmers_Review_Receipts/sources/paper(1).md`
- sha256: `fb82310ff44afa182c15b05958b19de982c7ce1c630bc71834e90219f14f1408`
- words: 12233

```markdown
# Chalmers Has No Zombie?

*Perspectival projection obstructions across relativistic clocks, nonclassical quantum subsystems, reflective revision, and lived appearance*

**Jeremy H. Carroll** · Consolidated working manuscript on declared terms  
**AuthorityEffect:** None. Executable checks verify exact algebraic, finite-automaton, and formal kernel relations on their stated terms; no human-participant observations or spaceflight deployments are reported here as performed trials.

---

## Abstract

Two entangled spin-clock memories $(Q_A, Q_B)$ on circular Schwarzschild geodesics ($r_A = 16m, r_B = 8m > 6m$) accumulate different proper times across one beacon gate $T$, shifting their relative quantum phase $\delta = \omega T G$ (`G > G_N > F`); pairwise spacelike local spin readouts $(k_A, k_B)$ (with archived independent local fair fallback $\xi_i \in \{\pm 1\}$ on missed clicks under outcome-independent detector efficiencies $(\eta_A, \eta_B)$) then drive two buffered push-pull colour pads $c_i(u) = h_i H + b_i L u$ that human participants actively explore at polar station $O$. The sharpest single-person trial is the **four-case counterphase matched movie**: independently randomizing slope $b_i \in \{\pm 1\}$ and first probe direction $d_i \in \{\pm 1\}$ (`u^{(d)} = (0, d, 0, -d, 0)`) across both resting tints $h_i \in \{\pm 1\}$ retains both matched five-frame movie pairs (`(3h, 3h+1, 3h, 3h-1, 3h)` and `(3h, 3h-1, 3h, 3h+1, 3h)`) while closing the blind motor-memory shortcut present when $b_i = d_i$. Asking the participant to **predict the signed direction of colour change $\operatorname{sgn}(c_i(+1) - c_i(0)) = b_i$ on a fresh positive push before executing it** caps movement-only predictors at **`1/2`** and frames-only predictors at **`1/2`** while the joint movement-and-appearance relation $b_i = d_i \operatorname{sgn}(c_{i,2} - c_{i,1})$ scores **`1`**. Across rival clock models, each station's local spin sign $k_i$ stays fair and the two independent booth polarity switches $(\ell_A, \ell_B)$ conceal the orbital correlation from the raw pair verdict—with the illustrative human-report and ballot tables, **$P(D = \mathrm{SAME} \mid x, y, \delta) = 51/100$ at every gravitational phase $\delta$**. The gravitational phase becomes visible **only when the ledger joins that ballot to $(\ell_A, \ell_B)$**: $C_D(\eta_A, \eta_B) = \eta_A \eta_B \cdot 2\sqrt{2}\,W V \cos(\delta - \delta_*)$ (`2.351246` at $\eta = 1$ or `1.904509 > 2|W| = 1.696512` at $\eta = 9/10$ on curved $G$, dropping to `0` on flat clock $F$ and exceeding the noisy rotor $2|W|V \approx 1.662582$ under conditionally independent local report errors and a Markovian ballot channel checked on held-out paired trials). One trial thus yields three distinct operational facts—**what the person could predict by acting, what the pair actually decided, and what the experimenter could recover only after opening the ledger**—while the participant's **pre-review sealed account** (`DER-16571`) records what acting felt like.

Within Omega Codex, every check holds on agreed **terms** (`Terms`, `supplies_terms`, `holds_on`) without an external viewer. Around that **main end-to-end experiment** (`M-ORB-PAD`), this manuscript organizes **companion studies** on a shared five-phase record schema—each declaring its own freshly prepared physical or stimulus copy, trial arm, and upstream input (`docs/unified_experiment_protocol.md`): (**Companion Arm `C-CHAIN-GHZ`**) closing the $3{,}584$-distribution classical stabilizer equivalence on a fresh three-qubit chain $A\text{--}B\text{--}C$ at $\tau = 4$ via one diagonal observable $D = (Z - X)/\sqrt{2}$ (ideal unit-efficiency benchmark $P_Q(\eta = 1) = (5 + \sqrt{2})/8 \approx 0.801777 > 3/4 = P_L$ under spacelike readouts, whereas at $90\%$ three-site detection with the specified bit-`0` fallback the all-issued win rate is $483/800 + (1539/16000)\sqrt{2} \approx 0.739780 < 3/4$, with violation starting above $\eta_* \approx 91.82\%$; contrasted with $P_{\mathrm{seq}} = 1$ under strict two-hop probe signaling on fixed/source-stamped $s$ and `3/4` on $s$-blind sequential probes when fair $s$ goes strictly to $O$, and kept separate from $\tau \in \{5, 7\}$ because setting $(Z_A, Z_B, X_C)$ at $\tau = 4$ erases $s$ from outcomes and post-measurement states); (**Companion Arm `C-CHAIN-CUT` & `C-LOOP-RING`**) unmeasured $\tau \in \{5, 7\}$ hidden-cut Breidbart decoding ($3/4 < (2 + \sqrt{2})/4 < 1$), legwise clock calibration (`DER-16570`), local accelerometry ($\le 0.18\,\mathrm{m/s^2}$), the five-spin Ising ring ($r^3 + r = 1$), the held-branch two-mass rate $\nu_e = |\delta|/(2\hbar)$, and the phase-reference-free clock triangle ($5/8$ at one copy; $(9 + 3\sqrt{2})/16$ across all $19$ sectors at two copies); (**Companion Arm `C-REUNION`**) Case M ($17/20 > 3/4$), Living Decision minimax floors ($11/16, 13/18, 203/288, 23/32$), and `L7` reset retention ($2, 4, 8$); and (**Companion Arm `C-RIM-FRESH`**) randomized pink-rim word revision (`"glowed"` $\mapsto$ `"haloed"`, lexical revision rather than bodily recoil) and `"I heard it again"` occurrence-freshness separation (`[o_0, o_0]` vs `[o_0, o_1]` presenting `[a, a]`), evaluated against Chalmers's pointwise pullback $U \times_X V$ (`Proposition 1`), Strict Mirroring (`SM` vs `WM`), `Proposition 2` ($U \times \{0, 1\}$), and `NT` bijection invariance. Finally, mapping **Perspectival Projection Obstructions on Local Terms** across Quantum Mechanics, General Relativity, a six-rung Self-Awareness ladder (from `2`-state minimal Rung-4 latches up to separating `2`-query internal gate probing under secret hardware faults from a `108`-transition command-ID copier), and Qualia shows what structure unifies them while `FiniteCorrespondenceGate` (`DER-15009`) blocks reductive collapse and keeps the constitutive acquaintance bridge explicitly open.

---

## 1. What Did the Pink Squares Do to My Sentence?

"The pink squares glowed a little bit." I can give you that sentence (`w`), and tomorrow you can repeat every word unchanged. Now return to the squares themselves. Perhaps *haloed* is the more accurate word: if the brightness gathered just outside the boundary rather than across the interior face, `"glowed"` placed the emphasis in the wrong region, and a second look can lead me to withdraw the word `"glowed"` (`CH-01`). Throughout this manuscript, `"the pink edge made me withdraw 'glowed'"` denotes **lexical and judgmental revision of a descriptive word under renewed visual inspection**, never a physical motor recoil or bodily retreat from a stimulus ([`docs/antibody_catalog.md`](docs/antibody_catalog.md) `AB-PHEN-01`).

Reading the stored sentence tomorrow ($\omega_2$) is itself a lived episode, yet its link to yesterday's display factors strictly through the verbal record $w$. Ask me today whether the left square looked brighter at the rim than the right. Yesterday I might have compared the two rims and remembered the ordering; I might have compared them and forgotten; or I might have seen the display without ever forming that comparison. All three histories map to the same sentence $w$. Asking me to *remember harder* in the third history asks me to retrieve a verdict that was never formed. Looking again today ($\omega_1$) places the live boundary contrast and the candidate word together inside one comparison, where the edge can defeat `"glowed"` in favour of `"haloed"`, even though today's comparison does not retroactively identify which of the three histories occurred yesterday.

Beside this lived episode $\omega_1$, place Chalmers's physical duplicate, Jeremy prime ([Chalmers, *The Two-Dimensional Argument Against Materialism*](https://consc.net/papers/2dargument.html)). Grant the duplicate the same display, illumination, ocular optics, neural trajectories, and subsequent re-inspections; the same word catches in his throat and revises `"glowed"` to `"haloed"` for every physical reason present in my history $u$. Chalmers asks whether all of $u$ can occur in complete experiential absence. My conjecture is that subtracting how the boundary stood out *for me* breaks an internal relation of the corrective episode itself; my obligation is to state on explicit mathematical terms what physical projections do and do not force, and where an independent constitutive bridge enters.

### 1.1 Adverbial Priority, Relational Binding, and Agreed Terms

Two foundational commitments organize the inquiry:

1. **Adverbial priority and relational binding (`GR-Q2`, `QP-04`):** Experiencing is approached here as an ongoing activity (*distinguishing as occurring*), within which **adverbial manner** (that a boundary stands out in a lived act of attending, probing, or revising) and **adjectival character** (the specific rim-concentrated pink so articulated) are kept distinct as investigative aspects rather than reified into two separate mental substances (`AB-PHEN-07`; [D'Ambrosio, *A New Perceptual Adverbialism*](https://doi.org/10.5840/jphil2019116826)). Any representation adequate to that distinction must preserve relational incidence rather than flat feature inventories (`GR-BIND`): an ungrouped bag `{redly, blue-ly, squarely, circularly}` identifies `{(red, square), (blue, circle)}` with `{(blue, square), (red, circle)}`, collapses directional attitudes (*I fear your departure* versus *You fear my departure*), and conflates perceptual modes (*seeing*, *remembering*, and *thinking about* pink). At the same time, an unexperienced relational table also preserves tuple incidence while remaining invariant under dark-copy extensions and private label permutations (`AB-MINED-04`), so structural binding is necessary for representational adequacy without certifying phenomenal acquaintance.
2. **Force on agreed `Terms` (`AGENTS.md`):** A result in this repository has force on **terms** (`Terms`, `supplies_terms`, `holds_on`) — the shared distinctions, record formats, calibration rules, and handoff checks that must obtain between the parties for a comparison to count. There is no outside viewer, and the list of terms remains open. A **receipt** (`Receipt`) records what was checked against those terms.

### 1.2 Perspectival Projections, the Main End-to-End Experiment, and Companion Trial Arms

Let $H$ be a set of histories allowed by the declared terms, $q : H \to R$ a coarse record or subsystem projection, and $O : H \to A$ a target readout or continuation outcome law. By `ReportDescent` ([`ReportDescent.lean`](../../lean4/Reasoning/ReportDescent.lean), `DER-13002`), $O$ factors through $q$ on realized histories if and only if $O$ is constant on every $q$-fiber:

$$
q(h_1) = q(h_2) \implies O(h_1) = O(h_2).
$$

Conversely, exhibiting $h_1, h_2 \in H$ with **identical coarse report $q(h_1) = q(h_2)$ and distinct target $O(h_1) \ne O(h_2)$** (never the inverted arrow, `AB-MINED-01`) witnesses a **projection obstruction** (`MinResidue` in [`EngineObstructionGate.lean`](../../lean4/WitnessedDifference/EngineObstructionGate.lean), `DER-15050`). Across a family of allowed continuations $C$, adjoining the continuation-response profile $D_C(h)$ produces $(q(h), D_C(h))$, the coarsest refinement of $q$ sufficient for $C$ ([`ResidueRefinement.lean`](../../lean4/WitnessedDifference/ResidueRefinement.lean), `DER-15020..15022`). My working candidate for an embodied agent on public operational terms is that ongoing activity of projecting and refining carried distinctions.

To test how far that operational structure reaches—and where it stops—Sections 2–5 organize the consolidated sources under [`sources/`](README.md) around **one main end-to-end causal experiment (`M-ORB-PAD`)** paired with **explicitly separated companion trial arms** ([`docs/unified_experiment_protocol.md`](docs/unified_experiment_protocol.md)) on one five-phase zero-postselection record schema. Keeping prepared copies and upstream inputs distinct across arms is essential (`AB-WAVE2-07`): on the three-qubit chain $A\text{--}B\text{--}C$ at $\tau = 4$, setting $(x, y) = (0, 0)$ (`Z_A, Z_B, X_C`) produces identical outcome probabilities (`1/4` on `000, 001, 110, 111`) and **identical conditional post-measurement density matrices** for both cue signs $s \in \{0, 1\}$ (`ghz_zzx_setting_erases_cue_sign` in [`lean4/GhzBellSeparation.lean`](lean4/GhzBellSeparation.lean)), leaving zero cue information (`1/2` ceiling) for any subsequent $\tau \in \{5, 7\}$ decoder on that copy:

| Arm ID & Role | Prepared Copy & Upstream Input | Core Obstruction & Exact Separation Checked on Declared Terms |
| --- | --- | --- |
| **`M-ORB-PAD` (Main End-to-End, §§2.2, 4.2)** | One orbital spin pair $(Q_A, Q_B)$ at $(16m, 8m)$; gate $T$, spacelike $(x, y)$, switches $(\ell_i, h_i, d_i)$ | Geodesic phase $G > G_N > F$ leaves local spin marginals fair: **4-case matched-movie pre-push prediction** hits `1` joint vs `1/2` motor-only and `1/2` frames-only across all $\delta$, raw ballot stays at **$P(D = \mathrm{SAME} \mid x, y, \delta) = 51/100$** (switches conceal phase), ledger-joined $C_D(\eta_A,\eta_B) = \eta_A\eta_B \cdot 2\sqrt{2}WV\cos(\delta-\delta_*)$ under outcome-independent loss shifts across clock models (`2.351246` at $\eta=1$, `1.904509 > 2|W| = 1.696512` at $\eta=9/10$, `0` on flat $F$), and sealed testimony (`DER-16571`) records felt character separately. |
| **`C-CHAIN-GHZ` (Companion, §3.1–3.2)** | Fresh $A\text{--}B\text{--}C$ chain halted destructively at $\tau = 4$ ($\Delta\tau_{\mathrm{out}} = 6$, spacelike $(x, y)$) | Diagonal axis $D = (Z - X)/\sqrt{2}$ breaks $3{,}584$-case classical stabilizer equivalence: ideal benchmark $P_Q(\eta = 1) = (5 + \sqrt{2})/8 \approx 0.801777 > 3/4 = P_L$ under spacelike latches, vs $0.739780 < 3/4$ at $\eta = 9/10$ under bit-`0` loss fallback (violation above $\eta_* \approx 91.82\%$), $P_{\mathrm{seq}} = 1$ on fixed/source-stamped $s$, and `3/4` on $s$-blind sequential probes. |
| **`C-CHAIN-CUT` & `C-LOOP-RING` (Companion, §§2.1, 2.3–2.4, 3.3)** | Fresh unmeasured $A\text{--}B\text{--}C$ chain at $\tau \in \{5, 7\}$; $6$/$12$-qubit clock loop; $5$-spin ring | Lapse $2/3$ vs flat $1$; hidden-cut decoding $3/4 < (2 + \sqrt{2})/4 < 1$ with $I(t; s) = 0$; `DER-16570` legwise calibration & $\le 0.18\,\mathrm{m/s^2}$ accelerometry; 2-copy loop $(9 + 3\sqrt{2})/16$ across $19$ sectors; 5-spin $r^3 + r = 1$. |
| **`C-REUNION` (Companion, §§4.1, 4.3)** | Fresh Case M $|\Phi^+\rangle$ pair or $8$-packet $(p, g, c)$ carrier under reset menu $\mathcal{M}$ | Case M $17/20 > 3/4$; Living Decision minimax $11/16, 13/18, 203/288, 23/32$; `P1/L4` law $43/50$ vs $1/2$; `L7` retention $(2, 4, 8)$; `4`-packet revision $(16, 4, 2, 1)$. |
| **`C-RIM-FRESH` (Companion, §§1.3, 5)** | Independently randomized two-look rim display & $[o_0, o_0]$ vs $[o_0, o_1]$ schedule | Lexical revision `"glowed"` $\mapsto$ `"haloed"`; `"I heard it again"` freshness separation (`1` vs `2`); pullback $U \times_X V$ (`Prop. 1`); `SM` ($4/64$ non-$\bot$) vs `WM` ($20/64$ with $\bot$); `Prop. 2` $U \times \{0, 1\}$ vs `NT` bijection invariance. |

Every arm records five ordered phases without postselection: **(0) pre-trial calibration and parameter freeze** (including held-out paired report calibration), **(1) arm-scoped copy preparation and evolution**, **(2) pairwise spacelike apparatus latches** on quantum arms with predeclared fallback bits, **(3) active exploration, pre-push or lexical commitment, and pre-review sealed testimony at $O$**, and **(4) post-commitment unsealing and held-out perturbation checks**.

### 1.3 Acquiring a Second Occurrence as Fresh (`"I Heard It Again"`: `[a, a]` on `W`)

Before any relativistic or quantum embellishment, counting a second look or sound already exposes a sharp boundary in the repository spine (`UM-08`, `AB-PHEN-09`). At the floor, `OWE-203` supplies `U0` (one free orbit with two exchangeable ends), `DER-800` ([`UnnamedStructure.lean`](../../lean4/research/unnamed_structure/C2/UnnamedStructure.lean)) counts one occurrence class, and `OWE-05` ([`BridgeObligationReductions.lean`](../../lean4/WitnessedDifference/BridgeObligationReductions.lean) `DER-56`) keeps open what licenses reading that structure from a received mark `<>`. At succession, `DER-14201` ([`WCodeSuccession.lean`](../../lean4/WitnessedDifference/WCodeSuccession.lean)) builds `NCode` and occurrence histories `OccHist` / `countH` in the reflected code universe (discharging `OWE-250` once steps are supplied), while `OWE-07` asks what makes the next step fire rather than incrementing on every reread. And at the one-bit boundary, `DER-209` ([`SideRecordMinimum.lean`](../../lean4/SideRecordMinimum.lean)) shows that when one available mark is compatible with two target answers, `1` additional bit is necessary and sufficient to encode which answer holds—while explicitly excluding the encoder that supplies that bit.

In [`lean4/ReflectiveRevisionBoundary.lean`](lean4/ReflectiveRevisionBoundary.lean) and [`code/python/self_awareness_revision_audit.py`](code/python/self_awareness_revision_audit.py), let one occurrence `o_0` read twice (`[o_0, o_0]`) and two distinct occurrences `o_0 ≠ o_1` read once each (`[o_0, o_1]`) both present the same mark pair `[a, a]` to witness `W`:

- **Token-only control (`token_only_witness_indistinguishable_on_reread_vs_fresh`, `no_token_only_counter_counts_distinct_occurrences`):** Starting `W` in the same state `s_0` with input `[a, a]`, its first update agrees across the cases and its second update agrees too (`0/64` two-state and `0/729` three-state token-only machines output `(1, 2)`): `readingCounterRun` outputs `(2, 2)` (counting readings), while `markSeenLatchRun` outputs `(1, 1)` (deduplicating mark types).
- **Separating operations and activating terms:** (i) **Locus-addressed write-on-read stamping** (`write_on_read_locus_stamp_separates_fresh_from_reread`) stamps the addressed locus `(a, false) ↦ (a, true)` on contact and increments iff unspent, outputting **`1`** on `[o_0, o_0]` and **`2`** on `[o_0, o_1]` (`o_0 ≠ o_1`), activated by **locus-coupled state mutation** (collapsing to `(2, 2)` under read-only `passiveReadStep` and `(1, 1)` under locus aliasing); (ii) **Intervening boundary release** (`intervening_boundary_gap_separates_fresh_from_reread`) uses a `1`-bit `held : Bool` onset latch on `Option α` to output **`1`** on sustained `[some a, some a]` and **`2`** on gapped `[some a, none, some a]`. Absent either activating operation, `one_freshness_bit_necessary_and_sufficient_on_second_read` prices external disambiguation at `1` freshness bit (`0` bits fails). *"I heard it again"* stands on its own terms as the first-person datum; Companion Arm `C-RIM-FRESH` tests empirically under what gap or re-sampling perturbations a participant keeps reporting two (`DER-16571`).

---

<a id="4-which-spacetime-history-does-the-duplicate-get"></a>

## 2. Stage I: Relativistic Proper-Time Clocks, Hidden-Cut Decoding, and Legwise Calibration

### 2.1 Static Schwarzschild Lapse Ratio $2/3$, Carrier Subsystems, and Chart Invariance

"Jeremy at this instant" conceals a spacetime projection. Looking and looking again span a worldline segment. Already in flat Minkowski spacetime, if one clock waits for coordinate interval $T$ while a twin travels out and back at speed $3c/5$, the traveller accumulates $T\sqrt{1 - 9/25} = 4T/5$; keeping only the shared departure and reunion endpoints discards $T/5$. Dragging metric $g$, worldline $\gamma$, and boundary coincidences $(e_1, e_2)$ together along a diffeomorphism $\varphi$ leaves elapsed proper time $\Delta\tau = \int \sqrt{-g(\dot{\gamma}, \dot{\gamma})}/c$ invariant (`Descends` on the diffeomorphism quotient $q_{\mathrm{diff}}$). By contrast, an apparatus-only projection $q_{\mathrm{app}}$ that keeps local instructions and surveyed areal radii while omitting the metric parameter $r_s$ collides flat and curved histories with distinct observable clock ratios ([`sources/chalmers_v1/three_family_section_skeleton.md`](sources/chalmers_v1/three_family_section_skeleton.md)).

To couple proper time directly to subsystem memory (`CH-02`; [`docs/correction_carriers.md`](docs/correction_carriers.md), [`code/python/correction_carriers.py`](code/python/correction_carriers.py)), initialize three persistent qubits $A, B, C$ in $|000\rangle$. At network proper tick $\tau = 0$, an incoming cue carrying a fair bit $s \in \{0, 1\}$ in $|\psi_s\rangle = (|0\rangle + (-1)^s|1\rangle)/\sqrt{2}$ swaps into $A$ and departs in $|0\rangle$. Computational-basis counts on $|\psi_s\rangle$ yield $(1/2, 1/2)$ for both signs, whereas a Hadamard gate turns the relative phase into $(1, 0)$ versus $(0, 1)$ (`QM-020`; [`BornNormalizationLaws.lean`](../../lean4/WitnessedDifference/BornNormalizationLaws.lean)). With nearest-neighbour fanout $F = \mathrm{CNOT}_{B \to A}\mathrm{CNOT}_{B \to C}$, the chain runs one fixed proper-time schedule: $\mathrm{SWAP}_{AB}$ at $\tau = 1$ ($|0\rangle|\psi_s\rangle|0\rangle$), $F$ at $\tau = 3$ ($|\mathrm{GHZ}_s\rangle = (|000\rangle + (-1)^s|111\rangle)/\sqrt{2}$), $F$ at $\tau = 5$ ($|0\rangle|\psi_s\rangle|0\rangle$), $H_B$ at $\tau = 7$ ($|0\rangle|s\rangle|0\rangle$), $F$ at $\tau = 9$ ($|s, s, s\rangle$), and $H_A H_B H_C$ at $\tau = 11$ ($|\psi_s\rangle^{\otimes 3}$).

Supply a static Schwarzschild exterior of radius $r_s = 2GM/c^2 = L$ ($c = L = 1$; [S. M. Carroll, *Lecture Notes on General Relativity*](https://arxiv.org/abs/gr-qc/9712019)). Hold the shielded chain at static areal radius $r_{\mathrm{in}} = 4L/3$ and the pulse emitter at $r_{\mathrm{out}} = 16L/7$. Their static lapse factors $N(r) = \sqrt{1 - L/r}$ are $N_{\mathrm{in}} = 1/2$ and $N_{\mathrm{out}} = 3/4$, giving exact received-to-emitted proper-time ratio $N_{\mathrm{in}}/N_{\mathrm{out}} = \mathbf{2/3}$ (versus $1$ in Minkowski space at the same areal radii):

| Outer proper gap $\Delta\tau_{\mathrm{out}}$ | Metric term ($r_s/L$) | Inner proper tick $\tau$ | Smallest carrier at readout | Smallest fixed carrier across cuts $\le \tau$ | Smallest erasure forcing $1/2$ |
| ---: | :---: | ---: | :---: | :---: | :---: |
| $3$ | $1$ (curved) | $2$ | $B$ | $AB$ | $B$ |
| $6$ | $1$ (curved) | $4$ | $ABC$ | $ABC$ | $A$ or $B$ or $C$ |
| $18$ | $1$ (curved) | $12$ | $A$ or $B$ or $C$ | $ABC$ | $ABC$ |
| $6$ | $0$ (flat control) | $6$ | $B$ | $ABC$ | $B$ |

**Carrier cardinality lower bound:** For the **task** of recovering parity $s \oplus q$ with probability $1$ across all four fair pairs $(s, q) \in \{0, 1\}^2$, within the **comparison class** of register subsets $M \subseteq \{A, B, C\}$ accessed either via $X$/$Z$ CNOT ports onto fresh $|\psi_q\rangle$ or via arbitrary reduced states $\rho_M(s)$, priced by **cost measure** register cardinality $|M|$, the exact minima at $\tau \in \{2, 4, 12\}$ are $(1, 3, 1)$ at readout and $(2, 3, 3)$ for one fixed subset required to retain orthogonal supports across every intervening pulse cut. Re-expressing the $\Delta\tau_{\mathrm{out}} = 6$ curved run in the rescaled coordinate $u = (r/L)t$ shifts coordinate intervals from $(\Delta t_{\mathrm{emit}}, \Delta t_{\mathrm{recv}}) = (8, 8)$ to $(\Delta u_{\mathrm{emit}}, \Delta u_{\mathrm{recv}}) = (128/7, 32/3)$ while multiplying by chart clock rate $(1/2)/(4/3) = 3/8$ recovers the identical inner proper time $\tau = 4$ and carrier $ABC$. Note two strict fences: classical chart reparametrization ($t$ versus $u$) is smooth gauge relabelling rather than quantum operator incompatibility (`AB-MINED-03`), and each observer's biology evolves at unit rate in local proper time—lapse ratios govern cross-worldline comparisons and deadlines, not intrinsic neural tempo (`AB-PHYS-06`).

In the companion static optical benchmark `B1` (`GR-04`), hovering stations at $r_U = 100r_s/19$ ($N_U = 9/10$) and $r_L = 16r_s/7$ ($N_L = 3/4$) have clock ratio $5/6$ and shift upward $540\,\mathrm{nm}$ light to $648\,\mathrm{nm}$ while preserving decoded source bits. In the Reunion stationary camera benchmarks ([`sources/gerunds_reunion_astra/paper.md`](sources/gerunds_reunion_astra/paper.md) §2), two planet receiver hours at $30\,\mathrm{fps}$ (`216,000` frames) span $40$ Julian years at $R = 175{,}320$ (`Case V`, $97.4\,\mathrm{min}$ ship spacing) and $40$ hours at $R = 20$ (`Case H`, $2/3\,\mathrm{s}$ spacing), with integrated four-bin exposures $(1, 1, 0, 0)$ versus $(0, 0, 1, 1)$ colliding on the full two-hour film while separating on a half-frame exposure. For the **task** of realizing stationary lapse ratio $R > 1$ in a Schwarzschild exterior, within the **comparison class** of supported static radial segments satisfying outward proper acceleration $a(\ell) \le a_{\max}$ everywhere, priced by **cost measure** proper radial slice separation $D_1 = \int dr / N(r)$, integrating $d\ln N / d\ell = a/c^2$ yields $D_1 \ge c^2 \ln(R)/a_{\max}$ (`~11.70 ly` in `V`, `~2.90 ly` in `H` at $1g$).

### 2.2 Equatorial Circular Geodesics ($16m, 8m$) vs. Kinematic and Potential Rivals

Because static hovering requires continuous thrust, Stage I also places spin-clock memories $Q_A, Q_B$ on thrust-free **equatorial circular timelike geodesics** at areal radii $r_A = 16m$ and $r_B = 8m$ ($m = GM/c^2$), both strictly outside the timelike ISCO $r_{\mathrm{ISCO}} = 6m$ and null photon sphere $3m$ (`AB-PHYS-05`; [`sources/qualia_qm_gr_probe/task2_answer.md`](sources/qualia_qm_gr_probe/task2_answer.md), `QP-01`). Referenced to a static polar-axis beacon $O$ at $r_0 = 10^5 m$ ($f(r) = 1 - 2m/r$), local orbital speed satisfies $v_i^2/c^2 = m/(r_i - 2m)$ ($1/14$ at $Q_A$, $1/6$ at $Q_B$), giving exact proper-to-coordinate rate $g_i = \sqrt{f(r_i)}\sqrt{1 - v_i^2/c^2} = \sqrt{1 - 3m/r_i}$ ($g_A = \sqrt{13/16}$, $g_B = \sqrt{5/8}$). Across two axial marker pulses separated by $T$ on $O$'s clock, exact rational square enclosures in [`code/python/unified_ghz_bell_probe.py`](code/python/unified_ghz_bell_probe.py) separate three differential clock-rate laws:

1. **Full Schwarzschild geodesic rate:** $G = \dfrac{\sqrt{13/16} - \sqrt{5/8}}{\sqrt{49999/50000}} \approx 0.1108195120$ (setting reference phase $\delta_* = \omega T G$ at $\omega/(2\pi) = 100\,\mathrm{Hz}$, $T \approx 1.040516384\,\mathrm{s}$).
2. **Calibrated flat transverse-Doppler rival:** $F = \sqrt{13/14} - \sqrt{5/6} \approx 0.0507531825$, shifted by $\omega T(F - G) = -25\pi/2 \equiv -\pi/2 \pmod{2\pi}$ so $\cos(\delta_F - \delta_*) = 0$.
3. **Leading Newtonian-potential-plus-SR rival:** $G_N = \dfrac{\frac{15}{16}\sqrt{13/14} - \frac{7}{8}\sqrt{5/6}}{99999/100000} \approx 0.1046365880$, leaving phase mismatch $\omega T(G - G_N) \approx 4.042246\,\mathrm{rad}$ ($\cos(\delta_N - \delta_*) \approx -0.6211$).

### 2.3 Entangled Clock Reunion and Hidden-Cut Clock Decoding ($3/4 < (2 + \sqrt{2})/4 < 1$)

In the two-clock reunion thought experiment (`CH-07`; [`sources/chalmers_v1/paper_v1.md`](sources/chalmers_v1/paper_v1.md) §4.1; [Sorci et al.](https://www.nist.gov/publications/quantum-signatures-proper-time-optical-ion-clocks); [Nichol et al.](https://doi.org/10.1038/s41586-022-05088-z)), two clocks initialized in $(|01\rangle + |10\rangle)/\sqrt{2}$ accumulate relative route phase $\phi = \omega(\tau_A - \tau_B) \in \{\pm \pi/2\}$, giving matching-sign flash probability $P(\text{flash} \mid \phi, \theta) = [1 + \cos(\phi - \theta)]/2$. Under a fair route coin, any fixed dial $\theta$ averages to $1/2$, whereas receiving the partner's route bit before readout sets $\theta = \phi$ and raises ideal flash probability to $1$.

On the three-qubit chain $A\text{--}B\text{--}C$, pause with equal probability $1/2$ immediately after pulse $\tau = 5$ (where $B$ holds $|s_X\rangle$ with $\rho_s^{(5)} = \frac{1}{2}(I + (-1)^s X)$) or pulse $\tau = 7$ (where $H_B$ has rotated $B$ to $|s_Z\rangle = |s\rangle$ with $\rho_s^{(7)} = \frac{1}{2}(I + (-1)^s Z)$), independently of fair $s, q \in \{0, 1\}$ (`CH-03`; [`lean4/GhzBellSeparation.lean`](lean4/GhzBellSeparation.lean)):

- **Hidden-cut recovery bounds:** For the **task** of returning $s \oplus q$ on a single trial across equiprobable cut $t \in \{5, 7\}$ and fair $(s, q)$, priced by **score measure** success probability $P_{\mathrm{win}}$ (equivalently error floor $1 - P_{\mathrm{win}}$):
  1. Within the **comparison class** of cut-blind mixtures of fixed $X_B$ and $Z_B$ CNOT ports, $P_{\mathrm{ports}}^* = \mathbf{3/4}$ (`fixed_port_mixture_three_quarters`).
  2. Within the **comparison class** of arbitrary cut-blind joint quantum POVMs on $ABC P$, discriminating $\bar{\rho}_0 - \bar{\rho}_1 = \frac{1}{2}(X_B + Z_B)$ ($\|\Delta\|_1 = \sqrt{2}$) enforces the Helstrom ceiling $P_{\mathrm{fixed\ POVM}}^* = \mathbf{(2 + \sqrt{2})/4} \approx 0.853553$, attained at **each cut individually** by measuring the Breidbart observable $(X_B + Z_B)/\sqrt{2}$ on $B$ and $X_P$ on the probe (`hidden_cut_clock_hierarchy`).
  3. When the clock record reveals $t \in \{5, 7\}$ prior to basis selection, choosing $X_B$ at $\tau = 5$ and $Z_B$ at $\tau = 7$ achieves $P_{\mathrm{cut\ known}}^* = \mathbf{1}$ (`revealed_cut_hits_unity`). Because $I(t; s) = 0$ (`clock_carries_zero_cue_bias`), the clock supplies zero information about $s$; it identifies which basis recovers the stored distinction ($\forall t\,\exists D_t$ versus $\exists D\,\forall t$, `AB-WAVE2-03`).

### 2.4 Legwise Clock Calibration (`DER-16570`) and Local Accelerometer Separation

Stage I closes two classical clock-mimicry loopholes (`GR-02`, `GR-06`):

- **Legwise passage calibration (`DER-16570`, [`EncounterClocks.lean`](../../lean4/Reasoning/EncounterClocks.lean)):** For rational tick unit $h > 0$, `calibrated_iff_forward_elapsed` shows that positive leg weights match independent clock increments across every composed `Forward` itinerary if and only if they match on each single forward leg. On identical twin signal-counter pairs `home = [(5,5),(5,5)]` and `traveler = [(2,8),(8,2)]` (`twin_same_signals`), symmetric combinators agreeing on balanced legs $(k, k) \mapsto k$ yield **all three qualitative twin orderings** (`twin_three_orderings`): `(10, 4)` under `min`, `(10, 10)` under arithmetic mean, and `(10, 16)` under `max`, whereas supplying the quadratic Lorentzian rule $(\Delta\tau/h)^2 = u v$ per leg selects `(10, 8)` (`twin_product_choice`), and `twin_supplied_rate` checks exact Schwarzschild leg durations ($10\,\mathrm{s}$ static versus $8\,\mathrm{s}$ moving at $3c/5$ at $r = 4r_s/3$, and $8\,\mathrm{s}$ static at $r = 25r_s/9$).
- **Accelerometer bound against Rindler optical mimics (`AB-WAVE2-05`):** On the radial line $100, 200, 400\,r_s$ ($T_0 = 10{,}000\,\mathrm{s}$), one transverse common-boost Minkowski arrangement reproduces all six directed optical clock transfers of the stationary Schwarzschild model (`GR-LIVE-FIT`). For the **task** of separating stationary Schwarzschild hover at $L = 200r_s$ from flat stationary common-boost mimics matching the reciprocal $C\text{--}L$ timing and lapse ratio $\sqrt{199/198}$, within that **comparison class** of common-boost flat worldlines, priced by **cost measure** crew proper acceleration $a_L$ (and accelerometer error bound $\epsilon$), flat boost requires $a_L \ge 0.751792\,\mathrm{m/s^2}$ whereas Schwarzschild hover requires $a_S \approx 0.375681\,\mathrm{m/s^2}$; an accelerometer with error $\epsilon \le 0.18\,\mathrm{m/s^2}$ around threshold $0.56\,\mathrm{m/s^2}$ separates them cleanly.

---

## 3. Stage II: Closing the Stabilizer Gap at $\tau = 4$, Travelling-Probe Audit, and Multipartite Obstructions

### 3.1 Closing the $3{,}584$-Case Classical Control Gap via $D = (Z - X)/\sqrt{2}$

In the original $X/Z$ port search ([`code/python/classical_control.py`](code/python/classical_control.py)), assigning two classical bits $(x_i, z_i) \in \{0, 1\}^2$ to each register $i \in \{A, B, C\}$ with Hadamard swapping $x_i \leftrightarrow z_i$ and CNOT updating $x_B \leftarrow x_B \oplus x_T, z_T \leftarrow z_T \oplus z_B$ reproduces all $2 \times 7 \times 8 \times 8 \times 2 \times 2 = \mathbf{3{,}584}$ quantum probe distributions identically (`CH-02`). Finding an intervention on the same chain where quantum mechanics and local classical hidden states diverge was left open in [`sources/chalmers_v1/paper_v1.md`](sources/chalmers_v1/paper_v1.md) §2.

Stage II closes that gap at inner proper time $\tau = 4$ (selected in Stage I by outer emission gap $6$ in the curved Schwarzschild exterior), where the chain holds $|\mathrm{GHZ}_s\rangle = (|000\rangle + (-1)^s|111\rangle)/\sqrt{2}$, by adding **one non-Clifford diagonal observable** at $A$ (`CH-04`; [`lean4/GhzBellSeparation.lean`](lean4/GhzBellSeparation.lean), [`code/python/unified_ghz_bell_probe.py`](code/python/unified_ghz_bell_probe.py)):

- **Settings and observables:** $A$ draws fresh fair $x \in \{0, 1\}$ and measures $A_0 = Z$ or $A_1 = D = (Z - X)/\sqrt{2}$, latching $a \in \{0, 1\}$; $B$ draws fresh fair $y \in \{0, 1\}$ and measures $B_0 = Z$ or $B_1 = X$, latching $b \in \{0, 1\}$; $C$ always measures $C_0 = X$, latching $c \in \{0, 1\}$. Every issued slot is retained in the denominator with local fallback bit `0` on detector loss (`AB-PHYS-09`).
- **Ideal ($\eta = 1$) quantum benchmark, three-site detector-loss reversal at $\eta = 9/10$, and $s$-branch scoring (`AB-WAVE2-02`, `AB-WAVE2-09`):** On $|\mathrm{GHZ}_s\rangle$ at unit efficiency ($\eta_A = \eta_B = \eta_C = 1$), $\langle Z_A Z_B \rangle = +1$, $\langle Z_A X_B X_C \rangle = 0$, $\langle D_A Z_B \rangle = +1/\sqrt{2}$, and $\langle D_A X_B X_C \rangle = -(-1)^s/\sqrt{2}$. Scoring $(0,0): a \oplus b = 0$, $(0,1): a \oplus b \oplus c = s$, $(1,0): a \oplus b = 0$, and $(1,1): a \oplus b \oplus c = 1 \oplus s$ yields ideal per-input win rates $\bigl(1,\; \tfrac{1}{2},\; \tfrac{2+\sqrt{2}}{4},\; \tfrac{2+\sqrt{2}}{4}\bigr)$ and **ideal ($\eta = 1$) benchmark**
  $$
  P_Q(\eta = 1) = \frac{5 + \sqrt{2}}{8} \approx 0.801777 \qquad \bigl(S_Q(\eta = 1) = 1 + \sqrt{2} \approx 2.414214 > 2\bigr).
  $$
  Under independent, setting- and outcome-independent site efficiencies $(\eta_A, \eta_B, \eta_C)$ with the specified deterministic bit-`0` fallback ($R_i = I_i K_i + (1 - I_i)$), the all-issued win probability for either cue sign is $P_Q^{\mathrm{det}\text{-}0}(\eta_A, \eta_B, \eta_C) = \frac{4 + \eta_A\eta_B + 2(1-\eta_A)(1-\eta_B)}{8} + \frac{\eta_A\eta_B(1+\eta_C)}{8\sqrt{2}}$ (`ghz_deterministic_zero_fallback_loss_reversal_and_threshold`, `ghz_asymmetric_zero_fallback_closed_form_and_cue_invariance` in [`lean4/GhzBellSeparation.lean`](lean4/GhzBellSeparation.lean)). At symmetric $\eta = 9/10$ ($90\%$ detection at each of the three sites), the all-issued win rate for **either** cue sign $s \in \{0, 1\}$ drops to $\frac{483}{800} + \frac{1539\sqrt{2}}{16000} \approx \mathbf{0.739780} < \frac{3}{4} = 0.75$, reversing the headline violation below the classical ceiling; under this loss model on $\eta \in [0, 1]$, $P_Q^{\mathrm{det}\text{-}0}(\eta) > 3/4$ holds iff $\eta^2(1 + \eta)^2 > 2(4 - 3\eta)^2$, starting above $\eta_* = \frac{\sqrt{19 + 22\sqrt{2}} - (1 + 3\sqrt{2})}{2} \approx 0.918196$ ($\approx 91.82\%$; $\frac{183639}{200000} < \eta_* < \frac{229549}{250000}$), whereas the two-site main arm `M-ORB-PAD` uses independent fair fallback and still clears $2|W| = 1.696512$ at $90\%$ efficiency ($1.904509$). Crucially, an unconditioned uniform mixture over $s \in \{0, 1\}$ collapses $|\mathrm{GHZ}_s\rangle\langle\mathrm{GHZ}_s|$ to the diagonal state $\frac{1}{2}(|000\rangle\langle 000| + |111\rangle\langle 111|)$ and drops fixed-$s$ scoring to $(10 + \sqrt{2})/16 < 3/4$ (`ghz_cue_branch_parity_and_dephasing_control`). Stage II therefore either fixes $s = 0$ at preparation or delivers the prepared cue sign $s$ strictly to the future interlock $O$ (never to $A, B, C$ before latching).
- **Local classical upper bound:** For the **task** of satisfying those four $s$-indexed parity equations across uniform settings $(x, y) \in \{0, 1\}^2$ on all issued trials, within the **comparison class** of setting-independent, noncommunicating local classical shared-randomness mixtures over the $32$ deterministic assignments $(a_0, a_1, b_0, b_1, c) \in \{0, 1\}^5$, priced by **score measure** average win probability $P_L$ (or failure floor $1 - P_L \ge 1/4$), XORing the four left-hand sides cancels every local bit in pairs ($0$) while the right-hand sides XOR to $0 \oplus s \oplus 0 \oplus (1 \oplus s) = 1$. At most $3$ of $4$ conditions hold ($16$ strategies score $3/4$; $0$ score $4/4$), so $P_L \le \mathbf{3/4}$ (`weighted_convex_ghz_bound`). In $\mathbb{Q}(\sqrt{2})$, $4(5 + \sqrt{2}) = 20 + 4\sqrt{2} > 24$ since $(4\sqrt{2})^2 = 32 > 16$ (`ghz_quantum_exceeds_local_bound`), establishing exact ideal nonclassical advantage $P_Q(\eta = 1) - P_L = (\sqrt{2} - 1)/8$ (and positive all-issued advantage whenever $\eta > \eta_* \approx 91.82\%$ under bit-`0` fallback).

### 3.2 Travelling-Probe Causal Accounting: Sequential Channel vs. Spacelike Readouts

In [`code/python/correction_carriers.py`](code/python/correction_carriers.py), one probe qubit travelled sequentially $A \to B \to C$. Introducing local setting choices $(x, y)$ exposes an essential causal distinction (`AB-WAVE2-01`, `AB-PHYS-02`, `AB-PHYS-03`):

| Readout Architecture | Causal Relation Among $(A, B, C)$ | Classical Shared-Randomness Ceiling | Exact Diagnostic Outcome |
| --- | --- | ---: | --- |
| **II-A1: Sequential probe, fixed or source-stamped $s$ ($A \to B \to C$)** | $A \prec B \prec C$ ($s$ fixed or carried from $\tau = 0$) | $P_{\mathrm{seq}} = 1$ | 1-bit hops $m_{AB} = x$, $m_{BC} = (m_{AB} \oplus s) y$ with Charlie receiving strictly $m_{BC}$ win $4/4$ (`strict_two_hop_probe_wins_all_four`), and $c = \lambda_3$ on $m_{BC} = 0$ matches **all $32$ Born cells** $P_Q(a,b,c \mid x,y,s)$ over $\mathbb{Q}(\sqrt{2})$. |
| **II-A2: Sequential probe, $s$-blind stations (fair $s \to O$ only)** | $A \prec B \prec C$ (zero source bit about fair $s$) | $P_{\mathrm{seq,blind}} \le 3/4$ | Both $y = 1$ targets (`s` and `1 \oplus s`) remain independent fair guesses (`1/2` each), capping all `16,384` deterministic $s$-blind sequential strategies at `6/8 = 3/4` (`s_blind_two_hop_probe_bounded_by_three_quarters`, `AB-WAVE2-08`). |
| **II-B: Spacelike local readouts + future interlock $O$** | Pairwise spacelike $[t_i^{\mathrm{in}}, t_i^{\mathrm{latch}}]$ | $P_L \le 3/4$ | Setting $m_{AB} = 0, m_{BC} = 0$ keeps $C$ (`c = \lambda_3`) pointwise invariant across $(x, y)$ at score $3/4$ (`blocked_two_hop_probe_reduces_to_local_bound`); quantum $|\mathrm{GHZ}_s\rangle$ carries $(-1)^s$ in its quantum phase and achieves ideal $P_Q(\eta = 1) = (5 + \sqrt{2})/8 > 3/4$ (and $> 3/4$ for $\eta > \eta_* \approx 91.82\%$ under bit-`0` fallback) without classical $s$ at $A, B, C$. |

Spacelike isolation is certified by explicit metric light-cone inequalities (for example, $|\Delta t| < \approx 0.334\,\mu\mathrm{s}$ at $100\,\mathrm{m}$ flat separation, or radial null integrals in curved exteriors). Spacelike separation removes a frame-independent ordering of the latches without erasing local outcomes, and pooling packets at $O$ evaluates conditional statistics without retroactively altering past detector records.

### 3.3 Five-Spin Ising Ring, Two-Mass QGEM Rate, and Two-Copy Clock Triangle

Stage II integrates three further quantum-gravitational and multipartite projection witnesses:

1. **Five-spin Ising ring marginal retraction (`CH-05`; [`code/python/verify_paper.py`](code/python/verify_paper.py); [Hein, Eisert and Briegel](https://arxiv.org/abs/quant-ph/0307130)):** Five qubits initialized in $|+\rangle^{\otimes 5}$ under $H = J\sum_{j=0}^4 Z_j Z_{j+1}$ at $t_* = \pi/(4|J|)$ reach a five-cycle graph state $\rho$ whose product-of-marginals retraction $\Pi\rho = I_{32}/32$ agrees with $\rho$ on **all ten two-spin density matrices** ($I_4/4$) while failing every three-spin stabilizer $K_j = Z_{j-1} X_j Z_{j+1}$ ($\langle K_j \rangle_\rho = -1$, $P_\rho(K_j = -1) = 1$ versus $\langle K_j \rangle_{\Pi\rho} = 0$, $P_{\Pi\rho}(K_j = -1) = 1/2$).
   - *Additive vertex-gauge lower bound:* For the **task** of cancelling the five oriented edge discrepancies $(-1, -1, -1, -1, -1)$ around the five-cycle, within the **comparison class** of vertex potentials $\alpha \in \mathbb{R}^5$ shifting edge $j \to j+1$ by $\alpha_{j+1} - \alpha_j$, priced by **cost measure** mean absolute residual $\frac{1}{5}\sum_j |-1 - (\alpha_{j+1} - \alpha_j)|$, $\sum_j (\alpha_{j+1} - \alpha_j) = 0$ forces residual $\ge 1$.
   - *Product-state approximation lower bound:* For the **task** of matching $\rho$ across the $15$ observables $\{X_j, Z_j, K_j\}_{j=0}^4$, within the **comparison class** of factorized five-spin product states $\sigma = \bigotimes_{j=0}^4 \sigma_j$ (kept distinct from convex mixtures of product states), priced by **cost measure** maximum expectation error $d = \max_O |\langle O \rangle_\rho - \langle O \rangle_\sigma|$, factorizability $|\langle K_j \rangle_\sigma| \le d^3$ forces $1 \le d + d^3$, attained at the unique real root $r \approx 0.682328$ of $r^3 + r = 1$ via uniform Bloch coordinates $(-r, 0, r)$. When two shielded copies of this ring evolve on the Stage I worldlines ($4L/3$ versus $16L/7$), laboratory proper time sets $\langle K_j \rangle = -\sin^2(2J\tau)$, yielding $-1$ on the upper ring and $-3/4$ on the lower ring. The relocated action-phase note ([`sources/qm_path_integral_projection/paper.md`](sources/qm_path_integral_projection/paper.md), [`sources/qm_path_integral_projection/lean4/FiniteProjection.lean`](sources/qm_path_integral_projection/lean4/FiniteProjection.lean), `PI-01`..`PI-06`) uses the $+1$ graph-circuit convention $\prod \mathrm{CZ}\, H^{\otimes 5}|0\rangle^{\otimes 5}$, whose amplitudes are mapped entry-by-entry into the $-1$ Ising state by the factorized unitary $\bigotimes_{j=0}^4 Z_j$ while keeping all $15$ one- and two-spin marginals (`180` entries) equal to $I_2/2$ and $I_4/4$; its `1/2` worst-case error bound (`PI-03A/B`) applies to arbitrary classical predictors $f(q_{\le 2}(\sigma))$ estimating fixed $F_j(\sigma) = \operatorname{Tr}(K_j\sigma)$ on $\{\rho_{C_5}, I_{32}/32\}$, while adding one all-$X$ measurement context (`4` local contexts total, zero postselection) separates the $C_5$ Bell-local ceiling $B = \sum_{j=0}^4 \langle K_j \rangle - \langle X^{\otimes 5} \rangle \le 4$ across all `1,024` deterministic $X/Z$ assignments from the quantum value $B_Q = 5 - (-1) = 6$ ($v > 2/3$ under white noise, `PI-02C`, [`c5_bell_local_ceiling_four_vs_quantum_six`](lean4/EnactedProcessCalculus.lean)).
2. **Held-branch two-mass correlation rate (`CH-06`; [Bose et al.](https://arxiv.org/abs/1707.06050)):** For two localized branch pairs at separations $d_{ab}$ under Newtonian branch energies $E_{ab} = -Gm_A m_B / d_{ab}$ starting from $|++\rangle$, the alternating sum $\delta = E_{00} - E_{01} - E_{10} + E_{11}$ cancels single-mass shifts and fixes the initial trace-norm departure rate from the marginal product at $\nu_e = |\delta|/(2\hbar) = Gm_A m_B a^2 / [\hbar d(d^2 - a^2)]$ for collinear displacements $a < d$. At $a = 1, d = 3, Gm_A m_B/\hbar = 1$, $\nu_e = 1/24$, reaching concurrence $C = 1$ and trace-norm defect $D_e = C + C^2/2 = 3/2$ at $t = 12\pi$, with short-time lower window $D_e(t) \ge \nu_e t - 24 g^2 t^2$ (and $D(2.50\,\mathrm{s}) \ge 0.00913$ on the review generator in [`reviews/README.md`](reviews/README.md)). Inferring quantum-gravitational mediation beyond this stated branch Hamiltonian requires separate mediator terms.

<a id="42-three-labs-can-read-one-loop-phase"></a>

3. **Phase-reference-free three-lab clock triangle at one and two copies (`CH-07`; [Helstrom](https://www.sciencedirect.com/science/article/pii/S0019995867903026)):** On an oriented triangle $A \to B \to C \to A$ without a shared phase reference, each edge prepares $(|0_i 1_j\rangle + e^{-i\phi_e}|1_i 0_j\rangle)/\sqrt{2}$ under equal-prior hypotheses $H_0 = (0, 0, 0)$ versus $H_\pi = (0, 0, \pi)$ (a degree-one loop holonomy $\Phi = \sum_e \phi_e \equiv \pi \pmod{2\pi}$, realizable gravitationally or in flat spacetime via an out-and-back detour at speed $\sqrt{3}c/2$ on one clock at $C$, whereas promising a single scalar elapsed time per vertex makes $H_0$ certain before measurement). For the **task** of discriminating $H_0$ from $H_\pi$ under equal priors, within the **comparison class** of local measurement effects commuting with each lab's total excitation number $N_v$ followed by classical pooling at $O$, priced by **score measure** success probability $P_{\mathrm{succ}}$ (or Bayes error $1 - P_{\mathrm{succ}}$):
   - *One copy per edge ($6$ qubits):* Every single-lab marginal is $I_4/4$; any two labs are bounded by $P_{\mathrm{succ}} \le 1/2$ because tracing out the third lab annihilates $|10\rangle\langle 01|$; three labs measuring local swap signs $\{|00\rangle, |11\rangle, (|10\rangle \pm |01\rangle)/\sqrt{2}\}$ attain the dephased Helstrom ceiling $1/4 + (3/4)(1/2) = \mathbf{5/8} = 0.625$ (`verify_paper.py`).
   - *Two copies per edge ($12$ qubits, $\mathbb{C}^{4096}$):* Decomposing into all **$19$ joint local-number sectors** $(n_A, n_B, n_C)$ gives sector weights and conditional Helstrom ceilings `10/64` at `9/10` on `(2,2,2)`, six `Perm(1,2,3)` sectors of `6/64` each at `1/2 + sqrt(2)/3`, six `Perm(0,3,3) U Perm(1,1,4)` sectors of `2/64` at `1/2`, and six `Perm(0,2,4)` sectors of `1/64` at `1/2`. Applying the **vertex-asymmetric local gauge** $D_A = \mathrm{diag}(1, i)$ ($D_B = D_C = I_2$) yields $18$-outcome rank-1 local POVMs at each lab ($5{,}832$ joint outcomes) attaining the full joint Helstrom benchmark across all $19$ sectors simultaneously (`unified_ghz_bell_probe.py`):
     $$
     P_{\mathrm{succ}}^{(2\text{-copy})} = \frac{9 + 3\sqrt{2}}{16} \approx 0.827665.
     $$

---

## 4. Stage III: Reunion, Living Decision, Active Colour-Pad Crossover, Retention, and Testimony

### 4.1 Case M Spacelike Coordination and Living Decision Minimax Floors

At the polar-axis station $O$, Stage III connects apparatus outcomes to multi-agent commitment under relativistic timing constraints ([`sources/gerunds_reunion_astra/paper.md`](sources/gerunds_reunion_astra/paper.md), `GR-05`, `GR-06`):

- **Case M rational Bell coordination (`GR-05`; [`T06Verified.lean`](sources/gerunds_reunion_astra/lean4/T06Verified.lean), [`EncounterPayoff.lean`](sources/gerunds_reunion_astra/lean4/EncounterPayoff.lean), [`EncounterSchedule.lean`](sources/gerunds_reunion_astra/lean4/EncounterSchedule.lean)):** On $|\Phi^+\rangle$ with crew observables $A_0 = Z, A_1 = X$ and Bob's $B_{0,1} = (3Z \pm 4X)/5$ ($S = 14/5$) across bilateral spacelike windows (`197 s` and `205 s` causal margins; all refusals and missed gates retained in the issued-trial denominator, contrasting with classical double-click postselection which reaches $S_{\mathrm{post}} = 4$ at $1/4$ coincidence rate while scoring $S_{\mathrm{all}} = 3/2$ across scheduled slots, `AB-PHYS-09`), quantum coordination achieves $p_{\mathrm{win}} = 1/2 + S/8 = \mathbf{17/20} = 68/80$ against the local classical upper bound $\mathbf{3/4} = 60/80$ ([Clauser et al.](https://journals.aps.org/prl/abstract/10.1103/PhysRevLett.23.880); [Cleve et al.](https://arxiv.org/abs/quant-ph/0404076)). Approximating `T06`'s $16$-cell distribution within `IsLocal D l` incurs exact repair floors $\ell_1 \ge 4/5$, $\mathrm{TV} \ge 1/10$, and signed quasi-probability negativity $\mathrm{negMass} \ge 1/5$ ([`ChshRepairFloor.lean`](../../lean4/WitnessedDifference/ChshRepairFloor.lean), `DER-200`).
- **The Living Decision and Lamp/Reserve Consent (`GR-06`; [`code/python/replay.py`](sources/gerunds_reunion_astra/code/python/replay.py), [`code/rust/README.md`](code/rust/README.md)):** At supported radial stations $100, 200, 400\,r_s$, an uncalibrated clock-zero offset $\delta \in \{0, 1\}$ on Bob's display cutoff $300.5$ leaves identical local crew records while selecting opposite branches (`communicate` versus `measure`). Exact branch recovery requires $k \ge 2$ calibration symbols ($1$ retained pretrial pulse bit at display $-102$, or $2$ pulses when affine clock rate $805/807$ versus $1$ is also uncalibrated). When $\delta$ remains uncalibrated and no prior weights are supplied, for the **task** of maximizing worst-branch issued-trial success against Bob's fixed program, within the **comparison class** of all binary qubit POVMs $(I \pm M)/2$ on the crew's half of $|\Phi^+\rangle$, priced by **score measure** worst-case win probability, exact optimization yields credence thresholds $3/8$ ($x = 0$) and $4/9$ ($x = 1$), post-cue minimax floors **$11/16$** ($x = 0$) and **$13/18$** ($x = 1$), cue-specific uniform average **$203/288$** across all four cue-to-branch maps, and pre-cue common-offset optimum **$23/32$**. Companion lamp/reserve controls (`6` versus `3` reserve units at notice transit `3` versus `8` ticks) separate colour labels, forecast correctness, stated premise truth, and consent to act.

### 4.2 Main End-to-End Trial (`M-ORB-PAD`): Four-Case Matched-Movie Prediction, Missed-Click Attenuation, Channel Terms, and Three-Record Response (`L9`)

In two isolated booths at $O$, spacelike outcomes $k_A, k_B \in \{\pm 1\}$ from the Stage I circular-orbit spin memories $Q_A, Q_B$ ($16m, 8m$, visibility $V = 49/50 = 0.98$, analyzer phases tuned to $\delta_* = \omega T G$, with **archived independent local fair fallback** $\xi_i \in \{\pm 1\}$ on missed clicks; [`laboratory_and_space_tests.md`](sources/gerunds_reunion_astra/docs/laboratory_and_space_tests.md) line 160) combine with independent fair polarity switches $\ell_i \in \{\pm 1\}$, resting tints $h_i \in \{\pm 1\}$, and **first probe directions** $d_i \in \{\pm 1\}$ (`u^{(d)} = (0, d, 0, -d, 0)`) to set pad type $z_i = \ell_i k_i$ and chromatic slope $b_i = h_i z_i$, driving spring-centered push-pull pads $c_i(u) = h_i H + b_i L u$ ($0 < L < H$, $|u| \le 1$; `QP-02`, `QP-03`). With click indicators $I_i \in \{0, 1\}$, fair replacement signs give $E_{\mathrm{rec}}^{\mathrm{fair}}(x, y) = \mathbb{E}[I_A I_B K_A K_B \mid x, y]$. Obtaining $E_{\mathrm{rec}}^{\mathrm{fair}}(x, y) = \eta_A \eta_B E_{\mathrm{ideal}}(x, y)$ across all issued slots requires that the joint click rate factor **and** detected pairs preserve the ideal mean parity—secured by requiring the click-flag pair $(I_A, I_B)$ to be jointly independent of $(K_A, K_B, x, y)$ with independent site rates, $\mathbb{P}(I_A = i_A, I_B = i_B \mid K_A, K_B, x, y) = \eta_A^{i_A}(1-\eta_A)^{1-i_A}\eta_B^{i_B}(1-\eta_B)^{1-i_B}$ (`AB-PHYS-15`, `state_dependent_loss_breaks_fair_fallback_attenuation` in [`lean4/GhzBellSeparation.lean`](lean4/GhzBellSeparation.lean): if $K_A, K_B \in \{\pm 1\}$ are independent fair ideal signs with $E_{\mathrm{ideal}} = 0$ and each detector clicks only on $+1$, click flags remain independent with $\eta_A = \eta_B = 1/2$ yet independent fair fallbacks give $E_{\mathrm{rec}}^{\mathrm{fair}} = 1/4 \ne 0$). Assigning deterministic `+1` to missed detections would instead shift $E_{\mathrm{rec}}^{(+1)} = \eta^2 E_{\mathrm{ideal}} + (1 - \eta)^2$ and turn the flat-clock zero into $C_D = 2(1 - \eta)^2 W = 0.02\,W = 6627/390625$ at $\eta = 9/10$ (`AB-PHYS-14`, `missed_click_fallback_offset_vs_fair_attenuation`), an additive offset no single visibility scalar can absorb.

- **Four-case matched-movie pre-push prediction (`AB-PHYS-14`):** In the two-case subset $\{(b=+1, d=+1), (b=-1, d=-1)\}$ at $h = +1$, $b = d$, allowing an eyes-closed motor-memory strategy ($\hat{b} = d$) to score `2/2 = 1` without viewing any frame. Independently randomizing $(b_i, d_i) \in \{\pm 1\}^2$ across all **four** cases per resting tint $h_i \in \{\pm 1\}$ (`8` equiprobable encounters) retains **both counterphase matched-movie pairs**—`(3h, 3h+1, 3h, 3h-1, 3h)` for $bd = +1$ and `(3h, 3h-1, 3h, 3h+1, 3h)` for $bd = -1$—and asks each participant to **predict the signed direction of colour change $\operatorname{sgn}(c_i(+1) - c_i(0)) = b_i \in \{\pm 1\}$ before executing a fresh positive push** (`4` vs `2` at $h_i = +1$, `-2` vs `-4` at $h_i = -1$). Across uniform $(h_i, b_i, d_i) \in \{\pm 1\}^3$, **every** movement-only predictor scores **`1/2`** (`4/8`), **every** passive five-frame predictor scores **`1/2`** (`4/8`), and the joint movement-and-appearance predictor $\hat{b}_i = d_i \operatorname{sgn}(c_{i,2} - c_{i,1})$ scores **`1`** (`8/8`; `four_case_matched_movie_separates_joint_from_motor_and_frames` in [`lean4/ReflectiveRevisionBoundary.lean`](lean4/ReflectiveRevisionBoundary.lean)).
- **Conditional-independence and ballot-transfer terms (`AB-PHYS-13`):** Participants lock private estimates $r_i \in \{\pm 1\}$, exchange only $(r_A, r_B)$, and cast one binding `SAME`/`DIFFERENT` ballot $D \in \{\pm 1\}$. Bell nonlocality is tested strictly on the spacelike apparatus latches $(k_A, k_B)$ (`AB-PHYS-07`); for the downstream all-issued-trial ballot mean $M_{xy}(\eta_A, \eta_B) = \mathbb{E}[\ell_A \ell_B D \mid x, y]$ to factor as $\eta_A \eta_B W E_{\mathrm{ideal},xy}$ with $p_i = \frac{1}{4}\sum_{h,b} h b\,e_i(h, b)$, $j = \frac{1}{4}\sum_{a,b'} a b'\,d(a, b')$, and $W = j p_A p_B$, two explicit channel conditions from [`laboratory_and_space_tests.md`](sources/gerunds_reunion_astra/docs/laboratory_and_space_tests.md) are required: **(i) conditionally independent local report errors given the local stimuli**, $P(r_A, r_B \mid h_A, b_A, h_B, b_B, \ell_A, \ell_B, k_A, k_B, x, y) = P(r_A \mid h_A, b_A)\,P(r_B \mid h_B, b_B)$ (if both participants share a hidden fair sign $Z \in \{\pm 1\}$ with $r_i = Z \ell_i k_i$ and $D = r_A r_B$, separate calibrations give $p_A = p_B = 0$ while paired trials cancel $Z^2 = 1$ and yield $M_{xy} = E_{xy} \ne 0$!), and **(ii) a Markovian ballot channel depending only on locked $(r_A, r_B)$** (zero residual effect of true pad types within report cells) **that transfers unchanged from calibration to test**, audited on held-out paired trials via conditional covariance $\operatorname{Cov}(r_A, r_B \mid h_A, b_A, h_B, b_B) = 0$ (`verify_pad_channel_and_matched_movie` in [`code/python/unified_ghz_bell_probe.py`](code/python/unified_ghz_bell_probe.py)).
- **Three operational facts and one sealed account on a single `M-ORB-PAD` trial:** Under $P(k_A, k_B \mid x, y) = \frac{1}{4}[1 + k_A k_B V \cos(\alpha_x - \beta_y - \delta)]$ and the illustrative human-report and ballot tables ($e_i = 0.94 h b + 0.03 h + 0.02 b$, $d = 0.02 + 0.96 a b'$), each trial separates: **(1) what one person could predict by acting** — **`1` joint vs `1/2` motor-only and `1/2` frames-only** across all clock models (since each local spin sign $k_i$ is fair at every $\delta$); **(2) what the pair actually decided** — **$P(D = \mathrm{SAME} \mid x, y, \delta) = 51/100$ at every gravitational phase $\delta$** and setting pair $(x, y)$ (`raw_ballot_same_51_100_hides_phase` in [`lean4/ReflectiveRevisionBoundary.lean`](lean4/ReflectiveRevisionBoundary.lean)), because the independent polarity switches $(\ell_A, \ell_B)$ conceal the orbital correlation from the raw ballot ($\mathbb{E}[r_A r_B \mid x, y, \delta] = 0$, leaving only the $1/50$ ballot bias $d_0$; for general constant nuisance-bias tables $(e_{0,A}, e_{0,B}, d_0, d_A, d_B)$ the raw ballot stays at the phase-invariant constant $\frac{1}{2}(1 + d_0 + d_A e_{0,A} + d_B e_{0,B} + j e_{0,A} e_{0,B})$); **(3) what the experimenter could recover only after opening the ledger** — joining $D$ to $\ell_A \ell_B$ uncovers $C_D(\eta_A, \eta_B) = \eta_A \eta_B \cdot 2\sqrt{2}\,W V \cos(\delta - \delta_*)$ (`2.351246 * η_A η_B` on curved $G$, `-1.460355 * η_A η_B` on $G_N$, `0` on flat $F$, vs general Bell-local ceiling $2|W| = 1.696512$); and **(4) what acting felt like** — the **pre-review sealed first-person account** (`DER-16571`), locally invariant in stimulus distribution across $\delta$ and invariant on public marginals under `Prop. 2` and `NT`.

At $p_A = p_B = 47/50$, $j = 24/25$, $W = 13254/15625 = 0.848256$, and $V = 49/50 = 0.98$, the table below reports the **unit-efficiency ($\eta_A = \eta_B = 1$) benchmark** alongside the exact $\eta_A \eta_B$ all-issued-trial factor (at $\eta_A = \eta_B = 9/10$, $\frac{81}{100} \cdot 2\sqrt{2} W V \approx 1.904509 > 2|W| = \mathbf{1.696512}$, still exceeding the unattenuated general Bell-local ceiling without fair sampling, as well as the noisy equatorial rotor $2 W V = 649446/390625 \approx \mathbf{1.662582}$ at $\eta = 1$ or $1.346692$ at $\eta = 9/10$):

| Protocol Condition, Bound, or Selective Replacement ($\eta_A = \eta_B = 1$ benchmark; scale signal rows by $\eta_A \eta_B$ across all issued trials) | Exact Algebraic Contrast $C_D$ ($\eta = 1$) | Decimal Value ($\eta = 1$) | Four-Cell Signature $(M_{00}, M_{01}, M_{10}, M_{11})$ |
| --- | --- | ---: | --- |
| **Full protocol (QM + curved clock $G$ + two-role pad)** | $2\sqrt{2}\,W V = \dfrac{649446\sqrt{2}}{390625}$ | `2.351246` | $(W V / \sqrt{2})(+, +, +, -)$; raw apparatus $S_k = 2\sqrt{2}V \approx 2.771859 > 2$. |
| **General Bell-local ceiling (noiseless common-sign source)** | $2\,W = \dfrac{26508}{15625}$ | `1.696512` | $(W, W, W, W)$ with $E_{xy} = 1$ and raw $S_k = 2$; bounds all setting-independent local sources under the calibrated channel. |
| **Ablation 1 — Specific noisy shared equatorial rotor ($V = 49/50$)** | $2\,W V = \dfrac{649446}{390625}$ | `1.662582` | $(W V / 2)(+, +, +, -)$; raw $S_k = 1.96 < 2$. |
| **Ablation 2 — Flat clock $F$ replacing curved $G$** | $0$ | `0.000000` | $(W V / \sqrt{2})(+, -, -, -)$: non-zero cells cancel at $\delta_F - \delta_* = -25\pi/2$ ($G_N$ gives `-1.460355`). |
| **Ablation 3 — Resting-hue (adjectival) sensitivity removed** | $0$ | `0.000000` | $(0, 0, 0, 0)$: $p_i = 0$ in **every cell** while raw $S_k \approx 2.771859$ persists. |
| **Ablation 4 — Signed-transfer (adverbial) sensitivity removed** | $0$ | `0.000000` | $(0, 0, 0, 0)$: $p_i = 0$ in **every cell** while raw $S_k \approx 2.771859$ persists. |

### 4.3 Retention (`2, 4, 8`), Warrant Revision (`16, 4, 2, 1`), and Sealed Testimony (`DER-16571`)

Stage III embeds four complementary operational gates (`GR-03`, `GR-07`, `GR-08`, `UM-03`):

1. **Pre-readout joint forecast law (`P1`/`L4`):** On the eight-packet binary carrier $(p, g, c) \in \{0, 1\}^3$ under outcome blinding and conditional independence $D \perp K \mid (p, g, c, \text{nuisance})$ (`AB-PHYS-12`), $P(D = J) = (1 + v C)/2 = \mathbf{43/50}$ at $v = 9/10, C = 4/5$, falling to $1/2$ under full dephasing ($v = 0$) or across all $48$ deterministic two-bit policies missing one input bit. Tabletop phase programming calibrates the readout channel rather than measuring gravitational curvature (`AB-WAVE2-05`), and `L3` posture comparisons (`standing`, `supported`, `sitting`) are never relabelled as gravitational qualia (`AB-PHYS-06`).
2. **Eight-packet reset retention (`L7`, [`lean4/ReflectiveRevisionBoundary.lean`](lean4/ReflectiveRevisionBoundary.lean)):** Packets $(0,0,0)$ and $(1,1,0)$ share present parity $q = p \oplus g \oplus c = 0$ yet diverge to $0$ versus $1$ after single-coordinate reset $p := 0$. For the **task** of deterministic zero-error recovery of $q$ now and after any word in reset menu $\mathcal{M}$ without fresh external queries, within the **comparison class** of deterministic summaries $m : \{0, 1\}^3 \to \Sigma$ commuting with $\mathcal{M}$, priced by **cost measure** state cardinality $|\Sigma|$ ($\lceil \log_2 |\Sigma| \rceil$ bits), exact signature partitioning forces minima of **$2$** ($1$ bit) for $\mathcal{M} = \varnothing$, **$4$** ($2$ bits, $(q, g \oplus c)$) for $\mathcal{M} = \{p := 0\}^*$, and **$8$** ($3$ bits, $(p, g, c)$) for $\mathcal{M} = \{p := 0, g := 0, c := 0\}^*$ (`retention_signature_counts_2_4_8`).
3. **Four-packet warrant-gated revision (`16 → 4 → 2 → 1`):** Over packets $(x, z) \in \{0, 1\}^2$ pairing checked collapse obstruction $x$ with carried refusal flag $z$, requiring negation under relevant warrant flip $R(x, z) = (1 - x, z)$, invariance under irrelevant flag flip $N(x, z) = (x, 1 - z)$, and anchor $f(0, 0) = 0$ narrows $16 \to 4 \to 2 \to 1$ to $f(x, z) = x$ (`policy_census_16_4_2_1`), rejecting blind flag copying $z$ while still admitting a $1$-state, $4$-entry static lookup mimic (`static_four_packet_allows_lookup_mimic`).
4. **Sealed self-report testimony (`DER-16571`, [`EncounterTestimony.lean`](../../lean4/Reasoning/EncounterTestimony.lean)):** Participant $A$ seals her felt-uncertainty answer before opening post-trial packet $S$ and confirms speaker, event, and readback (`account_controls`). Across four stipulated histories sharing coarse packet $F$, adding $S$ resolves cue delivery (`adding_pulse_identifies_delivery`), yet **every** predetermined proxy on $(F, S)$ fails on at least one row (`proxy_disagrees`); appending $A$'s confirmed answer recovers all four histories (`sharing_answer_recovers`). Per `AB-WAVE2-06` (`GR-09`), assistant-proposed decompositions in the Reunion archive (`G02/G03` figure/foil, `G06` fill/outline, `T10` `ma-lu/sa-lu/ma-ri`) and legacy `.ps1` defect `GR-DEF1` remain quarantined from Jeremy's descriptions.

---

## 5. Stage IV: Pointwise Pullback, Strict Mirroring, and Dark-Copy Invariance

### 5.1 Proposition 1 and the Pointwise Pullback $U \times_X V$

Let $W$ be a proposed class of possible histories with a designated individual and occasion, $Q : W \to U$ the complete physical description on the agreed terms (including the three-qubit chain, relativistic clocks, spacelike Bell latches, pad excursions, neural dynamics, and spoken revisions), and $E : W \to \{0, 1\}$ an independently specified indicator taking value $1$ when something is present to the individual ($Z_1$) and $0$ under complete experiential absence ($Z_0$).

**Proposition 1 (Pointwise and fiberwise null-lift criteria; `CH-08`, [`lean4/UnifiedPullbackObstruction.lean`](lean4/UnifiedPullbackObstruction.lean)).** *Fix a conscious physical history $u = Q(w)$ ($w \in Z_1$). An experience-free counterpart exists in $W$ over this single history $u$ if and only if $u \in Q(Z_0)$ (`fixed_history_null_counterpart_iff`). Globally across $W$, no physical fiber contains both a present and an absent occasion if and only if $Q(Z_0) \cap Q(Z_1) = \varnothing$, which holds if and only if $E$ factors through an indicator on $\operatorname{im}(Q)$ (`fiber_disjoint_iff_predicate_extractor`; constructive `Bool` extractor on `Fin n` without `Classical.choice` in `fiber_disjoint_iff_bool_extractor`).*

Fixing one history $u$ blocks a quantifier error (`AB-PHEN-02`): Chalmers needs only **one existential null lift** over this $u$, not a uniform consciousness-subtraction operator across all of $W$. Let $V$ be phenomenal characterizations with independently specified null subset $V_0 \subset V$, and let $r : U \to X$, $s : V \to X$ map physical and phenomenal descriptions onto a shared relational stalk $X$:

$$
U \times_X V := \bigl\{(u, v) \in U \times V : r(u) = s(v)\bigr\}.
$$

While keeping a conscious realization $(u, v_1)$ ($v_1 \in V \setminus V_0$, $r(u) = s(v_1)$) inhabited in $U \times_X V$ (`finite_inhabited_pullback_coexistence_and_exclusion`, `AB-MINED-02`), no compatible null lift exists over $u$ **if and only if**

$$
r(u) \notin s(V_0) \qquad \Longleftrightarrow \qquad s^{-1}\bigl(r(u)\bigr) \cap V_0 = \varnothing \qquad (\texttt{no\_compatible\_null\_lift\_iff\_not\_in\_image}).
$$

Note also why $V_0$ cannot be defined by a numerical expectation hitting zero: shifting a ring observable $K_j \mapsto K_j + 2I$ leaves every inter-state expectation gap unchanged while making every expectation strictly positive. Experiential absence requires independent specification.

### 5.2 Randomized Rim Re-Probing, Strict Mirroring (`SM`), and the Presence-Premise Boundary

Stage IV makes the public operational half of the pink-squares episode testable without postselection (`CH-01`; [O'Regan and Noë](https://doi.org/10.1017/S0140525X01000115)): hold the first display fixed, log the initial word (`"glowed"`), and independently randomize (i) the second rim profile, (ii) the candidate caption, and (iii) live visual access to the rim versus occluded caption replay, retaining `"keep my first answer"` and `"neither"` across every issued trial.

Withdrawing `"glowed"` does not by itself supply a numerical inequality. Suppose an additional comparison trial $c$ on a fixed rim-contrast rating scale yields strict empirical inequality $v(c) < v(O)$ (where silent seeing with no recorded rating leaves the antecedent vacuous: `no report` $\not\Rightarrow$ `no experience`), and map occasions into a phenomenal poset $(Q_\bot, \le_Q)$ with least element $\bot$ representing complete absence of edge appearance (`CH-09`, `AB-PHEN-04`; [`lean4/UnifiedPullbackObstruction.lean`](lean4/UnifiedPullbackObstruction.lean), [`code/python/self_awareness_revision_audit.py`](code/python/self_awareness_revision_audit.py)):

1. **Strict Mirroring (`SM`: $v(p) < v(q) \implies \phi(p) <_Q \phi(q)$):** Given $v(c) < v(O)$, assigning $\phi(O) = \bot$ would force $\phi(c) <_Q \bot$, contradicting $\bot$ being least; hence $\phi(O) \ne \bot$ (`strict_mirroring_excludes_bot`). Across $3$ strictly ordered trials mapped into $4$-level $Q_\bot = \{\bot, q_1, q_2, q_3\}$ ($64$ candidate lifts), `SM` admits exactly **$4/64$** lifts, all $4$ satisfying $\phi(O) \ne \bot$.
2. **Weak Monotonicity Collapse ($v(p) \le v(q) \implies \phi(p) \le_Q \phi(q)$):** Replacing strict inequality by $\le_Q$ admits **$20/64$** lifts, **including the constant all-dark assignment $\phi \equiv \bot$** (`weak_monotonicity_allows_constant_bot`, `finite_weak_monotonicity_collapse_witness`).
3. **Step-3 Presence-Premise Boundary (`presence_premise_boundary_separation`):** Applying `SM` unrestrictedly to every physical rating pair $v(c) < v(O)$ grants $\phi_C(O) \ne \bot$ to a $2$-state automatic photodiode comparator; restricting `SM` by any purely physical or functional qualification includes physical duplicate $D$; and licensing `SM` via the first-person bridge $P_s(c, O)$ (*"this correction was present to $s$"*) secures $\phi_{\mathrm{me}}(O) \ne \bot$ through acquaintance while $(v(c) < v(O),\; P_D = \mathrm{False},\; \phi_D \equiv \bot)$ satisfies $P_D \implies \mathrm{SM}(\phi_D)$ vacuously on $D$.

### 5.3 Proposition 2 Dark-Copy Extension ($U \times \{0, 1\}$) vs. `NT` Bijection Invariance

Two distinct invariance theorems sharpen what public measurements leave open (`CH-10`, `CH-11`, `QP-05`):

- **Proposition 2 — Dark-copy product model (`AB-PHEN-03`, [`lean4/UnifiedPullbackObstruction.lean`](lean4/UnifiedPullbackObstruction.lean)):** For any physical state/history carrier $U$ and any family of single-step or outcome-adaptive stochastic interventions $T$, lift states to $U \times \{0, 1\}$, factor all physical readouts through the first coordinate, and lift interventions by $(u, e) \mapsto (T(u), e)$. By induction over protocol steps (`dark_copy_preserves_all_protocol_distributions`, checked across $32/32$ adaptive rational protocols in `self_awareness_revision_audit.py`), every joint physical outcome law—including Stage I's $(2 + \sqrt{2})/4 \to 1$ clock gain, Stage II's ideal $(5 + \sqrt{2})/8$ GHZ benchmark (or lossy $P_Q^{\mathrm{det}\text{-}0}(\eta)$) and $(9 + 3\sqrt{2})/16$ two-copy loop discrimination, Stage III's raw $51/100$ ballot and ledger-joined $C_D \approx 2.351246$ crossover, and Stage IV's `"glowed"` $\mapsto$ `"haloed"` revision—is **identical** on $e = 0$ (absent) and $e = 1$ (present). Calling $(\rho, \Pi\rho)$ on the five-spin ring a literal Chalmers zombie pair surrenders physical duplication because $K_j$ physically separates $\rho$ from $\Pi\rho$. Defeating $(u, 0)$ requires a constitutive or necessary law constraining $U \times_X V$ (`CH-11`; [Chalmers, *Absent Qualia, Fading Qualia, Dancing Qualia*](https://consc.net/papers/qualia.html)).
- **Non-Transfer (`NT`) bijective episode redescription (`AB-PHEN-08`, `AB-MINED-05`, [`lean4/ReflectiveRevisionBoundary.lean`](lean4/ReflectiveRevisionBoundary.lean)):** For any permutation $f \in \operatorname{Sym}(E)$ of private episode labels ($|E| \ge 2$), pushing episode priors forward by $f$ and pulling report kernels back by $f^{-1}$ leaves every public joint marginal unchanged (`nt_bijection_preserves_public_joint_marginals`, checked across all $24$ permutations of $4$ `(h, b)` episodes in `self_awareness_revision_audit.py`). Keep `NT` bijection invariance (*which* private quality label occupies an incidence slot on $|E| \ge 2$) strictly separate from Proposition 2's $U \times \{0, 1\}$ extension (*whether* any experience occurs at all): neither derives the other, Stage III's $C_D = 0$ ablations remove non-bijective functional sensitivities rather than testing invertible label swaps, and `NT` simultaneously blocks eliminativist claims that unidentifiability renders experience nonexistent.

---

## 6. The Ultimate Mystery Investigation: Four Pillars and the `N2` Non-Collapse Boundary

What formal architecture underpins General Relativity, Quantum Mechanics, Self-Awareness, and Qualia on declared terms without conflating them? Executed in full in [`docs/ultimate_mystery_synthesis.md`](docs/ultimate_mystery_synthesis.md) (`UM-01`–`UM-07`), the repository's answer is **Perspectival Projection Obstructions on Local Terms**, anchored in the Lean 4 spine from initial unglued occurrence (`DER-333`, [`Beginning.lean`](../../lean4/WitnessedDifference/Beginning.lean) `oneOcc`) and static-versus-active refusal (`DER-01`, [`PrimitiveDifference.lean`](../../lean4/PrimitiveDifference.lean) `recordRefusal` versus `recordNoRefusal`) through `ReportDescent` (`DER-13002`), `LocalGlobalObstructionSchema` (`DER-14502`, [`LocalGlobalObstructionSchema.lean`](../../lean4/WitnessedDifference/LocalGlobalObstructionSchema.lean)), and `EngineObstructionGate` (`DER-15050`, `MinResidue`).

### 6.1 Explicit Domain Maps and Externally Supplied Terms Across Pillars I–IV

In each pillar, coarse perspectival projections $q : H \to R$ diagnose exact fiber collisions and loop obstructions, while **irreducible domain-specific fiber terms must be supplied externally**:

1. **Pillar I — Quantum Mechanics:** Projections restrict states to commuting contexts (`DER-14502` `merminPeres_class_nonzero`, `ghz_class_nonzero`), marginal products ($\Pi\rho = I_{32}/32$ vs $K_j = -1$, $r^3 + r = 1$), computational-basis counts (`QM-020`), or local number sectors ($5/8$ at $1$ copy, $(9 + 3\sqrt{2})/16$ across $19$ sectors at $2$ copies), with nonclassical parity separation $P_Q(\eta = 1) = (5 + \sqrt{2})/8 > 3/4 = P_L$ at $\tau = 4$ via $D = (Z - X)/\sqrt{2}$ (ideal benchmark; $0.739780 < 3/4$ at $\eta = 9/10$ and $> 3/4$ above $\eta_* \approx 91.82\%$ under bit-`0` loss fallback). *Externally supplied terms:* complex Hilbert amplitudes (or $\mathbb{Q}(\sqrt{2}, i)$ with non-Clifford phases), tensor products, unitary generators, and the Born trace rule $\operatorname{tr}(\rho E)$—absent which `classical_control.py` matches all $3{,}584$ $X/Z$ stabilizer laws.
2. **Pillar II — General Relativity:** Projections quotient by diffeomorphisms ($q_{\mathrm{diff}}$, where proper time descends across static $t$ and rescaled $u = (r/L)t$) or forget the metric ($q_{\mathrm{app}}$, colliding Minkowski ratio $1$ with Schwarzschild $2/3$), paired with clock-cycle $1$-cochains ([`ClockComparison.lean`](../../lean4/WitnessedDifference/ClockComparison.lean)), circular geodesic clocks ($G > G_N > F$), hover bound $D_1 \ge c^2 \ln(R)/a_{\max}$, and accelerometer bound $\le 0.18\,\mathrm{m/s^2}$. *Externally supplied terms:* Lorentzian signature / quadratic leg law $(\Delta\tau)^2 = u v$ (`DER-16570` refutes deriving it from signal counts `(4, 10, 16)` alone, and `GR-T03`'s $b(t,x) = x/3$ refutes loop-only one-way calibration), gravitational field equations, null cones, and physical clock/accelerometer calibration.
3. **Pillar III — Self-Awareness and Reflective Agency (`UM-02`–`UM-04`, [`code/python/self_awareness_revision_audit.py`](code/python/self_awareness_revision_audit.py)):** Dossier §§4, 10 ([`sources/qualia_qm_gr_probe/thought_experience_research_dossier_v2.md`](sources/qualia_qm_gr_probe/thought_experience_research_dossier_v2.md)) require separating **six operational roles** without letting lower-rung success certify higher rungs. Under **comparison class** = nonempty deterministic Mealy transducers $(S, s_0, \Sigma, \delta, \lambda)$ and **cost measure** = internal state count $|S|$ ($\lceil \log_2 |S| \rceil$ state bits) and transition/entry count $|S|\cdot|\Sigma|$, exact finite enumeration constructs the smallest defeating mimic at every rung:

| Rung & Operational Role | Target Construction & Size | Smallest Defeating Finite Mimic (Passes This Rung, Fails Next) | Held-Out Separating Test (or Exact Boundary) |
| --- | --- | --- | --- |
| **1. Registration** | `recordRefusal` (`2` states, `1` bit) vs `1`-state `recordNoRefusal` | **`M₁` wire latch:** `2` states (`1` bit), `8` transitions latching stale $z$ | Relevant flip $R(x, z) = (1 - x, z)$: `M₁` scores `0/4` $R$-flips and flips on $N$. |
| **2. Responsiveness** | `4` $R$-responsive policies on $P_4 = \{0, 1\}^2$ | **`M₂` XOR toggle:** `1` state (`0` bits), `4` entries $(x, z) \mapsto x \oplus z$ | Irrelevant flip $N(x, z) = (x, 1 - z)$ rejects `M₂` (`0/4`); anchor $f(0,0)=0$ rejects $1-x$. |
| **3. Witness-Sensitive Revision** | Unique policy $f(x, z) = x$ (`16 → 4 → 2 → 1`) | **`M₃` static lookup:** `1` state (`0` bits), `4` hardwired entries (`12` transitions on $\Sigma_6$) | Unseparable on single-step $P_4$; fails (`0/4`) after occluded `WARRANT(v_1=0, auth=1)` or `p:=0` reset. |
| **4. Retention Across Dependency** | `L7` encoders (`2, 4, 8` states / `1, 2, 3` bits) | **`M₄` last-answer repeater:** **`2` states (`1` bit)** storing last authenticated $v_{\mathrm{cal}}$ (`1`-state max `1/2` in-sample; `3`-state pre-cal-`id` variant scores `1/2` held-out; `AB-PHEN-11`) | Scores `4/4 = 1` in-sample ($x_q = x_{\mathrm{cal}}$) and ignores `auth=0` noise, yet scores **`0/4 = 0`** on held-out $1 - x_{\mathrm{cal}}$ (`rung4_two_state_last_answer_mimic_minimal`). |
| **5. Learning Transfer** | `2`-state (`1`-bit) polarity updater on $\{id, not\}$ (`1/2` across unconstrained $4$-rule class) | **`M₅` shallow parallel tagger:** `6` states (`3` bits, `72` transitions) + **`M₅b` cosmetic copier** (`2` states, `1` bit) | Counterfactual `PERTURB(target_ρ)` + `SELF_AUDIT`: `M₅b` fails action (`0/4`); `M₅` scores **`0/4`** on rule-changing perturbations (`1/3` overall). |
| **6. Reflective Self-Identification** | **`M_refl`:** **`9` Myhill-Nerode-minimal states** `(ρ, τ) ∈ {0,1,2}²` (`4` bits, `108` transitions on $12$-symbol $\Sigma_6$; `3` synchronized post-audit states) | **`M₆a` command-ID copier** (`9` states, matches **all `108`** named-`PERTURB` transitions without gate inspection) + **`M_refl_dark` (`Prop. 2` twin on $S_{\mathrm{refl}} \times \{0\}$)** | Holding `announced_cmd = DIRECT` fixed under **secret gate faults** (`INVERTED`, `FAULT_Z`) separates `2`-query internal gate probing (`3/3 = 1`) from `M₆a` (`1/3`, `0/2` on faults; `AB-PHEN-10`), while `M_refl` and `M_refl_dark` remain identical on all public traces (`OPEN_BRIDGE`). |

   *Externally supplied terms:* warrant channel separation ($x$ vs $z$), authentication bit `auth`, rule-family structure $\{id, not\}$, and modular `(Controller, GateHardware)` internal `SELF_AUDIT` probe access evaluating active gate $f_\rho$ on `(1,0), (1,1)` (`command_id_copier_matches_all_108_named_perturb_transitions`, `secret_gate_fault_separates_internal_probe_from_command_copier`).
4. **Pillar IV — Qualia (Appearing and Enacting):** Pointwise pullback $U \times_X V$ (`Prop. 1`), lexical revision `"glowed"` $\mapsto$ `"haloed"`, `SM` (`4/64` non-$\bot$) vs `WM` (`20/64` with $\bot$), `GR-BIND` tuple incidence, active colour-pad crossover $C_D$ (`47/50 → 0` under single-role removals), and `DER-16571` sealed testimony. *Externally supplied terms / open bridge (`UM-07`):* first-person acquaintance or a constitutive psychophysical law constraining $U \times_X V$ across metaphysically possible worlds.

### 6.2 Mandatory `N2` (`FiniteCorrespondenceGate` / `DER-15009`) Non-Collapse Audit

Noticing local-to-global obstructions in all four pillars never licenses declaring Quantum Mechanics, General Relativity, Reflective Agency, and Qualia operationally isomorphic (`AB-PHEN-05`, `UM-05`). In [`FiniteCorrespondenceGate.lean`](../../lean4/WitnessedDifference/FiniteCorrespondenceGate.lean) (`DER-15009`, `GR-N2-GATE0`) and Section 5 of [`code/python/self_awareness_revision_audit.py`](code/python/self_awareness_revision_audit.py), `shared_schema_positive_and_boundary` establishes coarse `SystemTranslation` across obstructed reasoning, Mermin-Peres contextuality, and square gauge holonomy while establishing three sharp non-collapse obstructions:

1. **Domain-tag collision and the $8$-state classical baseline countermodel (`binary_status_translation_collides_on_domain_tag`, `AB-MINED-03`):** Quotienting systems by `obstructed ∈ {true, false}` collides reasoning and Mermin-Peres tags (`¬ FactorsThrough`). Moreover, the host-checked $8$-state classical automaton on $H = \{0, 1\}^2 \times \{0, 1\}$ with swap $T(a, b, e) = (b, a, e)$ and projections $q_1 = (a, a), q_2 = (b, b), q_3 = (a \oplus b, 1 \oplus a \oplus b)$ already exhibits report-fiber collision, projected non-semigroup composition $R_1 \circ R_1 \ne R_2$, and $3$-patch $\mathbb{Z}_2$ parity holonomy—with zero quantum amplitudes, zero spacetime curvature, zero warrant revision, and invariance under flipping $e \in \{0, 1\}$ (*task:* simultaneous descent collision, projected non-semigroup step, and $3$-patch parity holonomy; *class:* deterministic finite overlap systems; *cost:* $8$ history states, $4$ public classes).
2. **Nonabelian frame curvature vs. abelian shadows (`no_systemTranslation_nonabelian_to_abelian_shadow`):** On `Fin 5` (`swap01Bij` commutator moving `0 ↦ 1` vs flat `0 ↦ 0`), $4\mathrm{D}$ box frames `V4`, and the two-generator bouquet, every abelian `(Int, Z/2, H^1)` shadow maps commutator loops $K L K^{-1} L^{-1}$ to zero, colliding curved frame holonomy with flat identity frames.
3. **Simplicial Heron Regge geometry vs. combinatorial graph cuts (`no_uniform_hinge_to_bond_unit_dictionary`, `no_fixed_background_regge_function_matches_all_subregion_cuts`):** On the identical $5$-vertex complete graph $K_5$, orthogonal and regular $4\mathrm{D}$ pentatopes have distinct Heron hinge squared areas (`1/4, 3/4` totaling `9/2` versus `15/8`) that collide under combinatorial cut translations, admit no single rational hinge-to-bond dictionary (`4 * 1/4 = 1` vs `4 * 3/4 = 3 != 1`), and fail across $380$ HaPPY boundary mincuts.

When the pink lamp flashes or the pink square's rim prompts me to replace `"glowed"` with `"haloed"`, the projection-obstruction calculus specifies with exactness which histories a coarse record conflates, which physical interventions separate stabilizer or Rindler mimics, and which finite self-taggers fail counterfactual rule perturbations. On one main `M-ORB-PAD` trial, that answer separates into three concrete operational facts and one sealed record: what one person could predict by acting (`1` combining movement with frames vs `1/2` from either alone), what the pair actually decided on the raw ballot ($P(D = \mathrm{SAME} \mid x, y, \delta) = 51/100$ at every gravitational phase $\delta$, because the independent polarity switches conceal the orbital correlation), and what the experimenter could recover only after opening the ledger to join that ballot to $(\ell_A, \ell_B)$ ($C_D(\eta_A, \eta_B) = \eta_A \eta_B \cdot 2\sqrt{2}\,W V \cos(\delta - \delta_*)$), while the participant's pre-review sealed account (`DER-16571`) records what acting felt like—keeping honest the open question of what excludes the $0$-labelled copy in Proposition 2.

### 6.3 From Projection Diagnostics to Sustained Enacted Difference: Six Program Advances

Building on the consolidated projection obstructions (`PI-01`..`PI-06`) and promoted mainline Spine (`REUSED`), [`docs/sustained_witnessed_difference_program.md`](docs/sustained_witnessed_difference_program.md) organizes an **Intermediate Affirmative** research program (`SD-01`..`SD-08`) formalized across `43` standalone theorems in [`lean4/EnactedProcessCalculus.lean`](lean4/EnactedProcessCalculus.lean) and exact algebraic verifiers with explicit semantic-mutant rejection in [`code/python/sustained_difference_calculus.py`](code/python/sustained_difference_calculus.py):

1. **Advance 1 (`SD-01`) — Endpoint Channel Collision vs. Enacted Intermediate Incidence:** `CNOT^2 = I_4` on all `16` two-qubit Paulis and every $4\times 4$ `GaussInt` density matrix (`cnot_echo_endpoint_identity_and_intermediate_collision`), while intermediate $\langle Z_Q Z_W \rangle_{t=1}$ separates `0` (`h_idle`) from `+1` (`h_echo`); disjoint causal swaps commute across all `6` linearizations while preserving site incidence (`disjoint_swap_preserves_incidence_and_channel`), kept separate from formal Walsh path-sum cancellation (`walsh_summand_cancellation_not_enacted_occurrence`).
2. **Advance 2 (`SD-02A/B`) — Unified `(Q, W, F)` Carrier & Calculated Static-Hold Clock Collision:** Phase echo gives $\langle Y_Q \rangle = +1$ actual vs `0` projected-reconstructed vs `0` classical parity (`phase_echo_actual_vs_projected_gap`); a branch-independent occurrence flag `F: 0 -> 1` keeps `V^2 = 1` coherence while registering `Z_F = -1` vs `V^2 = 0` orthogonal `W` (`branch_flag_preserves_visibility_vs_which_way_erasure`); two-level clocks satisfy $V^2 = \cos^2(\omega\Delta\tau/2)$ across six exact angles $\{0, \pi/4, \pi/3, \pi/2, 2\pi/3, \pi\}$ (`clock_record_visibility_exact_angles`); and calculated flat Rindler ($\xi_1 = 1/2, \xi_2 = 3/4, a_2/a_1 = 2/3, K = 0$) collides with curved Schwarzschild ($r_1 = 4/3, r_2 = 16/7, r_s = 1, a_2/a_1 = 49/216, K_1 = 2187/1024$) at static-hold $\Delta\tau = 1/4, V^2 = 1/2$ (`rindler_vs_schwarzschild_static_hold_clock_collision`, noting travel/recombination leg phase-transport terms remain owed).
3. **Advance 3 + Targets A & B (`SD-03A/B`, `SD-04A/B`) — Permanent/Selective Backward Closure, Covariant Defect & Active Repair:** Inflationary monotone backward instrument closure stabilizes permanently and minimally in $r \le D - \dim W_0$ steps (`backward_closure_plateau_permanent_and_minimal`), preserving adaptive branch-path leaf probabilities (`adaptive_tree_leaf_prob_agrees_on_invariant_closure`); closing under selective Kraus maps `{H_Q, CNOT, P_0^Q, P_1^Q}` yields `[2,3,4,5,6]` (`80` apps / `20,480` mults), separating from the unitary-only `{H_Q, CNOT}` negative control `[2,3,4,5]` (`28` apps / `7,168` mults) broken by $\rho_\pm = I_4/4 \pm (I\otimes X)/8$ (`(3/8,1/8,1/8,3/8)` vs `(1/8,3/8,3/8,1/8)`, `two_qubit_selective_measurement_separates_unitary_only_blind_pair`), while full local Clifford + `CNOT` saturates `dim = 16` (`315` apps / `80,640` mults). Linear continuation defect $D = p_2 U_{21}(I - i_1 p_1) U_{10} i_0$ transforms as $H_2 D H_0^{-1}$ under local **invertible** gauge changes (preserving rank), shifts rank (`1` vs `0`) across alternative reconstruction sections $i_1$, separates from nonlinear $\Pi(\rho) = \rho_Q \otimes \rho_W$ verified on non-maximally-mixed states (`|00><00|` under `H_Q ⊗ I_W`, rejecting `badPiDephase`), and pairs with active 2-probe recalibration (`1` vs `1/2` passive under correlated drift, `1/2` under independent drift, `1 - 2p(1-p) = 41/50` at readout error `p = 1/10`).
4. **Advance 4 (`SD-05A/B`) — Unified 12-Dim `EnactedInterferometerProcess` over Genuine `S_3` & Calculated 5-Way Transport:** Genuine 6-element `S_3` with orthogonal $\mathcal{R}(g)$ and nontrivial `signS3` drives a typed 12-dimensional `(Q_path, Qutrit_S3, F)` interferometer verifying forward = backward $p_+$, causal-order swap invariance, reversible `S_3 × S_3` vertex regauging invariance (`36/36` pairs in Python), commutator vs abelian-shadow separation ($p_+^{\mathrm{actual}} = 1/2$ vs $p_+^{\mathrm{shadow}} = 1$, $\langle Z_F \rangle = -1$), and explicit broken-mutant rejection (`enacted_interferometer_full_compatibility_and_gauge_invariance`, `enacted_interferometer_commutator_vs_shadow_and_mutant_rejection`), paired with a unified calculated `5`-bit `diagnoseWitness` separating five explicit chosen transport witnesses (`five_way_transport_diagnostic_separation`).
5. **Advance 5 (`SD-06A/B`) — Coupled Variational Toy Stiffness vs. `OWE-10704/10705`:** On $S_{\mathrm{total}}(\kappa) = \frac{\alpha}{2}(\kappa - \kappa_0)^2 + g\,\kappa\,\tau + S_{\mathrm{matter}}$, $\alpha > 0$ enforces integer uniqueness while requiring divisibility for integer roots ($8k + 4 \ne 0$ for all $k \in \mathbb{Z}$), selects unique rational $\kappa^* = \kappa_0 - (g/\alpha)\tau$ with equal mass-normalized shifts `1/2` when $g_i/m_i$ matches (`1/2 != 1/200` when broken at $m_b = 600$), and contrasts with zero-stiffness $\alpha = 0$ box Regge (`coupled_stiffness_action_vs_zero_stiffness_degeneracy`) while leaving continuum 3+1D GR and bare scales open (`SD-08`).
6. **Advance 6 (`SD-07`) — Participant Continuity Algebra & Adverbial Mode Separation:** Vacuously transitive, asymmetric fission where every symmetric transitive extension forces $E(L, R)$ (`branching_fission_not_equivalence`), kernel-dependent merge origin recovery (`merge_origin_recovery_iff_retained`), locus-write fresh occurrence `(1, 2)` (`1` locus-ID bit + `1` writable bit per locus) vs token-only indistinguishability (`0/32` total 2-state / `0/16` fixed-$s_0$ machines, `report_copy_vs_fresh_use_occurrence`), freeze-thaw vs destructive transcript reload (`freeze_thaw_vs_transcript_reload_separation`), and pigeonhole collision across perceiving, recalling, and reading a static caption in binary scalar summaries (`scalar_summary_collides_adverbial_modes`).

---

<a id="source-and-verification-note"></a>

## 7. Data, Code, and Formal Verification Availability

All executable verifiers run offline using the Python 3.12 standard library and standalone Lean `4.33.0` (no network access and no `lake build` required for the package gate). From the repository root:

``​`powershell
py -3.12 experiments/chalmers/code/python/check_unified_package.py --verify-history
``​`

- **Master Offline Gate, Ledger (`55` atomic rows) & Change Log:** [`code/python/check_unified_package.py`](code/python/check_unified_package.py) · [`evidence/unified_package_receipt.json`](evidence/unified_package_receipt.json) · [`paper_claim_ledger.md`](paper_claim_ledger.md) · [`paper_change_log.md`](paper_change_log.md) · [`README.md`](README.md)
- **Unified Four-Stage Protocol & Exact Zero-Float Algebraic Probe:** [`docs/unified_experiment_protocol.md`](docs/unified_experiment_protocol.md) · [`code/python/unified_ghz_bell_probe.py`](code/python/unified_ghz_bell_probe.py) · [`evidence/unified_ghz_bell_probe_receipt.json`](evidence/unified_ghz_bell_probe_receipt.json)
- **Ultimate Mystery Four-Pillar Synthesis & Exact Transducer/Order Verifier:** [`docs/ultimate_mystery_synthesis.md`](docs/ultimate_mystery_synthesis.md) · [`code/python/self_awareness_revision_audit.py`](code/python/self_awareness_revision_audit.py) · [`evidence/self_awareness_revision_audit_receipt.json`](evidence/self_awareness_revision_audit_receipt.json)
- **Sustained Witnessed Difference & Presentation-Independent Action-Phase Program:** [`docs/sustained_witnessed_difference_program.md`](docs/sustained_witnessed_difference_program.md) · [`packets/enacted_process_presentation_audit.yaml`](packets/enacted_process_presentation_audit.yaml) · [`code/python/sustained_difference_calculus.py`](code/python/sustained_difference_calculus.py) · [`evidence/sustained_difference_calculus_receipt.json`](evidence/sustained_difference_calculus_receipt.json)
- **Standalone Lean `4.33.0` Formalizations (`136` theorems across `5` files, `0` `Classical.choice`, `0` `sorryAx`):** [`lean4/README.md`](lean4/README.md) · [`lean4/UnifiedPullbackObstruction.lean`](lean4/UnifiedPullbackObstruction.lean) (`19` theorems) · [`lean4/GhzBellSeparation.lean`](lean4/GhzBellSeparation.lean) (`39` theorems) · [`lean4/ReflectiveRevisionBoundary.lean`](lean4/ReflectiveRevisionBoundary.lean) (`29` theorems) · [`lean4/EnactedProcessCalculus.lean`](lean4/EnactedProcessCalculus.lean) (`43` theorems) · preserved [`sources/qm_path_integral_projection/lean4/FiniteProjection.lean`](sources/qm_path_integral_projection/lean4/FiniteProjection.lean) (`6` theorems, `import Std`) · [`evidence/unified_lean4_receipt.json`](evidence/unified_lean4_receipt.json)
- **Promoted Mainline Omega Codex Nodes Reused Here:** [`EncounterClocks.lean`](../../lean4/Reasoning/EncounterClocks.lean) (`DER-16570`) · [`EncounterTestimony.lean`](../../lean4/Reasoning/EncounterTestimony.lean) (`DER-16571`) · [`encounter_and_replay/README.md`](../../dag/derivations/integration/encounter_and_replay/README.md) · [`FiniteCorrespondenceGate.lean`](../../lean4/WitnessedDifference/FiniteCorrespondenceGate.lean) (`DER-15009`) · [`EngineObstructionGate.lean`](../../lean4/WitnessedDifference/EngineObstructionGate.lean) (`DER-15050`) · [`ResidueRefinement.lean`](../../lean4/WitnessedDifference/ResidueRefinement.lean) (`DER-15020..15022`) · [`LocalGlobalObstructionSchema.lean`](../../lean4/WitnessedDifference/LocalGlobalObstructionSchema.lean) (`DER-14502`) · [`ChshRepairFloor.lean`](../../lean4/WitnessedDifference/ChshRepairFloor.lean) (`DER-200`) · [`BornNormalizationLaws.lean`](../../lean4/WitnessedDifference/BornNormalizationLaws.lean) (`QM-020`) · [`UnnamedStructure.lean`](../../lean4/research/unnamed_structure/C2/UnnamedStructure.lean) (`DER-800`) · [`WCodeSuccession.lean`](../../lean4/WitnessedDifference/WCodeSuccession.lean) (`DER-14201`) · [`SideRecordMinimum.lean`](../../lean4/SideRecordMinimum.lean) (`DER-209`)
- **Preserved Verifiers, Rust Controls, Reviews & Source Archives:** [`code/python/verify_paper.py`](code/python/verify_paper.py) · [`code/python/correction_carriers.py`](code/python/correction_carriers.py) · [`code/python/classical_control.py`](code/python/classical_control.py) · [`docs/correction_carriers.md`](docs/correction_carriers.md) · [`docs/Chalmers_condensed.md`](docs/Chalmers_condensed.md) · [`code/rust/README.md`](code/rust/README.md) · [`reviews/README.md`](reviews/README.md) · [`docs/antibody_catalog.md`](docs/antibody_catalog.md) · [`sources/chalmers_v1/paper_v1.md`](sources/chalmers_v1/paper_v1.md) · [`sources/gerunds_reunion_astra/paper.md`](sources/gerunds_reunion_astra/paper.md) · [`sources/gerunds_reunion_astra/paper_claim_ledger.md`](sources/gerunds_reunion_astra/paper_claim_ledger.md) · [`sources/qm_path_integral_projection/paper.md`](sources/qm_path_integral_projection/paper.md) · [`sources/qm_path_integral_projection/paper_claim_ledger.md`](sources/qm_path_integral_projection/paper_claim_ledger.md) · [`sources/qualia_qm_gr_probe/task2_answer.md`](sources/qualia_qm_gr_probe/task2_answer.md) · [`sources/qualia_qm_gr_probe/thought_experience_research_dossier_v2.md`](sources/qualia_qm_gr_probe/thought_experience_research_dossier_v2.md)

### Four-Point Claim Hygiene Summary

1. **What this manuscript supports:** On declared terms, checked in exact zero-floating-point Python arithmetic over $\mathbb{Q}$ and $\mathbb{Q}(\sqrt{2}, i)$ and in `136` standalone Lean `4.33.0` theorems (`130` in `{propext, Quot.sound}` via `import Init` plus `6` preserved in `FiniteProjection.lean`), the main end-to-end orbital-pair-to-active-pad protocol (`M-ORB-PAD`, featuring four-case matched-movie pre-push change prediction `1` joint vs `1/2` movement-only and `1/2` frames-only across both resting tints, phase-invariant raw pair ballot $P(D = \mathrm{SAME} \mid x, y, \delta) = 51/100$ concealed by independent switches vs ledger-joined $C_D(\eta_A, \eta_B) = \eta_A \eta_B \cdot 2\sqrt{2}\,W V \cos(\delta - \delta_*)$ under outcome-independent detector losses and independent local fair missed-click fallback vs $2|W| = 1.696512$ general Bell-local ceiling, and `DER-16571` sealed first-person testimony), separated companion arms (`C-CHAIN-GHZ`, `C-CHAIN-CUT`, `C-LOOP-RING`, `C-REUNION`, `C-RIM-FRESH`), and the six-advance Sustained Witnessed Difference calculus (`SD-01`..`SD-07` alongside reconciled `PI-01`..`PI-06`) connect Schwarzschild clock comparisons, hidden-cut Breidbart decoding, GHZ diagonal parity separation (ideal benchmark $P_Q(\eta = 1) = (5 + \sqrt{2})/8 > 3/4 = P_L$ vs $0.739780 < 3/4$ at $\eta = 9/10$ and $> 3/4$ above $\eta_* \approx 91.82\%$ under bit-`0` fallback, contrasted with fixed/source-stamped $P_{\mathrm{seq}} = 1$ and $s$-blind sequential `3/4`), $C_5$ Bell-local separation ($B_Q = 6 > 4$, $v > 2/3$), two-copy clock-triangle discrimination ($(9 + 3\sqrt{2})/16$), `CNOT`-echo and unified `(Q, W, F)` flag-visibility separation plus calculated Rindler/Schwarzschild static-hold `V^2 = 1/2` collision, permanent/selective backward instrument closure (`<= D - dim W_0`, `[2,3,4,5,6]` vs unitary-only negative control `[2,3,4,5]`), covariant continuation defect $D' = H_2 D H_0^{-1}$ vs section rank shifts (`1` vs `0`) and non-maximally-mixed nonlinear $\Pi$, genuine 6-element `S_3` driving the typed 12-dim `(Q_path, Qutrit_S3, F)` interferometer (`p_+ = 1/2` actual vs `1` shadow across `36/36` regaugings), coupled toy action stiffness ($\alpha > 0$ vs $\alpha = 0$ over $\mathbb{Z}$ and $\mathbb{Q}$), occurrence-freshness vs rereading separation on `[a, a]`, `2`-state minimal Rung-4 latches and secret gate-fault separation of `2`-query internal gate probing from a `108`-transition command-ID copier, the six-rung self-awareness transducer ladder up to $9$-state `M_refl`, participant continuity and adverbial mode separation, pointwise pullback exclusion (`Prop. 1`), Strict Mirroring vs Weak Monotonicity, `Prop. 2` dark-copy invariance, `NT` bijection invariance, and the `N2` non-collapse boundary.
2. **What this manuscript does not support:** It reports no performed human-subject or spaceflight trials, does not derive quantum Hilbert phases, Lorentzian spacetime metrics, bare physical unit constants (`OWE-10704`), continuum 3+1D GR/QFT (`OWE-10706`), or lived phenomenal acquaintance from bare discrete relations without supplied domain terms, does not collapse QM, GR, self-revision, and qualia into an operational isomorphism (`DER-15009` refutes collapse), and does not refute Chalmers's modal zombie hypothesis from public behavioral or physical statistics alone without an independent constitutive or psychophysical law on $U \times_X V$.
3. **The narrowest defensible claim:** Whenever a subsystem, observer, or verbal record retains a coarse projection $q$ on agreed terms, exact fiber collisions, backward operator spans ($W_\infty$), and covariant continuation defects ($D$) identify which next comparisons $q$ loses, what minimal state, active probing, or channel supplement restores recovery under a declared task, comparison class, and cost measure (including closing the $3{,}584$-case stabilizer equivalence at $\tau = 4$ via $D = (Z - X)/\sqrt{2}$ under spacelike local readouts, separating `9`-state closed-loop self-probing from `1`/`2`/`6`-state mimics, and reconciling $+1$/$-1$ $C_5$ conventions), and which domain-specific or experiential bridges remain externally supplied.
4. **The next test needed:** Run a preregistered tabletop pilot pairing Stage II's zero-postselection spacelike three-qubit GHZ diagonal readout with Stage III/IV's two-booth active push-pull colour pad, randomized rim re-probing (`"glowed"` versus `"haloed"` under live versus occluded access), Part IV's secret coupling-shift active-maintenance control, and `DER-16571` pre-review sealed testimony.

---

## References

1. David J. Chalmers. *The Two-Dimensional Argument Against Materialism*. [Author archive](https://consc.net/papers/2dargument.html)
2. David J. Chalmers. *Absent Qualia, Fading Qualia, Dancing Qualia*. [Author archive](https://consc.net/papers/qualia.html)
3. Alex D'Ambrosio (2019). "A New Perceptual Adverbialism." *The Journal of Philosophy* 116(8), 413–446. [DOI](https://doi.org/10.5840/jphil2019116826)
4. J. Kevin O'Regan and Alva Noë (2001). "A Sensorimotor Account of Vision and Visual Consciousness." *Behavioral and Brain Sciences* 24(5), 939–973. [DOI](https://doi.org/10.1017/S0140525X01000115)
5. Carl W. Helstrom (1967). "Detection Theory and Quantum Mechanics." *Information and Control* 10(3), 254–291. [Publisher](https://www.sciencedirect.com/science/article/pii/S0019995867903026)
6. M. Hein, J. Eisert, and H. J. Briegel (2004). "Multiparty Entanglement in Graph States." *Physical Review A* 69, 062311. [arXiv:quant-ph/0307130](https://arxiv.org/abs/quant-ph/0307130)
7. Sougato Bose et al. (2017). "Spin Entanglement Witness for Quantum Gravity." *Physical Review Letters* 119, 240401. [arXiv:1707.06050](https://arxiv.org/abs/1707.06050)
8. Sean M. Carroll (1997). *Lecture Notes on General Relativity*. [arXiv:gr-qc/9712019](https://arxiv.org/abs/gr-qc/9712019)
9. David Tong. *General Relativity*, §6.1, "The Schwarzschild Solution." [Lecture notes](https://www.damtp.cam.ac.uk/user/tong/gr/grhtml/S6.html)
10. Matteo Sorci et al. *Quantum Signatures of Proper Time in Optical Ion Clocks*. [NIST publication](https://www.nist.gov/publications/quantum-signatures-proper-time-optical-ion-clocks)
11. B. C. Nichol et al. (2022). "An Elementary Quantum Network of Entangled Optical Atomic Clocks." *Nature* 609, 689–694. [DOI](https://doi.org/10.1038/s41586-022-05088-z)
12. John F. Clauser, Michael A. Horne, Abner Shimony, and Richard A. Holt (1969). "Proposed Experiment to Test Local Hidden-Variable Theories." *Physical Review Letters* 23, 880. [DOI](https://journals.aps.org/prl/abstract/10.1103/PhysRevLett.23.880)
13. Richard Cleve, Peter Høyer, Ben Toner, and John Watrous (2004). "Consequences and Limits of Nonlocal Strategies." [arXiv:quant-ph/0404076](https://arxiv.org/abs/quant-ph/0404076)
14. Don N. Page and William K. Wootters (1983). "Evolution Without Evolution: Dynamics Described by Stationary Observables." *Physical Review D* 27, 2885. [DOI](https://doi.org/10.1103/PhysRevD.27.2885)
15. Charles G. Torre (1993). "Gravitational Observables and Local Symmetries." *Physical Review D* 48, R2373. [arXiv:gr-qc/9306030](https://arxiv.org/abs/gr-qc/9306030)

```

## `experiments/chalmers_gr_sr_qm_qualia_review/Chalmers_Review_Receipts/Chalmers_Review_Receipts/sources/paper_change_log(1).md`

- original: `experiments/chalmers_gr_sr_qm_qualia_review/Chalmers_Review_Receipts/Chalmers_Review_Receipts/sources/paper_change_log(1).md`
- sha256: `4f0e4ab455882583c738938351b51747b7260b75adc22074bfa1a810ca1e1a4a`
- words: 6147

```markdown
# Change Log — Unified Chalmers Consolidation

**AuthorityEffect:** None.

## 2026-11-24 (Wave-2 Slice `M4`) — Qualia Three-Way Verdict, Conditional Independence & `UM-06` 4th-Pillar Closure (`CH-12`, `UM-09`, `UM-06: CANDIDATE -> LEAN4_CHECKED`)

Completed Wave-2 Slice **`M4`** (`feat/chalmers-m4-qualia-verdict`) directly over shared `Chalmers.Core` M4 types while keeping [`CH-11`](paper_claim_ledger.md#ch-11), [`UM-07`](paper_claim_ledger.md#um-07), [`SD-08A`](paper_claim_ledger.md#sd-08a), [`SD-08C`](paper_claim_ledger.md#sd-08c), and [`SD-08D`](paper_claim_ledger.md#sd-08d) strictly `OPEN_BRIDGE` (and keeping `CH-01`, `QP-03`, `SD-04B`, `GR-08` strictly `EMPIRICAL_HYPOTHESIS`):

1. **Shared `ChalmersCore.lean` M4 Extension & Standalone Lean `4.33.0` Verdict (`2` Core + `26` Verdict Theorems; [`lean4/ChalmersCore.lean`](lean4/ChalmersCore.lean), [`lean4/QualiaThreeWayVerdict.lean`](lean4/QualiaThreeWayVerdict.lean), [`lean4/README.md`](lean4/README.md)):** Appended shared M4 types to `Chalmers.Core` (`PublicOperationalTracePi`, `IsBijection`, `ConstitutiveBridgeCandidate` + four gate predicates `PubliclyGrounded`/`NonCircularTerms`/`ExcludesTwoStateComparator`/`SurvivesNTBijection`/`AllNullQuantified`, `IntrinsicBundleLift`, `isEnactedReflectivePi`, `FirstPersonEncounterTerms`, `QualiaShadowView`, `piPublicTraceObstruction`, `piEncounterTermsObstruction`, `core_publicly_grounded_bridge_preserves_null_lifts`, and `core_qualia_stalk_schema_and_encounter_terms`, keeping Wave 2C–10 parity unchanged; `5` core theorems total: `2 []`, `3 [propext]`) and formalized `Chalmers.QualiaThreeWayVerdict` (`import Init`, `import ChalmersCore`, `26` theorems: `10 []`, `15 [propext]`, `1 [propext, Quot.sound]`, `0 Classical.choice`, `0 sorryAx`; expanding standalone totals to `292` public theorems across `13` modules): Fork A public-grounding separation, `N >= 1` gradual-replacement noticing bridge (`no_zero_step_replacement_chain`, `noticing_sync_iff_cross_fiber_term`, `gradual_replacement_fading_qualia_requires_noticing_bridge_term`), simultaneous four-gate characterization (`fork_a_four_gate_characterization`), and tightened non-self-referential `HasForkAOnPi` regression (`fork_a_lit_extension_and_regressions`); Fork B forward non-projectability vs wrong supplied `stepU` (`wrong_supplied_stepU_breaks_stepProjectable_without_nondeterminism`), twisted non-product deck inversion (`twisted_non_product_bundle_admits_deck_inversion`), `StrongBlock <-> TrivialVertical /\ QuiddityCoupled` (`russellian_intrinsic_monism_blocks_product_typing_iff_quiddity_coupled`), comparator lift separation, carrier-bound `HasForkBOnPi` positive/negative witnesses (`fork_b_quiddity_witness_and_constant_carrier_rejection`), independent `¬ ReflectiveBivalence E` separator (`rigid_reset_bundle_satisfies_strong_block_with_product_section`), closed invariant section restriction `Iso (sectionSubtype sec) U` vs off-section transient stalks `2, 3 -> 0, 1` (`rigid_deterministic_lift_isomorphic_to_quotient_or_has_dead_states`), and exact per-fiber `FiniteFiberBivalence` refutation (`flat_true_tidal_false_not_fiber_bivalent`); adversarial `AB-PHEN-08` equivalence between relabel-invariant separating predicates in `U x Bool` and external `FirstPersonEncounterTerms` (`disguised_acquaintance_index_is_equivalent_to_external_terms_row`); and Fork C independence (`phenomenal_presence_independent_of_public_operational_theory`), unique `closedEncounterTerms` stalk closure (`first_person_encounter_terms_uniquely_close_stalk`), pairwise mutual exclusivity (`qualia_three_way_pairwise_exclusive`), strengthened three-way exhaustion (`qualia_three_way_exhaustion_and_conditional_independence_on_pi`, `arbitrary_extension_bivalence_fails`), and `UM-06` 4th-pillar closure (`um06_four_pillar_qualia_stalk_and_local_global_obstruction`).
2. **Off-Context Multi-Model Swarm & Retrievable M4 Bundle Custody (`5/5` Packets `VERIFIED`; [`manifests/m4_dark_copy_fork_manifest.json`](manifests/m4_dark_copy_fork_manifest.json), [`evidence/m4_dark_copy_fork_swarm_receipt.json`](evidence/m4_dark_copy_fork_swarm_receipt.json), [`evidence/m4_swarm_runs_bundle.tar.gz`](evidence/m4_swarm_runs_bundle.tar.gz), [`code/python/run_chalmers_derivation_swarm.py`](code/python/run_chalmers_derivation_swarm.py)):** Hardened the M4 manifest (`Init` + `ChalmersCore` on Packets `01`–`04`, `high` reasoning effort on `01` & `03`, `gpt-5.4-mini` `low` on `05`, Claim Hygiene/`Terms` rewrites, `--mode dry-run` added), executed all `5` packets (`fugu:fugu-ultra` `high`, `openai:gpt-6.2-astra` `xhigh`, `fugu:fugu-max` `high`, `openai:gpt-6.2-sol` `high`, `openai:gpt-5.4-mini` `low`) to `overall_status: "COMPLETED"` (`5/5` `VERIFIED`), eliminated packet scratch `True`-shadow / ungrounded gaps in [`lean4/QualiaThreeWayVerdict.lean`](lean4/QualiaThreeWayVerdict.lean), and packaged all `21` LF-normalized artifacts (`mtime=0`, `uid/gid=0`, sorted POSIX paths, `0` secrets) into [`evidence/m4_swarm_runs_bundle.tar.gz`](evidence/m4_swarm_runs_bundle.tar.gz) verified offline across `5/5` campaign receipts with `runs/` absent.
3. **Zero-Float Verifier, `+6` Antibodies (`54 -> 60`), `62`-Row Ledger & PR #541/#547 Standards Fixes ([`code/python/qualia_three_way_verdict_audit.py`](code/python/qualia_three_way_verdict_audit.py), [`evidence/qualia_three_way_verdict_receipt.json`](evidence/qualia_three_way_verdict_receipt.json), [`docs/qualia_three_way_verdict.md`](docs/qualia_three_way_verdict.md), [`docs/antibody_catalog.md`](docs/antibody_catalog.md), [`paper_claim_ledger.md`](paper_claim_ledger.md), [`code/python/check_unified_package.py`](code/python/check_unified_package.py), [`code/python/test_review_524_preflight.py`](code/python/test_review_524_preflight.py)):** Verified exhaustive `N = 4` (`256`-trajectory) Fork A checks, `14` `Fin 4 -> Fin 2` surjections and `1,280` projectable deterministic transitions (`864` rigid / `384` with closed section / `0` rigid with zero transient stalks), `84` `AB-PHEN-08` finite predicates (`3` positives), `1,554` exact `Fin n -> FiniteCarrierBase x Bool` models (`0` `FiniteFiberBivalence` at `n <= 3`, `24` at `n = 4`, `880` coarse false-positives, `116` Fork A, `906` Fork B candidates, `508` other, `0` overlaps), `5/5` M4 swarm custody, `5` PR `#547` review regressions (including `24`-permutation `Bool x Bool` rigid-reset enumeration), and `5` hostile semantic mutants (`7` generation / `9` full-replay tests); appended `AB-PHEN-13`..`AB-PHEN-18` (`60` catalog antibodies) and aligned `AB-GOV-04` and `check_standalone_lean_modules()` to record `LEAN_PATH=<ephemeral_chalmers_core_dir> lean <rel>` and `"build_mode": "standalone_direct_lean_with_ephemeral_chalmers_core_olean"` alongside read-only checks; added [`CH-12`](paper_claim_ledger.md#ch-12) and [`UM-09`](paper_claim_ledger.md#um-09) (`LEAN4_CHECKED`) and upgraded [`UM-06`](paper_claim_ledger.md#um-06) (`CANDIDATE -> LEAN4_CHECKED` on declared external 4-pillar `Terms`, leaving `62` rows and `0 CANDIDATE`); added `test_05_m4_manifest_bundle_and_open_bridge_guards`; and sealed [`evidence/unified_lean4_receipt.json`](evidence/unified_lean4_receipt.json) and [`evidence/unified_package_receipt.json`](evidence/unified_package_receipt.json) (`92` tracked files, `19` Python suites, `12` zero-float AST verifiers, `13` Lean modules / `292` public theorems).

---

## 2026-11-23 (Wave-2 Slice `M3`) — "Many Shadows, One Primitive Model" Unified Carrier `Π` (`UM-06A: CANDIDATE -> LEAN4_CHECKED`, PR #517 Gap 3 Weighted Kernels & Retrievable `M3` Bundle)

The review bound the five swarm receipt rows to the manifest and their final verified attempts. The SR collision uses an unchecked hold-leg duration, and the combined views retain that duration through the GR projection. The adaptive theorem operates on ordered lists of weighted transitions.

Completed Wave-2 Slice **`M3`** (`feat/chalmers-m3-unified-carrier-pi`) directly over `Chalmers.Core.EnactedCarrierPi` and `Chalmers.Core.PiShadowTerms` while preserving [`UM-06`](paper_claim_ledger.md#um-06) (`CANDIDATE`, Qualia stalk/acquaintance clause reserved for `M4`) and all Wave-1 `Join1` open and empirical boundaries:

1. **Off-Context Multi-Model Swarm & Retrievable Bundle Custody (`5/5` Packets `VERIFIED`; [`manifests/m3_unified_carrier_pi_manifest.json`](manifests/m3_unified_carrier_pi_manifest.json), [`evidence/m3_unified_carrier_pi_swarm_receipt.json`](evidence/m3_unified_carrier_pi_swarm_receipt.json), [`evidence/m3_swarm_runs_bundle.tar.gz`](evidence/m3_swarm_runs_bundle.tar.gz), [`code/python/run_chalmers_derivation_swarm.py`](code/python/run_chalmers_derivation_swarm.py)):** Executed all `5` schema-constrained `M3` packets (`fugu:fugu-ultra` `high`, `openai:gpt-6.2-astra` `xhigh` `bg=True`, `fugu:fugu-max` `high`, `openai:gpt-6.2-sol` `high`, `openai:gpt-5.4-mini` `low`) to `overall_status: "COMPLETED"` (`5/5` `VERIFIED`), packaged all `21` LF-normalized run artifacts (`mtime=0`, `uid/gid=0`, sorted POSIX paths, `0` secrets) into [`evidence/m3_swarm_runs_bundle.tar.gz`](evidence/m3_swarm_runs_bundle.tar.gz), and extended `verify_swarm_receipt()` default bundle resolution so `--mode verify` exits `0` across all `4` swarm receipts (`M1b`, `M2`, `M5`, `M3`) with `runs/` absent.
2. **Standalone Lean `4.33.0` Unified Carrier Module (`16` New Theorems; [`lean4/ManyShadowsUnifiedCarrier.lean`](lean4/ManyShadowsUnifiedCarrier.lean), [`lean4/README.md`](lean4/README.md)):** Added `Chalmers.ManyShadowsUnifiedCarrier` (`import Init`, `import ChalmersCore`, `6 []`, `10 [propext]`, `0 Quot.sound`, `0 Classical.choice`, `0 sorryAx`; expanding standalone package totals to `264` public theorems across `12` modules) establishing concrete simultaneous 4-shadow inhabitation (`pi_concrete_inhabited_and_well_typed`) and shared `LocalGlobalObstructionSchema` instantiation (`four_shadows_share_local_global_obstruction`, `obstructions_use_stripped_local_projections`), cross-shadow non-interference (`mind_locus_write_preserves_qm_nosignaling`, `local_frame_regauging_preserves_qm_visibility_and_mind_trace`, `ghz_and_reflective_separation_coexist_on_pi`, `disjoint_causal_swap_commutes_across_all_shadows`), surgical `N2` `PiShadowTerms` erasure non-recovery (`drop_qm_phase_collapses_to_local_ceiling`, `drop_sr_causal_collapses_proper_time_asymmetry`, `erase_gr_connection_loses_holonomy_and_readout_recovery` keeping `SD-08D` open, `drop_mind_locus_write_collapses_freshness_retention`, `n2_no_terms_free_all_shadow_isomorphism`), and direct Lean closure of PR #517 Gap 3 on `EnactedCarrierPi × Bool` selective Kraus instruments (`pi_kraus_product_lift_preserves_all_branch_weights`, `pi_kraus_factors_iff_full_selective_trace_invariant`, `pi_kraus_event_factors_iff_event_invariant`, `pi_kraus_example_factors_and_leak_controls`).
3. **Zero-Float Python Verifier, Derivation Monograph & `60`-Row Ledger Update ([`code/python/many_shadows_unified_carrier.py`](code/python/many_shadows_unified_carrier.py), [`evidence/many_shadows_unified_carrier_receipt.json`](evidence/many_shadows_unified_carrier_receipt.json), [`docs/many_shadows_one_primitive_model.md`](docs/many_shadows_one_primitive_model.md), [`paper_claim_ledger.md`](paper_claim_ledger.md), [`code/python/test_review_524_preflight.py`](code/python/test_review_524_preflight.py), [`code/python/check_unified_package.py`](code/python/check_unified_package.py)):** Verified exact `int`/`Fraction`/`QSqrt2`/`QSqrt2I` four-shadow inhabitation, `4×4 -> 2×2` Bell partial-trace no-signaling across Mind locus-writes, exhaustive `1,296` `S_3^4` vertex regaugings, all `4` `N2` term-drop collisions, depth-`0..4` adaptive selective Kraus `EnactedCarrierPi × Bool` trace invariance plus locus-leak and weight-leak controls, `5` semantic-mutant rejections, and offline swarm bundle custody (`7` generation / `9` total tests); promoted [`UM-06A`](paper_claim_ledger.md#um-06a) (`CANDIDATE -> LEAN4_CHECKED`, keeping [`UM-06`](paper_claim_ledger.md#um-06) `CANDIDATE`) and noted PR #517 Gap 3 Lean closure on [`CH-10`](paper_claim_ledger.md#ch-10) and [`SD-08A`](paper_claim_ledger.md#sd-08a) while preserving `SD-08A/C/D`, `CH-11`, `UM-07`, `OWE-10704`, `OWE-51`, and `CH-01`/`QP-03`/`SD-04B`/`GR-08`; and re-sealed [`evidence/unified_lean4_receipt.json`](evidence/unified_lean4_receipt.json) and [`evidence/unified_package_receipt.json`](evidence/unified_package_receipt.json) (`86` tracked files, `18` Python suites, `11` zero-float AST verifiers, `12` Lean modules / `264` public theorems).

---

## 2026-11-23 (Wave 10 `Join1` + PR `#524` Pre-`M3` Readiness) — Wave-1 Integration, `ChalmersCore.lean`, Retrievable Swarm Bundle & `UM-06A` Split

Joined the latest Wave-1 slice branches onto `feat/chalmers-wave1-join1` (`origin/main` `04dd962fe2e1b9772f60f4526ba4059346f6fe87`, `M1b` PR `#523` @ `c61d82688c58d35d9101d06564a1d79e234d9b70`, `M2` PR `#522` @ `66b9e5a840c41ade7236b4c3cf7e10bbc3c893c6`, `M5-Harness` PR `#521` @ `1c14ff7b5a8c1051772296cef7db2ca44b49bd8e`), resolved all PR `#524` review items and pre-`M3` readiness checks with zero external API calls, fast-forwarded `feat/chalmers-m3-unified-carrier-pi`, and executed one unified receipt re-seal:

1. **Row-Bound Schedule Custody (`R6`–`R7`), Connection-Erasure Non-Recovery & Retrievable Swarm Bundle ([`lean4/PreregisteredTabletopSeal.lean`](lean4/PreregisteredTabletopSeal.lean), [`code/python/preregistered_tabletop_harness.py`](code/python/preregistered_tabletop_harness.py), [`lean4/ClosedInterferometerRegge.lean`](lean4/ClosedInterferometerRegge.lean), [`evidence/wave1_swarm_runs_bundle.tar.gz`](evidence/wave1_swarm_runs_bundle.tar.gz), [`code/python/run_chalmers_derivation_swarm.py`](code/python/run_chalmers_derivation_swarm.py)):** Integrated `M5`'s row-bound `compute_issued_schedule_digest` / `verify_issued_schedule` and row-derived arm conditions rejecting `8×` condition cloning (`R6`) and empty schedule rows across all 3 arms (`R7`; `37` Lean theorems, `21` Python tests); integrated `M2`'s `erased_connection_loses_holonomy_and_detector_readout_recovery` (`[propext]`, `16` Lean theorems); and packaged all `54` (`15` M1b + `21` M2 + `18` M5) Wave-1 swarm run artifacts into deterministic [`evidence/wave1_swarm_runs_bundle.tar.gz`](evidence/wave1_swarm_runs_bundle.tar.gz) with bundle-aware `verify_swarm_receipt()` so clean checkouts (`runs/` absent) verify every swarm receipt offline.
2. **Shared [`lean4/ChalmersCore.lean`](lean4/ChalmersCore.lean), Computation Second-End Erasure ([`lean4/WitnessedSecondEndErasure.lean`](lean4/WitnessedSecondEndErasure.lean), `CS-01`), `UM-06A` Ledger Split & `#524` Preflight Suite ([`manifests/m3_unified_carrier_pi_manifest.json`](manifests/m3_unified_carrier_pi_manifest.json), [`code/python/witnessed_second_end_audit.py`](code/python/witnessed_second_end_audit.py), [`docs/witnessed_second_end_computation_shadow.md`](docs/witnessed_second_end_computation_shadow.md), [`code/python/test_review_524_preflight.py`](code/python/test_review_524_preflight.py), [`paper_claim_ledger.md`](paper_claim_ledger.md), [`code/python/check_unified_package.py`](code/python/check_unified_package.py)):** Authored [`lean4/ChalmersCore.lean`](lean4/ChalmersCore.lean) (`3` theorems, exporting token-verified Wave 2C–9 kernel types plus shared `EnactedCarrierPi` & `PiShadowTerms`) with ephemeral `LEAN_PATH` precompilation in both `check_unified_package.py` (`--lean-module`, `check_core_definitional_parity()`) and `run_chalmers_derivation_swarm.py`; authored [`lean4/WitnessedSecondEndErasure.lean`](lean4/WitnessedSecondEndErasure.lean) (`import Init`, `import ChalmersCore` in `CORE_DEPENDENT_LEAN_MODULES`, `5` theorems: zero-axiom `[]` `p_equals_np_iff_second_end_erasure`, `[propext]` `fnModel_inP_and_inNP_iff_nonempty_decidablePred`, `[propext, Quot.sound]` `boundedQuery_outputLength_inNP_not_inP` separating program grammar from exact output-length run charge on `L_diag`, zero-axiom `[]` `shared_first_end_section_exists_no_swap_equivariant_section`, and zero-axiom `[]` `second_end_erasure_instantiates_core_obstruction_schema`), [`code/python/witnessed_second_end_audit.py`](code/python/witnessed_second_end_audit.py) (`8` exact zero-float tests + [`evidence/witnessed_second_end_audit_receipt.json`](evidence/witnessed_second_end_audit_receipt.json)), [`docs/witnessed_second_end_computation_shadow.md`](docs/witnessed_second_end_computation_shadow.md), and row [`CS-01`](paper_claim_ledger.md#cs-01) (`LEAN4_CHECKED`, keeping mainline `OWE-51` `OPEN`); added operational row [`UM-06A`](paper_claim_ledger.md#um-06a) (`CANDIDATE`, `60` rows total) while keeping [`UM-06`](paper_claim_ledger.md#um-06) (`CANDIDATE`, Qualia stalk/acquaintance clause) for `M4`; updated [`manifests/m3_unified_carrier_pi_manifest.json`](manifests/m3_unified_carrier_pi_manifest.json) to compile Packets `01`–`04` against `Chalmers.Core.EnactedCarrierPi`, target `UM-06A`, and bind Packet `03` to `erase_gr_connection_loses_holonomy_and_readout_recovery`; and sealed [`evidence/unified_lean4_receipt.json`](evidence/unified_lean4_receipt.json) and [`evidence/unified_package_receipt.json`](evidence/unified_package_receipt.json) (`80` tracked files, `17` Python suites, `10` zero-float AST verifiers, `11` Lean modules / `248` public theorems).

---

## 2026-11-22 (Wave 10 M5-Harness) — Preregistered Tabletop Custody, `IssuedSchedule`-Bound `DER-16571` Seal & Statistical Gate Suite (`0` Live Trials)

Executed off-context multi-model swarm campaign `m5_tabletop_seal_harness` ([`manifests/m5_tabletop_harness_manifest.json`](manifests/m5_tabletop_harness_manifest.json), [`evidence/m5_tabletop_seal_harness_swarm_receipt.json`](evidence/m5_tabletop_seal_harness_swarm_receipt.json): `3/3` packets `VERIFIED` across `fugu:fugu-ultra` proposer, `openai:gpt-6.2-sol` red-team opponent, and `openai:gpt-5.4-mini` Claim Hygiene / `Terms` auditor) and consolidated the verified certificates plus Wave-1 PR `#521` & `#524` `P1` review remediations (`R1`–`R7`) into:

1. **Standalone Lean `4.33.0` Custody & Gate Module ([`lean4/PreregisteredTabletopSeal.lean`](lean4/PreregisteredTabletopSeal.lean)):** Added `37` public theorems (`24 []`, `12 [propext]`, `1 [Quot.sound]`, `0 Classical.choice`, `0 sorryAx`, `import Init` only; expanding standalone package totals to `203` public theorems across `7` modules) verifying row-bound `IssuedSchedule` digest recomputation (`computeIssuedScheduleDigest`, `verifyIssuedSchedule_rejects_digest_mismatch`), row-derived `M-ORB-PAD` `8`-case completeness rejecting condition cloning (`regression_r6_m_orb_pad_schedule_condition_cloning_rejected`, `R6`), non-empty schedule row enforcement across all three arms (`regression_r7_empty_schedule_rows_rejected_all_three_arms`, `R7`), `IssuedSchedule`-bound full-tuple commitment digest recomputation (`frameCommitmentTuple_injective_metadata`, `sealGateScheduled_rejects_anchor_metadata_or_late_commit`, `R2`), valid `cannotTell` denominator retention (`unsealScheduledResponse_admits_cannotTell_and_rejects_noticedLater`, `R3`), `DER-16571` `2/4` vs `4/4` refined-packet proxy disagreement (`der16571_proxy_disagrees_and_answer_recovery`), `AB-PHYS-09` scheduled-slot completeness (`postselectionFree_rejects_dropped_or_gap`), `AB-PHYS-13` `n >= 2` per-cell cleared-denominator zero-covariance (`zeroCovGate_iff_ge_two`, `pairedZeroCov_iff`, `regression_r4_singleton_residual_pair_rejected`, `R4`), `>= 2`-condition report-cell constant-rate checks (`regression_r5_single_condition_cell_universal_rejection`, `R5`), `TrialArmGate` wiring mandatory `SD-04B` replay traces (`regression_r1_sd04b_singleton_self_declared_no_replay_rejected`, `R1`) and `dryRunTrialArmGate_iff_and_live_block` (`liveTrialsClaimed = 0`), plus `17` `Opponent` adversarial counterexample rejections across `QP-03`, `CH-01`, and `SD-04B`.
2. **Exact Zero-Float Python Harness & Protocol Guide ([`code/python/preregistered_tabletop_harness.py`](code/python/preregistered_tabletop_harness.py), [`evidence/preregistered_tabletop_harness_receipt.json`](evidence/preregistered_tabletop_harness_receipt.json), [`docs/preregistered_tabletop_execution_guide.md`](docs/preregistered_tabletop_execution_guide.md)):** Added `issue_synthetic_schedule` (`IssuedSchedule`), canonical row-level `compute_issued_schedule_digest` and `verify_issued_schedule` deriving arm conditions directly from `schedule.rows` (`R6` condition-cloning and `R7` empty-schedule-rows rejected across `M-ORB-PAD`, `C-RIM-FRESH`, and `SD-04B`), RFC 4231 HMAC-SHA256 full-tuple pre-review commitment sealing, readback unsealing (`2,048`-record grid + `9` forgery vectors + `R2` metadata-mutation rejection + `R3` `cannotTell` denominator retention), `AB-PHYS-09` scheduled-slot detector, `AB-PHYS-13` `n >= 2` per-cell integer covariance (`R4`), `>= 2`-condition report-cell no-leakage check (`R5`), `C-RIM-FRESH` word-trace gate, `SD-04B` mandatory replay-trace and early-cue leakage gate (`R1`), and `test_semantic_mutants_rejected` (`19` generation tests + `2` replay-only receipt tests = `21` unit tests, `0` live human or hardware trials claimed); stated explicitly that `M5-Harness` certifies synthetic custody against a supplied `IssuedSchedule` while independently hardware/clock-anchored live schedule issuance and live trials remain open; kept [`CH-01`](paper_claim_ledger.md#ch-01), [`GR-08`](paper_claim_ledger.md#gr-08), [`QP-03`](paper_claim_ledger.md#qp-03), and [`SD-04B`](paper_claim_ledger.md#sd-04b) tagged `EMPIRICAL_HYPOTHESIS` in [`paper_claim_ledger.md`](paper_claim_ledger.md); and registered all `6` new files in [`code/python/check_unified_package.py`](code/python/check_unified_package.py) (`63` tracked files, `13` Python suites, `6` AST zero-float verifiers).

---

## 2026-11-22 (Wave 10 Slice M2) — Closed-Interferometer SR vs. GR Holonomy & Multi-Hinge Discrete Regge Calculus (`SD-06B`, `SD-08A/B/C/D`, `OWE-10704..10706`)

Completed Wave-1 Slice **M2** and Wave-1 review refinements across off-context multi-model `sakana`/`openai` derivation, standalone Lean `4.33.0`, exact zero-float Python, and the `58`-row atomic claim register:

1. **Off-Context Multi-Model Swarm (`5/5` Packets `VERIFIED`; [`manifests/m2_sr_gr_holonomy_manifest.json`](manifests/m2_sr_gr_holonomy_manifest.json), [`evidence/m2_sr_gr_holonomy_swarm_receipt.json`](evidence/m2_sr_gr_holonomy_swarm_receipt.json)):** Dispatched and locally verified `5` schema-constrained derivation/adversarial packets across `sakana:fugu-ultra` (`high`), `openai:gpt-6.2-astra` (`xhigh`, `background=True`), `sakana:fugu-max` (`high`), `openai:gpt-6.2-sol` (`high`), and `openai:gpt-5.4-mini` (`low`) with LF byte custody and 2-strike Lean `4.33.0` + zero-float AST verification.
2. **Standalone Lean `4.33.0` Module (`16` New Theorems; [`lean4/ClosedInterferometerRegge.lean`](lean4/ClosedInterferometerRegge.lean), [`lean4/README.md`](lean4/README.md)):** Added `Chalmers.ClosedInterferometerRegge` (`import Init` only, `1 []`, `12 [propext]`, `3 [propext, Quot.sound]`, `0` `Classical.choice`, `0` `sorryAx`; expanding standalone package totals to `182` public theorems across `7` modules) formalizing `ClosedInterferometerLoop` separation of static-hold `V^2 = 1/2`-colliding `srBoostDiamondLoop` (`K = e`, `4*p_+ = 4`) vs. `grTidalPlaquetteLoop` (`[s01, s12] = c021`, `4*p_+ = 2`) across all `6^4 = 1,296` four-vertex `S_3` regaugings **under an assigned discrete connection and calibrated recombination phase**, connection-swap and `i`-phase diagnostic controls (`interferometer_reads_assigned_connection_and_phase_controls`), connection-erasure non-recovery of both plaquette holonomy and detector readout `4*p_+` (`erased_connection_loses_holonomy_and_detector_readout_recovery`), the exact Carroll radial orthonormal-frame boost-connection rectangle benchmark (`0` on Rindler vs. `9/32 - 49/512 = 95/512` on Schwarzschild `r_1 = 4/3, r_2 = 16/7` in `carroll_radial_boost_rectangle_rindler_zero_vs_schwarzschild_95_512`), contractible `2×2` `GridBoard G` Thomas-Wigner coboundary factorization, `tagged_pi_alias_and_orientation_boundary`, 3-hinge `MultiHingeReggeComplex` discrete Bianchi cocycle identity and modulo-`im B^T` constrained equilibrium distinguishability (`(0,0,0)` vs. `(1,1,1)` collision witness in `bianchi_im_bt_kernel_witness_and_load_distinguishability`), nonzero-mass scalar `SD-06B` species-ratio criterion (`m_a, m_b ≠ 0`, `1/2 = 1/2` vs. `1/200`), `OWE-10704` bare-scale freedom, `OWE-10705` `α = 0` degeneracy, and `OWE-10706` 4-hinge sub-triangulation quadratic-energy divergence (`16 < 18` unless external UV regulator `Terms` are supplied).
3. **Zero-Float Python Audit, Derivation Note & `58`-Row Ledger Update ([`code/python/closed_interferometer_regge_audit.py`](code/python/closed_interferometer_regge_audit.py), [`evidence/closed_interferometer_regge_receipt.json`](evidence/closed_interferometer_regge_receipt.json), [`docs/closed_interferometer_and_multi_hinge_regge.md`](docs/closed_interferometer_and_multi_hinge_regge.md), [`paper_claim_ledger.md`](paper_claim_ledger.md), [`code/python/check_unified_package.py`](code/python/check_unified_package.py)):** Verified full `12×12` `QSqrt2I` 4-leg density-matrix evolution (including connection-swap and `i`-phase controls), exhaustive `1,296` 4-vertex `S_3` regauging, Carroll `95/512` vs. `0` radial boost-connection rectangle, rational `SO^+(1,2)` Thomas-Wigner `(40/41, -9/41)` rotation, `3`-hinge modulo-`im B^T` KKT solver (`(0,0,0)` vs. `(1,1,1)` collision witness) + `10`-hinge `4`-simplex `d^2 = 0`, nonzero-mass `SD-06B` species ratio (`CH-06` `1/24`, `GR-04` static-hover rational bracket, `OWE-10704..10706`), semantic-mutant rejection, and swarm-receipt custody (`5` generation / `7` total tests); scoped `SD-06B` (`LEAN4_CHECKED`) and partitioned `SD-08` into `SD-08A` (`OPEN_BRIDGE`), `SD-08B` (`LEAN4_CHECKED` on assigned connection + `95/512` benchmark), `SD-08C` (`OPEN_BRIDGE`), and `SD-08D` (`OPEN_BRIDGE` for two-arm geometry-to-transport & detector-phase calibration, `58` rows total); and re-sealed [`evidence/unified_lean4_receipt.json`](evidence/unified_lean4_receipt.json) and [`evidence/unified_package_receipt.json`](evidence/unified_package_receipt.json) (`62` tracked files, `13` Python suites, `6` AST zero-float verifiers).

---

## 2026-11-22 (Wave 10 M1b) — Continuing Correction, `4 -> 2` Equivariant Split, and Two-Look Rim Junction (`UM-02`, `SD-07`, `CH-01`)

Completed Wave-1 Slice **M1b** via off-context multi-model swarm execution (`fugu:fugu-ultra` `high`, `openai:gpt-6.2-sol` `high`, `openai:gpt-5.4-mini` `low`; `3/3` packets `VERIFIED` in [`evidence/m1b_twolook_junction_swarm_receipt.json`](evidence/m1b_twolook_junction_swarm_receipt.json) from [`manifests/m1b_swarm_manifest.json`](manifests/m1b_swarm_manifest.json)) followed by standalone Lean `4.33.0` and zero-float Python consolidation:

1. **Standalone Lean `4.33.0` Module ([`lean4/ContinuingCorrectionJunction.lean`](lean4/ContinuingCorrectionJunction.lean)):** Added `21` public theorems (`12 []`, `7 [propext]`, `2 [propext, Quot.sound]`, `0 Classical.choice`, `0 sorryAx`; expanding standalone package totals to `187` theorems across `7` modules) covering `EndExchangeEquivariant`, `fin3_no_fixed_point_free_involution` (`0/8` fixed-point-free and `0/27` total maps on `Fin 3`, plus `0/27` equivariant maps on `pathFill`), `bool_pair_split_report_minimal_four_to_two` (`abs(R) >= 4` disjoint equivariant split minimum and `ret : Bool`-indexed `4 -> 2` `splitWithReturn` swapped by Look-2 pole flip), `TwoLookRimJunction` and `look1_to_look2_junction_inherits_obstruction_on_fixed_verdict` (`1/2` uncarried vs `2/2 = 1` when `Prod.snd` reads a stipulated carried `Touch` bit on fixed `"glowed"` → `"haloed"` verdict, separated from motor recoil per `AB-PHEN-01`), `continuing_correction_gate_separates_from_static_homeostat` (`UM-02` `3/3` `2`-query `selfAudit` policy identification on `{direct, inverted, faultZ}` vs `<= 1/3` gate-blind homeostats/command-copiers and `DER-16412` absorbing `constHaltedSim` targets), Wave-1 review additions `self_audit_identifies_faultZ_without_repairing_active_policy` (showing `selfAudit` alone updates `selfTag` while continuing to run `rho = faultZ`) and `repair_from_audit_beats_always_direct_and_audit_blind_on_varied_warrant` (`24/24` for `selfAudit -> repairFromAudit` across a `24`-trial varying external warrant vs `12/24` always-`direct`, `12/24` un-repaired `selfAudit`, and `<= 16/24` across all `16` audit-blind relative repair policies), and `two_look_junction_dark_copy_product_invariant` (`U × Bool` trace parity vs bit-coupled readout).
2. **Zero-Float Exact Python Verifier, Derivation Doc & Ledger Sync ([`code/python/continuing_correction_audit.py`](code/python/continuing_correction_audit.py), [`evidence/continuing_correction_audit_receipt.json`](evidence/continuing_correction_audit_receipt.json), [`docs/continuing_correction_and_junction.md`](docs/continuing_correction_and_junction.md), [`paper_claim_ledger.md`](paper_claim_ledger.md)):** Verified exhaustive `27`/`256`/`16` split enumerations, `16`-cell `C-RIM-FRESH` factorial table, `UM-02` vs `DER-16412` policy identification plus `24`-trial varying-warrant `repairFromAudit` separation, `1,540` `U × Bool` trace schedules, `6` semantic-mutant rejections, and offline swarm receipt custody (`10/10` tests passing); narrowed `UM-02` (`CANDIDATE -> LEAN4_CHECKED` strictly on `2`-query identification of `{direct, inverted, faultZ}`, finite varying-warrant `repairFromAudit`, and `U × Bool` product-lift trace invariance while leaving open-ended correction and phenomenal acquaintance open), strengthened `SD-07` and `CH-01` (explicitly noting `Prod.snd` reads a stipulated carried `Touch` bit while independent cross-look `Touch` generation and `CH-01`'s human trial remain `EMPIRICAL_HYPOTHESIS`), registered all `5` new files in [`code/python/check_unified_package.py`](code/python/check_unified_package.py) (`62` tracked files, `13` Python suites, `6` zero-float AST verifiers), and re-sealed [`evidence/unified_lean4_receipt.json`](evidence/unified_lean4_receipt.json) and [`evidence/unified_package_receipt.json`](evidence/unified_package_receipt.json).

---

## 2026-11-22 (Wave 10 M0-Swarm) — Off-Context Multi-Model Swarm Orchestrator, Packet Promoter & `M1b`–`M4` Manifests

Added [`code/python/run_chalmers_derivation_swarm.py`](code/python/run_chalmers_derivation_swarm.py) (stdlib-only off-context `sakana`/`openai` `/v1/responses` & `/chat/completions` dispatcher with `.env` git-common-dir lookup, `SecretGuard` redaction, LF byte custody, zero-float Python AST check, and 2-strike Lean `4.33.0` + `#print axioms` verification loop), [`code/python/promote_verified_swarm_packets.py`](code/python/promote_verified_swarm_packets.py) (transactional promoter re-verifying Lean `4.33.0` modules and isolated `python -I` exact witnesses with automatic rollback), and the `18`-packet `M1b`–`M4` campaign manifests ([`manifests/m1b_swarm_manifest.json`](manifests/m1b_swarm_manifest.json), [`manifests/m2_sr_gr_holonomy_manifest.json`](manifests/m2_sr_gr_holonomy_manifest.json), [`manifests/m3_unified_carrier_pi_manifest.json`](manifests/m3_unified_carrier_pi_manifest.json), [`manifests/m4_dark_copy_fork_manifest.json`](manifests/m4_dark_copy_fork_manifest.json)); registered all `6` files in [`README.md`](README.md) and [`code/python/check_unified_package.py`](code/python/check_unified_package.py) (`57` tracked files) and re-sealed [`evidence/unified_package_receipt.json`](evidence/unified_package_receipt.json).

---

## 2026-11-22 (Wave 10 Plan) — Monograph Completion Plan (`M0`–`M6`) & Off-Context Swarm Architecture

Added [`docs/monograph_completion_plan.md`](docs/monograph_completion_plan.md) (`AuthorityEffect: None`, `ExecutionAuthority: NONE`) specifying the bounded `M0 -> M6` worktree wave schedule, off-context `sakana`/`openai` swarm verification firewall (`Certificate != Authority`, `max_retries=0`, `max_repairs=2`), hybrid ephemeral `.olean` `ChalmersCore.lean` shared-kernel architecture, reusable `chalmers-slice-executor` workspace skill specification, and deferred `M6` mainline `lean4/` + `code/rust/` + `DER-*` DAG graduation for completing *"QM, GR, SR, QUALIA, MIND — Many Shadows, One Primitive Model"* from `b55840202`; registered the plan in [`README.md`](README.md) and [`code/python/check_unified_package.py`](code/python/check_unified_package.py) (`51` tracked files) and re-sealed [`evidence/unified_package_receipt.json`](evidence/unified_package_receipt.json).

---

## 2026-11-22 (Wave 9) — Proposition 2 Dark-Copy Resolution (`CH-11`, `UM-07`, `SD-08`, `UMS-08`)

Completed the bounded two-provider swarm and independent host Lean `4.33.0` + exact zero-float Python analysis of Proposition 2's dark-copy boundary (`CH-11`, `UM-07`, `SD-08`, `UMS-08`, with explicit Genesis Rung-8 `CleanBasisIso` disambiguation) without supplying an independent constitutive law:

1. **Bounded Two-Provider Swarm Execution ([`code/python/run_prop2_dark_copy_swarm.py`](code/python/run_prop2_dark_copy_swarm.py), [`packets/prop2_dark_copy_escapes.yaml`](packets/prop2_dark_copy_escapes.yaml), [`packets/prop2_dark_copy_adversary.yaml`](packets/prop2_dark_copy_adversary.yaml), [`evidence/prop2_dark_copy_swarm_receipt.json`](evidence/prop2_dark_copy_swarm_receipt.json)):** Executed `8` calls with schema-constrained requests across `sakana:fugu-ultra` (`effort=high`), `openai:gpt-6.2-astra` (`background=True`), `openai:gpt-6.2-sol` (`effort=high`), `openai:gpt-5.4-mini` (light triage), and `openai:gpt-4o-mini` (light Claim Hygiene / `Terms` pre-screen) with programmatic allowlist enforcement and `max_retries=0`, keeping the pre-#513 packets byte-pinned under `prop2_dark_copy_swarm_receipt.json`.
2. **Standalone Lean `4.33.0` Resolution ([`lean4/Prop2DarkCopyResolution.lean`](lean4/Prop2DarkCopyResolution.lean)):** Added `30` public theorems (`22` `[]`, `8` `[propext]`, `0` `Classical.choice`, `0` `sorryAx`; expanding standalone package totals to `166` theorems across `6` modules) formalizing lifted `Mealy` / `M_refl`, `GR-BIND`, and Genesis Rung-8-style `CleanBasisIso` invariance on `U × Bool`, physical-parity comparator transfer, constructive `FactorsThrough Prod.fst` equivalence, pullback-product rebracketing, `e`-flip-only trace invariance, bidirectional `PhysicalFactors ↔ FullTraceInvariant` and `FactorsAsProduct ↔ FullTraceInvariant` (under `KeepsBit`), plus finite countermodels for `X_reprobe`, `ω₁` vs `ω₂` lexical revision, fading/dancing qualia coherence, mute-readout coupled steps, and multi-null `V₀` separation.
3. **Zero-Float Exact Verifier, Report Reconciliation & Gate Integration ([`code/python/prop2_dark_copy_audit.py`](code/python/prop2_dark_copy_audit.py), [`evidence/prop2_dark_copy_audit_receipt.json`](evidence/prop2_dark_copy_audit_receipt.json), [`docs/prop2_dark_copy_resolution.md`](docs/prop2_dark_copy_resolution.md), [`paper_claim_ledger.md`](paper_claim_ledger.md), [`code/python/check_unified_package.py`](code/python/check_unified_package.py)):** Verified exhaustive `16`-model pullback/comparator checks, `16,956` `18`-state `M_refl × {0, 1}` state-word traces, `SD-08`-style cross-basis counts, `4,112` exhaustive finite deterministic `(T, O)` systems, and offline swarm policy/redaction/receipt unit tests (`9/9` tests passing); reconciled `docs/prop2_dark_copy_resolution.md` against Wave 7–8 `SD-08` (`#sd-08`) on `main` while keeping `CH-11`, `UM-07`, `SD-08`, and `UMS-08` honestly `OPEN_BRIDGE`; cross-linked `CH-11`, `UM-07`, and `SD-08` in `paper_claim_ledger.md`; and updated `check_unified_package.py` (`12` Python suites, `5` AST zero-float files, `6` Lean modules / `166` theorems, `50` tracked files) plus `unified_lean4_receipt.json` and `unified_package_receipt.json`.

---

## 2026-11-22 (Wave 8) — PR #513 Adversarial Review Remediation (12-Dim `S_3` Interferometer, Selective Target A Closure, Calculated Relativistic Collision, `C_5` Bell Control & Atomic `55`-Row Ledger)

Resolved all nine findings and merge conditions from the independent adversarial review of PR #513 (`7dcd6b356`) across [`lean4/EnactedProcessCalculus.lean`](lean4/EnactedProcessCalculus.lean), [`code/python/sustained_difference_calculus.py`](code/python/sustained_difference_calculus.py), [`docs/sustained_witnessed_difference_program.md`](docs/sustained_witnessed_difference_program.md), [`paper_claim_ledger.md`](paper_claim_ledger.md), [`paper.md`](paper.md), [`docs/antibody_catalog.md`](docs/antibody_catalog.md), [`packets/enacted_process_presentation_audit.yaml`](packets/enacted_process_presentation_audit.yaml), [`lean4/README.md`](lean4/README.md), [`README.md`](README.md), [`reviews/README.md`](reviews/README.md), and [`code/python/check_unified_package.py`](code/python/check_unified_package.py):

1. **Genuine 6-Element `S_3` & Unified 12-Dim `(Q_path, Qutrit_S3, F)` Interferometer (`P1` #1–#2; `SD-05A`, `SD-05B`, `AB-SD-05`):**
   - Replaced 27-element non-bijective `Perm3` and the disconnected `enacted_process` dict with genuine 6-element `inductive S3` (`s3_group_laws`, `repS3_orthogonal`, nontrivial `signS3_nontrivial_hom_and_commutator_loss`) and typed `EnactedInterferometerProcess` whose fields directly drive 12-dimensional forward = backward $p_+$, causal-order swap invariance, reversible `S_3 × S_3` vertex regauging (`36/36` pairs in Python), nonabelian commutator vs abelian shadow separation ($p_+^{\mathrm{actual}} = 1/2$ vs $p_+^{\mathrm{shadow}} = 1$, $\langle Z_F \rangle = -1$), and explicit rejection of 6-field and single-field broken mutants (`enacted_interferometer_full_compatibility_and_gauge_invariance`, `enacted_interferometer_commutator_vs_shadow_and_mutant_rejection`, `test_semantic_mutants_rejected`).
2. **Full Target A Permanent/Minimal Selective Closure & Unitary-Only Negative Control (`P1` #3; `SD-03A`, `SD-03B`, `AB-SD-04`):**
   - Mechanized plateau permanence, minimality, and adaptive branch-path leaf-probability equivalence (`backward_closure_plateau_permanent_and_minimal`, `adaptive_tree_leaf_prob_agrees_on_invariant_closure`), added selective Kraus projections `{P_0^Q, P_1^Q}` (`[2,3,4,5,6]`, `80` map-vec apps / `20,480` rational mults) with a branching adaptive tree (`a=0 -> H CNOT H`, `a=1 -> CNOT`) agreeing across `I ⊗ Z`, and retained unitary-only `{H_Q, CNOT}` (`[2,3,4,5]`, `28` apps / `7,168` mults) as an explicit negative control separated by $\rho_\pm = I_4/4 \pm (I \otimes X)/8$ (`(3/8,1/8,1/8,3/8)` vs `(1/8,3/8,3/8,1/8)`, `two_qubit_selective_measurement_separates_unitary_only_blind_pair`).
3. **Calculated Rindler vs. Schwarzschild Static-Hold Collision & Unified Calculated 5-Bit Transport (`P1` #4; `SD-02A/B`, `SD-05A/B`, `AB-SD-03`):**
   - Replaced hardcoded `R_HALF == R_HALF` with calculated flat Rindler ($\xi_1 = 1/2, \xi_2 = 3/4, a_2/a_1 = 2/3, K = 0$) vs curved Schwarzschild ($r_1 = 4/3, r_2 = 16/7, r_s = 1, a_2/a_1 = 49/216, K_1 = 2187/1024$) static-hold overlap at $\Delta\tau = 1/4, V^2 = 1/2$ (`rindler_vs_schwarzschild_static_hold_clock_collision`, explicitly noting closed-interferometer travel/recombination legs remain owed), and unified Lean and Python on one deterministic `diagnoseWitness` across 5 explicit chosen transport witnesses (`five_way_transport_diagnostic_separation`).
4. **Prose Corrections, Strengthened Semantic Tests, `C_5` Bell-Local Control & Normative Receipt Gate (`P2` #5–#8, §9; `PI-02C`, `SD-04A`, `SD-06A/B`, `SD-07`):**
   - Corrected fission prose (vacuously transitive, asymmetric; every symmetric transitive extension forces `E(L, R)` across all `512` relations) and presentation-invariance prose (invertible gauge maps preserve defect rank; alternative reconstruction sections shift rank `1` vs `0`); upgraded `Pi` covariance to non-maximally-mixed states rejecting `badPiDephase`, mass-normalized `m_a/m_b` ratio with `m_b = 600` negative control, integer non-existence witness `8k + 4 ≠ 0` (`coupled_stiffness_action_vs_zero_stiffness_degeneracy`), exact `32`-machine (`16` fixed-`s_0`) 2-state freshness enumeration with locus-ID/stamp bit costs, and active drift/readout-noise law `1 - 2p(1-p) = 41/50`; formalized `C_5` Bell-local separation (`B <= 4` across `1,024` assignments vs quantum `6`, `v > 2/3`, `4` contexts, `c5_bell_local_ceiling_four_vs_quantum_six`); expanded [`lean4/EnactedProcessCalculus.lean`](lean4/EnactedProcessCalculus.lean) to **`43` public theorems** (`136` combined across `5` Lean `4.33.0` modules: `79 []`, `32 [propext]`, `25 [propext, Quot.sound]`, `0` `Classical.choice`, `0` `sorryAx`); split compound claims into **`55` atomic ledger rows** (`PI-02A/B/C`, `PI-03A/B`, `SD-02A/B..SD-06A/B`); added a Relocated Archival Link Adapter table and Resource & Complexity Cost Ledger; and tightened `sustained_difference_calculus.py`'s `verify_receipt_file()` across all metadata fields (`7` generation / `9` total tests).

---

## 2026-11-22 (Wave 7) — Lossless `qm_path_integral_projection` Merge & Six-Advance Sustained Witnessed Difference Program

Relocated all `7` files of `experiments/qm_path_integral_projection` (`cb6c5f298`) via `git mv` into `experiments/chalmers/sources/qm_path_integral_projection/` with zero byte modifications and launched the **Sustained Witnessed Difference & Presentation-Independent Action-Phase Program**:

1. **Byte-Preserved Relocation & Convention Reconciliation ([`paper.md`](paper.md) §3.3; [`paper_claim_ledger.md`](paper_claim_ledger.md) `PI-01..06`; [`../README.md`](../README.md)):**
   - Moved all `7` tracked files of `experiments/qm_path_integral_projection/` (`paper.md`, `paper_claim_ledger.md`, `paper_change_log.md`, `docs/sources.md`, `lean4/FiniteProjection.lean`, `code/finite_projection.py`, `code/tests/test_finite_projection.py`) cleanly into `sources/qm_path_integral_projection/` (`R100`, verified against `cb6c5f298` Git blobs under `--verify-history`).
   - Reconciled the `+1` graph-circuit convention (`prod CZ H^5 ket0^5` in [`sources/qm_path_integral_projection/lean4/FiniteProjection.lean`](sources/qm_path_integral_projection/lean4/FiniteProjection.lean)) with `CH-05`'s `-1` Ising state (`e^{-i pi/4 sum Z_j Z_{j+1}} ket+^5` in `verify_paper.py`) via exact factorized $\bigotimes_{j=0}^4 Z_j$ conjugation preserving all `180` $q_{\le 2}$ marginal entries, and kept both lower-bound triples (`1/2` for arbitrary $f(q_{\le 2}(\sigma))$ on $\{\rho_{C_5}, I_{32}/32\}$ vs $r \approx 0.682328$ for factorized product states across `15` observables) separate (`AB-SD-02`, `PI-02`, `PI-03`).
2. **Standalone Lean `4.33.0` Calculus (`35` New Theorems; [`lean4/EnactedProcessCalculus.lean`](lean4/EnactedProcessCalculus.lean); [`lean4/README.md`](lean4/README.md)):**
   - Mechanized Advances 1–6 and Targets A & B using `import Init` only, zero `Classical.choice`, zero `sorryAx`, and axioms strictly within `{propext, Quot.sound}` (`15 []`, `5 [propext]`, `15 [propext, Quot.sound]`), expanding total checked Lean coverage across the package's `5` files (`UnifiedPullbackObstruction.lean`, `GhzBellSeparation.lean`, `ReflectiveRevisionBoundary.lean`, `EnactedProcessCalculus.lean`, and preserved `FiniteProjection.lean`) to **`128` public theorems** (`79 []`, `27 [propext]`, `22 [propext, Quot.sound]`).
3. **Exact Zero-Float Python Verifier, Program Monograph, PFP Packet & Extended Master Gate:**
   - Added [`code/python/sustained_difference_calculus.py`](code/python/sustained_difference_calculus.py) (`6` generation suites + `2` replay-only receipt tests = `8` checks over exact `int`, `bool`, `Fraction`, `QSqrt2`, `QSqrt2I` with [`evidence/sustained_difference_calculus_receipt.json`](evidence/sustained_difference_calculus_receipt.json)), [`docs/sustained_witnessed_difference_program.md`](docs/sustained_witnessed_difference_program.md), [`packets/enacted_process_presentation_audit.yaml`](packets/enacted_process_presentation_audit.yaml), `AB-SD-01..08` in [`docs/antibody_catalog.md`](docs/antibody_catalog.md) (`54` antibodies total), `SD-01..08` and `PI-01..06` in [`paper_claim_ledger.md`](paper_claim_ledger.md) (`47` canonical rows across `6` families and all `7` statuses), and §6.3 in [`paper.md`](paper.md).
   - Extended [`code/python/check_unified_package.py`](code/python/check_unified_package.py) to execute `10` offline Python suites (including relocated `test_finite_projection.py` and `sustained_difference_calculus.py`), check all `4` AST zero-float Python verifiers, verify all `5` Lean `4.33.0` modules (`FiniteProjection.lean` exempt-pinned as preserved `import Std`), enforce Claim Hygiene/`Terms` and relative links across the new monograph and YAML packet, verify `sustained_difference_calculus_receipt.json` alongside existing receipts, and confirm `cb6c5f298` Git blob parity under `--verify-history`.

---

## 2026-11-21 (Wave 6) — PR #492 Round 3 Review Remediation

Addressed all three findings (`P1` GHZ detector loss, `P2` #1 detector outcome-independence on `M-ORB-PAD`, `P2` #2 self-audit receipt generation vs replay counts) and the `51/100` raw-ballot synthesis from Round 3 review on `569b8a1`:

1. **GHZ Companion Ideal Benchmark vs. Three-Site Detector-Loss Reversal (`P1`; `AB-WAVE2-09`, `CH-04`):**
   - Labeled `C-CHAIN-GHZ`'s $(5 + \sqrt{2})/8 \approx 0.801777$ as the **ideal unit-efficiency ($\eta = 1$) benchmark** across [`docs/unified_experiment_protocol.md`](docs/unified_experiment_protocol.md), [`paper.md`](paper.md), [`docs/ultimate_mystery_synthesis.md`](docs/ultimate_mystery_synthesis.md), [`docs/antibody_catalog.md`](docs/antibody_catalog.md), and [`paper_claim_ledger.md`](paper_claim_ledger.md), and added the exact all-issued loss law under the protocol's bit-`0` fallback ($P_Q^{\mathrm{det}\text{-}0}(\eta_A, \eta_B, \eta_C) = \frac{4 + \eta_A\eta_B + 2(1-\eta_A)(1-\eta_B)}{8} + \frac{\eta_A\eta_B(1 + \eta_C)}{8\sqrt{2}}$): at independent $90\%$ site efficiency ($\eta = 9/10$), all-issued win rate for **either** cue sign $s \in \{0, 1\}$ is $\frac{483}{800} + \frac{1539\sqrt{2}}{16000} \approx \mathbf{0.739780} < \frac{3}{4} = 0.75$, with violation on $\eta \in [0, 1]$ starting above $\eta_* = \frac{\sqrt{19 + 22\sqrt{2}} - (1 + 3\sqrt{2})}{2} \approx 0.918196$ ($\approx 91.82\%$; certified bracket $\frac{183639}{200000} < \eta_* < \frac{229549}{250000}$), mechanized in `ghz_deterministic_zero_fallback_loss_reversal_and_threshold` and `ghz_asymmetric_zero_fallback_closed_form_and_cue_invariance` ([`lean4/GhzBellSeparation.lean`](lean4/GhzBellSeparation.lean)) and `verify_ghz_detector_loss_threshold` ([`code/python/unified_ghz_bell_probe.py`](code/python/unified_ghz_bell_probe.py)).
2. **Explicit Outcome-Independent Detector Loss Terms on `M-ORB-PAD` (`P2` #1; `AB-PHYS-15`, `QP-02`):**
   - Stated explicitly that obtaining $E_{\mathrm{rec}}^{\mathrm{fair}}(x, y) = \mathbb{E}[I_A I_B K_A K_B \mid x, y] = \eta_A \eta_B E_{\mathrm{ideal}}(x, y)$ requires the click-flag pair $(I_A, I_B)$ to be jointly independent of $(K_A, K_B, x, y)$ with independent site rates ($\mathbb{P}(I_A = i_A, I_B = i_B \mid K_A, K_B, x, y) = \eta_A^{i_A}(1-\eta_A)^{1-i_A}\eta_B^{i_B}(1-\eta_B)^{1-i_B}$, factoring the joint click rate and preserving ideal mean parity on detected pairs), mechanized the `64`-branch `outcomeIndepFairFallbackSum` factorization alongside both the click-only-on-$+$ and pairwise-independent XOR-loss counterexamples ($E_{\mathrm{ideal}} = 0$, independent $1/2$ click flags, $E_{\mathrm{rec}}^{\mathrm{fair}} = 1/4 \ne 0$) in `state_dependent_loss_breaks_fair_fallback_attenuation`.
3. **Honest Generation (`8/8`) vs. Post-Write Binding vs. Full Replay (`10/10`) Receipt Counts & CLI/Custody Hardening (`P2` #2; `AB-PHEN-12`):**
   - Removed `_WRITING_RECEIPT` and both early returns from [`code/python/self_awareness_revision_audit.py`](code/python/self_awareness_revision_audit.py) (enforced via AST guard against `return` and `skipTest` inside `test_*` methods); `write_receipt(out_path)` now runs strictly the `8` domain/AST checks (`generation_tests_run: 8, generation_tests_passed: 8`), atomically writes and executes `verify_receipt_file(out_path)` (`post_write_binding_check`), and records the `2` replay-only checks and `10`-test suite under `full_suite_replay` (verified against the live subprocess replay in [`code/python/check_unified_package.py`](code/python/check_unified_package.py)), with `-v`/`--verbose` custom-path `--write-receipt` handling, atomic custom-path receipt verification and host-path sanitization across all three Python verifiers, repo-root dotted-module invocation without `sys.path` mutation, and SHA-256 + Claim Hygiene/`Terms` custody across all **`30` tracked package files** (including [`packets/chalmers_stalk_adversary.yaml`](packets/chalmers_stalk_adversary.yaml) and [`packets/ultimate_mystery_four_pillar_audit.yaml`](packets/ultimate_mystery_four_pillar_audit.yaml)).
4. **Phase-Invariant Raw Ballot `P(D = SAME | x, y, delta) = 51/100` Single-Trial Synthesis ([`paper.md`](paper.md) Abstract, §4.2, §6.2; [`docs/unified_experiment_protocol.md`](docs/unified_experiment_protocol.md) §§1.1, 4.1):**
   - Verified in [`code/python/unified_ghz_bell_probe.py`](code/python/unified_ghz_bell_probe.py) and mechanized in `raw_ballot_same_51_100_hides_phase` ([`lean4/ReflectiveRevisionBoundary.lean`](lean4/ReflectiveRevisionBoundary.lean), bringing standalone Lean `4.33.0` coverage to **`87` public theorems**: `63` `[]`, `17` `[propext]`, `7` `[propext, Quot.sound]`, `0` `Classical.choice`, `0` `sorryAx`) that independent polarity switches $(\ell_A, \ell_B)$ hold $P(D = \mathrm{SAME} \mid x, y, \delta) = 51/100$ on the illustrative report/ballot table ($d_0 = 1/50, e_{0,i} = 0$)—and $\frac{1}{2}(1 + d_0 + d_A e_{0,A} + d_B e_{0,B} + j e_{0,A} e_{0,B})$ on general constant nuisance-bias tables—at every gravitational phase $\delta$ until the ledger joins $D$ to $\ell_A \ell_B$ in $C_D(\eta_A, \eta_B)$.

---

## 2026-11-21 (Wave 5) — PR #492 Round 2 Review Remediation

Addressed all five technical findings (`P1` #1–#2, `P2` #3–#5) and the three-record clock-model response synthesis from Round 2 review on `52c1038`:

1. **Four-Case Matched-Movie Pad Prediction Closing the Blind Motor Shortcut (`P1` #1; `AB-PHYS-14`, `QP-02`, `QP-03`):**
   - Replaced the two-case $b = d$ matched-movie subset (where eyes-closed motor memory $\hat{b} = d$ scored `2/2 = 1`) with independent randomization of $(h_i, b_i, d_i) \in \{\pm 1\}^3$ (`8` equiprobable cases, excursion $u^{(d)} = (0, d, 0, -d, 0)$), scoring the predicted direction of colour change $\operatorname{sgn}(c_i(+1) - c_i(0)) = b_i \in \{\pm 1\}$ before executing a fresh positive push (`4` vs `2` at $h = +1$; `-2` vs `-4` at $h = -1$). Both matched-movie pairs survive for each resting tint, while movement-only predictors score **`1/2`** (`4/8`), passive five-frame predictors score **`1/2`** (`4/8`), and the joint movement-and-appearance predictor $d_i \operatorname{sgn}(c_{i,2} - c_{i,1})$ scores **`1`** (`8/8`; mechanized in `four_case_matched_movie_separates_joint_from_motor_and_frames`).
2. **Restored Archived Independent Fair Missed-Click Fallback & Efficiency Scaling (`P1` #2; `AB-PHYS-14`, `QP-02`):**
   - Restored the archived `L9` independent local fair missed-click fallback $\xi_i \in \{\pm 1\}$ ([`laboratory_and_space_tests.md`](sources/gerunds_reunion_astra/docs/laboratory_and_space_tests.md) line 160), yielding unbiased all-issued-trial scaling $E_{\mathrm{rec}}^{\mathrm{fair}} = \eta_A \eta_B E_{\mathrm{ideal}}$ and $C_D(\eta_A, \eta_B) = \eta_A \eta_B \cdot 2\sqrt{2}\,W V \cos(\delta - \delta_*)$ (`0` on flat clock $F$ at every $(\eta_A, \eta_B)$, and $\approx 1.904509 > 2|W| = 1.696512$ at $\eta = 9/10$), marked the exact table as the $\eta = 1$ benchmark, and mechanized `missed_click_fallback_offset_vs_fair_attenuation` showing deterministic `+1` fallback adds $+2(1 - \eta)^2 W = 0.02\,W = 6627/390625$ at $\eta = 9/10$.
3. **Explicit Cue-Sign Routing in Sequential Travelling Probes (`P2` #3; `AB-WAVE2-08`, `CH-04`):**
   - Scoped `P_seq = 1` and $32$-cell classical Born mimicry to fixed-$s$ or source-stamped-$s$ runs, and mechanized `s_blind_two_hop_probe_bounded_by_three_quarters` (plus exhaustive `16,384`-strategy census in `verify_s_blind_sequential_probe_ceiling`) establishing that when fair $s$ goes strictly to the future interlock $O$, every $s$-blind sequential strategy wins `1/2` on each $y = 1$ cell and is bounded by **`6/8 = 3/4`**.
4. **Minimal `2`-State Rung-4 Last-Answer Repeater (`P2` #4; `AB-PHEN-11`, `UM-04`):**
   - Updated Rung 4's smallest defeating mimic to the `2`-state (`1`-bit) last-authenticated-answer repeater (`4/4 = 1` in-sample, `auth = 0` invariant, `0/4 = 0` held-out on $\{id, not\}$; `1`-state ceiling `2/4 = 1/2`), mechanized in `rung4_two_state_last_answer_mimic_minimal` (`83` total public Lean `4.33.0` theorems across the three modules).
5. **Custom `--write-receipt <out_path>` Post-Write Verification Fix (`P2` #5; `AB-PHEN-11`):**
   - Fixed `write_receipt(out_path)` in [`code/python/self_awareness_revision_audit.py`](code/python/self_awareness_revision_audit.py) to verify `out_path` directly via `verify_receipt_file(out_path)` rather than rereading `_DEFAULT_RECEIPT_PATH`, backed by `test_write_receipt_custom_path_with_stale_default`.
6. **Three-Record Clock-Model Response Synthesis ([`paper.md`](paper.md) Abstract, §§1.2, 4.2; [`docs/unified_experiment_protocol.md`](docs/unified_experiment_protocol.md) §1.1):**
   - Stated explicitly which of the three `M-ORB-PAD` records changes across clock models: single-person four-case pad predictions (`1` vs `1/2`) and local encounter marginals remain invariant across $\delta$ because each local spin sign $k_i$ is fair, the switch-weighted dyadic ballot $C_D$ varies with the clock model (`2.351246 * η_A η_B` on curved $G$ vs `0` on flat $F$), and pre-review sealed testimony (`DER-16571`) records felt character separately.

---

## 2026-11-21 (Wave 4) — PR #492 Review 1 & Review 2 Remediation

Addressed all findings from Review 1 (occurrence freshness vs. rereading on `[a, a]`) and Review 2 (end-to-end framing, copy/arm lineage, dyadic channel terms, Bell-local ceiling, Charlie function locality, secret gate-fault self-audit, and cross-platform Lean receipt reproducibility):

1. **Main End-to-End Experiment First & Explicit Trial-Arm Copy Lineage ([`paper.md`](paper.md) Abstract, §§1.2, 4.2; [`docs/unified_experiment_protocol.md`](docs/unified_experiment_protocol.md) §§1.1–1.2, 4.1):**
   - Placed the **main end-to-end causal experiment (`M-ORB-PAD`)** first: orbital spin-clock memories $(Q_A, Q_B)$ at $(16m, 8m)$ accumulate differential proper time across gate $T$, shifting entangled phase $\delta = \omega T G$, whose spacelike spin latches $(k_A, k_B)$ drive active push-pull colour pads $c_i(u) = h_i H + b_i L u$ at $O$. Highlighted the **Matched-Movie Pre-Push Prediction** (`1` active `(u_t, c_t)` accuracy vs `1/2` passive visual ceiling when predicting `4` vs `2` *before* executing fresh $u = +1$ on identical five-frame sequences `(3, 4, 3, 2, 3)`), keeping pre-review sealed testimony (`DER-16571`) as a separate first-person record.
   - Separated **companion trial arms** (`C-CHAIN-GHZ`, `C-CHAIN-CUT`, `C-LOOP-RING`, `C-REUNION`, `C-RIM-FRESH`) with explicit copy/arm/input lineage, backed by `ghz_zzx_setting_erases_cue_sign` ([`lean4/GhzBellSeparation.lean`](lean4/GhzBellSeparation.lean)) and `verify_tau4_zzx_postmeasurement_erasure` ([`code/python/unified_ghz_bell_probe.py`](code/python/unified_ghz_bell_probe.py)) showing that $(Z_A, Z_B, X_C)$ at $\tau = 4$ erases cue sign $s$ from outcomes and post-measurement states (`1/2` downstream ceiling, `AB-WAVE2-07`).
2. **Restored Dyadic Channel Factorization Terms & General Bell-Local Ceiling `2|W|` vs. Noisy Rotor `2|W|V` ([`docs/unified_experiment_protocol.md`](docs/unified_experiment_protocol.md) §4.1; [`paper.md`](paper.md) §4.2; [`paper_claim_ledger.md`](paper_claim_ledger.md) `QP-02`, `QP-03`):**
   - Restored conditional independence of local report errors given stimuli and Markovian ballot sufficiency/transfer on $(r_A, r_B)$ beside $M_{xy} = j p_A p_B E_{xy}$, verified the shared-sign countermodel ($r_i = Z \ell_i k_i, D = r_A r_B \implies p_A = p_B = 0$ vs $M_{xy} = E_{xy} \ne 0$, `AB-PHYS-13`), and added the held-out paired-trial conditional covariance check $\operatorname{Cov}(r_A, r_B \mid h_A, b_A, h_B, b_B) = 0$.
   - Separated the **general Bell-local ceiling** $2|W| = 26508/15625 = 1.696512$ (attained by sending common fair sign $\Lambda \in \{\pm 1\}$ for every setting, raw $S_k = 2$) from the **specific noisy equatorial rotor** $2 W V = 649446/390625 \approx 1.662582$ ($V = 49/50$).
3. **Strict Site-Local Charlie Function Signature in Sequential & Blocked Probe Checks ([`code/python/unified_ghz_bell_probe.py`](code/python/unified_ghz_bell_probe.py); [`lean4/GhzBellSeparation.lean`](lean4/GhzBellSeparation.lean)):**
   - Refactored `charlie_probe_det(m_bc)` and `charlie_probe_born(m_bc, lam1, lam2, lam3, eta, cue_sign)` with `c = lam3` on `m_bc = 0` (zero `x` or `y` parameters), matching all `32` Born cells for each cue sign while staying pointwise invariant across $y$ at $x = 0$ and across $(x, y)$ when blocked (`3/4`, `strict_two_hop_probe_wins_all_four`, `blocked_two_hop_probe_reduces_to_local_bound`).
4. **Named-Perturbation `108`-Transition Command-ID Copier Equivalence & Secret Gate-Fault Trial ([`code/python/self_awareness_revision_audit.py`](code/python/self_awareness_revision_audit.py); [`lean4/ReflectiveRevisionBoundary.lean`](lean4/ReflectiveRevisionBoundary.lean); `UM-04`, `AB-PHEN-10`):**
   - Mechanized `command_id_copier_matches_all_108_named_perturb_transitions` (showing copying stored command IDs reproduces all `108` named-`PERTURB` transitions without gate inspection) and `secret_gate_fault_separates_internal_probe_from_command_copier` (holding `announced_cmd = DIRECT` fixed under secret gate faults separates `2`-query internal gate probing `3/3 = 1` from command-ID copying `1/3`, `0/2` on faults).
5. **Review 1 Occurrence Freshness vs. Rereading (`"I Heard It Again"`: `[a, a]` on `W`; `UM-08`, `AB-PHEN-09`):**
   - Connected `OWE-203`/`DER-800`/`OWE-05`, `DER-14201`/`OWE-250`/`OWE-07`, and `DER-209` to five new Lean `4.33.0` theorems (`token_only_witness_indistinguishable_on_reread_vs_fresh`, `no_token_only_counter_counts_distinct_occurrences`, `write_on_read_locus_stamp_separates_fresh_from_reread`, `intervening_boundary_gap_separates_fresh_from_reread`, `one_freshness_bit_necessary_and_sufficient_on_second_read`) and `audit_occurrence_freshness_vs_reread` (`0/64` 2-state and `0/729` 3-state token-only separation vs `(1, 2)` under locus write-on-read or boundary release), expanding standalone Lean coverage to **`79` public theorems** (`61` `[]`, `16` `[propext]`, `2` `[propext, Quot.sound]`, `0` `Classical.choice`, `0` `sorryAx`) and the unified ledger to **`33` rows**.
6. **Cross-Platform Lean Compiler Identity & Per-Theorem Axiom Census ([`code/python/check_unified_package.py`](code/python/check_unified_package.py)):**
   - Preserved `d6c225585` cross-platform compiler comparison (`{"version": "4.33.0", "commit": "d8b18978322de05a8f3dba51ef03cf5461676c17"}`) and per-theorem `axiom_census` verification against `evidence/unified_lean4_receipt.json`, adding `--write-lean-receipt` to refresh the `79`-theorem census deterministically.

---

## 2026-11-21 (Wave 3) — Unified Master Manuscript, Canonical Claim Ledger, Documentation Indexes, and Single Offline Package Gate

Completed the Wave 3 synthesis and offline verification gate across `experiments/chalmers/`:

1. **Unified Master Manuscript ([`paper.md`](paper.md)):** Rewrote root `paper.md` as one cohesive working manuscript on declared **terms** (`Terms`, `supplies_terms`, `holds_on`), integrating:
   - Jeremy's opening pink-squares inquiry and lexical word revision (`"glowed"` $\mapsto$ `"haloed"`, distinguished from physical bodily retreat per `AB-PHEN-01`), adverbial priority (`GR-Q2`), relational tuple binding (`GR-BIND`), and `ReportDescent` / `ResidueRefinement` foundations;
   - **Stage I–IV Unified Experimental Protocol ([`docs/unified_experiment_protocol.md`](docs/unified_experiment_protocol.md)):** Schwarzschild static ($4L/3, 16L/7$, ratio $2/3$) and circular-geodesic ($16m, 8m > 6m$, $G > G_N > F$) clock comparisons, hidden-cut Breidbart decoding ($3/4 < (2 + \sqrt{2})/4 < 1$, zero cue mutual information), `DER-16570` legwise clock calibration, $\le 0.18\,\mathrm{m/s^2}$ accelerometer separation, closing the $3{,}584$-distribution $X/Z$ stabilizer classical equivalence at $\tau = 4$ via $D = (Z - X)/\sqrt{2}$ (ideal $P_Q(\eta = 1) = (5 + \sqrt{2})/8 > 3/4 = P_L$ under spacelike local readouts versus $P_{\mathrm{seq}} = 1$ sequential probe signaling), the five-spin Ising ring ($r^3 + r = 1$), the two-mass QGEM normal rate ($\nu_e = |\delta|/(2\hbar)$), the two-copy split-edge clock triangle ($(9 + 3\sqrt{2})/16$ across $19$ sectors), Reunion Case M ($17/20 > 3/4$) and Living Decision minimax floors ($11/16, 13/18, 203/288, 23/32$), the active `SAME`/`DIFFERENT` push-pull colour pad ($C_D \approx 2.351246$ across four ablations), `L7` reset retention ($2, 4, 8$), four-packet warrant revision ($16 \to 4 \to 2 \to 1$), `DER-16571` sealed testimony, and Stage IV's pointwise pullback $U \times_X V$ (`Prop. 1`), Strict Mirroring (`SM`) versus Weak Monotonicity collapse, step-3 presence-premise boundary, `Prop. 2` $U \times \{0, 1\}$, and `NT` bijection invariance;
   - **Ultimate Mystery Four-Pillar Synthesis ([`docs/ultimate_mystery_synthesis.md`](docs/ultimate_mystery_synthesis.md)):** Perspectival Projection Obstructions on Local Terms mapped explicitly into Quantum Mechanics, General Relativity, a six-rung Self-Awareness transducer ladder up to `9`-state Myhill-Nerode-minimal closed-loop `M_refl`, and Qualia, bounded by the `N2` (`FiniteCorrespondenceGate` / `DER-15009`) non-collapse theorem and explicit open bridges.
2. **Unified Claim Ledger ([`paper_claim_ledger.md`](paper_claim_ledger.md)):** Built `32` canonical rows (`CH-01..11`, `GR-01..09`, `QP-01..05`, `UM-01..07`) with unique lowercase `<a id>` anchors, all seven epistemic status distinctions (`REUSED`, `LEAN4_CHECKED`, `EXACT_PY_CHECKED`, `BENCHMARK`, `CANDIDATE`, `EMPIRICAL_HYPOTHESIS`, `OPEN_BRIDGE`), `(task, comparison class, cost measure)` triples on every bound, and links to the preserved `96`-row Reunion archive ledger ([`sources/gerunds_reunion_astra/paper_claim_ledger.md`](sources/gerunds_reunion_astra/paper_claim_ledger.md)).
3. **Canonical Entry, Rust & Review Indexes ([`README.md`](README.md), [`code/rust/README.md`](code/rust/README.md), [`reviews/README.md`](reviews/README.md)):** Documented package structure, experimental scope, promoted mainline links (`DER-16570`, `DER-16571`), preserved Rust suites plus `test_report_closure.rs`, and Wave 1–3 external, red-team, and cross-family PFP adversarial findings ([`docs/antibody_catalog.md`](docs/antibody_catalog.md)).
4. **Single Offline Package Gate ([`code/python/check_unified_package.py`](code/python/check_unified_package.py), [`evidence/unified_package_receipt.json`](evidence/unified_package_receipt.json)):** Added a deterministic zero-float Python 3.12 standard-library verifier running all preserved Python suites and Reunion archive checks (`--verify-history`), both new exact Python verifiers (`unified_ghz_bell_probe.py`, `self_awareness_revision_audit.py`), AST zero-float checks, direct `lean` `4.33.0` compilation and `#print axioms` verification across all `3` standalone Lean modules (`69` theorems strictly within `{propext, Quot.sound}`), ledger/anchor/relative-link checks, Claim Hygiene and `Terms` lexicon scanning across all `9` newly authored/edited Markdown files, and SHA-256 receipt binding.

---

## 2026-11-21 (Wave 2) — Unified Protocol, Four-Pillar Synthesis, Exact Zero-Float Verifiers, Standalone Lean 4.33.0 Modules, and PFP Red-Team Catalog

1. **Wave 2A — Unified Experimental Protocol & Exact Algebraic Probe:** Authored [`docs/unified_experiment_protocol.md`](docs/unified_experiment_protocol.md), [`code/python/unified_ghz_bell_probe.py`](code/python/unified_ghz_bell_probe.py) (`8` exact `Fraction` / `QSqrt2` / `QSqrt2I` tests, zero `float` literals), and [`evidence/unified_ghz_bell_probe_receipt.json`](evidence/unified_ghz_bell_probe_receipt.json).
2. **Wave 2B — Four-Pillar Synthesis & Six-Rung Transducer Verifier:** Authored [`docs/ultimate_mystery_synthesis.md`](docs/ultimate_mystery_synthesis.md) (executing Dossier §10 Primary Query and Nudges 1–4 within word budgets), [`code/python/self_awareness_revision_audit.py`](code/python/self_awareness_revision_audit.py) (`7` exact `int` / `bool` / `Fraction` tests, zero `float` literals), and [`evidence/self_awareness_revision_audit_receipt.json`](evidence/self_awareness_revision_audit_receipt.json).
3. **Wave 2C — Standalone Lean `4.33.0` Kernel Formalizations (`import Init` only):** Authored [`lean4/UnifiedPullbackObstruction.lean`](lean4/UnifiedPullbackObstruction.lean) (`19` theorems), [`lean4/GhzBellSeparation.lean`](lean4/GhzBellSeparation.lean) (`31` theorems), [`lean4/ReflectiveRevisionBoundary.lean`](lean4/ReflectiveRevisionBoundary.lean) (`19` theorems), [`lean4/README.md`](lean4/README.md), and [`evidence/unified_lean4_receipt.json`](evidence/unified_lean4_receipt.json) (`69` total public theorems: `53` axiom-free `[]`, `14` `[propext]`, `2` `[propext, Quot.sound]`, `0` `Classical.choice`, `0` `sorryAx`).
4. **Red-Team Antibody & Cross-Family PFP Harvest:** Authored [`docs/antibody_catalog.md`](docs/antibody_catalog.md) (`36` failure modes `AB-PHYS-01..12`, `AB-WAVE2-01..06`, `AB-PHEN-01..08`, `AB-GOV-01..04`, `AB-MINED-01..06`) informed by live PFP Symbol-Game dispatches on [`packets/chalmers_stalk_adversary.yaml`](packets/chalmers_stalk_adversary.yaml) and [`packets/ultimate_mystery_four_pillar_audit.yaml`](packets/ultimate_mystery_four_pillar_audit.yaml).

---

## 2026-11-21 (Wave 1) — Lossless Single-Folder Consolidation and Mainline DAG Link Update

1. **Lossless Source Consolidation from Commit `c609ca44f29446275d8de494fe06940773584c3d`:**
   - Snapshotted v1 root `paper.md` byte-identically to [`sources/chalmers_v1/paper_v1.md`](sources/chalmers_v1/paper_v1.md) and relocated [`sources/chalmers_v1/chalmers_no_zombie.md`](sources/chalmers_v1/chalmers_no_zombie.md) and [`sources/chalmers_v1/three_family_section_skeleton.md`](sources/chalmers_v1/three_family_section_skeleton.md) via `git mv`;
   - Relocated [`code/python/verify_paper.py`](code/python/verify_paper.py), [`code/python/correction_carriers.py`](code/python/correction_carriers.py), and [`code/python/classical_control.py`](code/python/classical_control.py) under `code/python/`;
   - Relocated all `49` files of `experiments/gerunds_reunion_astra` byte-identically to [`sources/gerunds_reunion_astra/`](sources/gerunds_reunion_astra/README.md) (detailed Reunion history preserved in [`sources/gerunds_reunion_astra/paper_change_log.md`](sources/gerunds_reunion_astra/paper_change_log.md));
   - Relocated all `8` files of `experiments/qualia_qm_gr_probe` byte-identically to `sources/qualia_qm_gr_probe/` ([`task2_answer.md`](sources/qualia_qm_gr_probe/task2_answer.md), [`qm_gr_qualia_scenario_review.md`](sources/qualia_qm_gr_probe/qm_gr_qualia_scenario_review.md), [`thought_experience_research_dossier_v2.md`](sources/qualia_qm_gr_probe/thought_experience_research_dossier_v2.md)).
2. **Mainline DAG Reference Update:** Updated `doc_refs` on `DER-16570` and `DER-16571` in `dag/derivation_dag.json`, [`../../dag/derivations/integration/encounter_and_replay/README.md`](../../dag/derivations/integration/encounter_and_replay/README.md), and [`../README.md`](../README.md) to point to the relocated Reunion paths while keeping all historical receipts byte-identical.

---

## Four-Point Claim Hygiene Summary

1. **What this log supports:** An auditable, non-destructive record of Waves 1–10 consolidation, protocol/synthesis/kernel verification, manuscript/ledger/gate integration, PR #492 Round 1–3 review remediations, Wave 7 `qm_path_integral_projection` consolidation + Sustained Witnessed Difference Program integration, Wave 8 PR #513 adversarial review remediation, Wave 9 Proposition 2 dark-copy resolution, and Wave 10 `M0-Swarm` + Wave-1 `Join1` (`#521`–`#524`, `ChalmersCore.lean`, `wave1_swarm_runs_bundle.tar.gz`, and pre-`M3` preflight verification) across `experiments/chalmers/`.
2. **What this log does not support:** A change-log entry is provenance metadata rather than independent mathematical or empirical evidence; verification resides solely in the executable scripts, Lean modules, and JSON receipts cited above.
3. **The narrowest defensible claim:** All pre-consolidation files from `chalmers_v1`, `gerunds_reunion_astra`, `qualia_qm_gr_probe`, and `qm_path_integral_projection` retain their original bytes under `sources/`, while the unified root manuscript, Wave 7–8 monograph, Wave 9 Proposition 2 resolution report, Wave 10 `M1b` / `M2` / `M5-Harness` reports, shared `ChalmersCore.lean`, `59`-row atomic ledger, `16` Python suites (`9` AST zero-float verifiers), and `10` standalone Lean `4.33.0` modules (`243` public theorems) pass `check_unified_package.py --verify-history` offline with `runs/` absent.
4. **The next test needed:** Re-run `py -3.12 experiments/chalmers/code/python/check_unified_package.py --verify-history` after any future edit before launching Wave-2 Slice `M3` (`feat/chalmers-m3-unified-carrier-pi`) or proposing slice-by-slice promotion to mainline `dag/`, `lean4/`, or `code/rust/`.

```

## `experiments/chalmers_gr_sr_qm_qualia_review/Chalmers_Review_Receipts/Chalmers_Review_Receipts/sources/paper_claim_ledger(1).md`

- original: `experiments/chalmers_gr_sr_qm_qualia_review/Chalmers_Review_Receipts/Chalmers_Review_Receipts/sources/paper_claim_ledger(1).md`
- sha256: `cb489c3df95b3f97ef941638c3de166ec21c77ff313590ffa14918f78cd300f2`
- words: 9462

```markdown
# Unified Claim Ledger — Chalmers Consolidation

**Manuscript:** [`paper.md`](paper.md)  
**Master Offline Verifier:** [`code/python/check_unified_package.py`](code/python/check_unified_package.py) · **Receipt:** [`evidence/unified_package_receipt.json`](evidence/unified_package_receipt.json)  
**Preserved Archive Ledgers:** [`sources/gerunds_reunion_astra/paper_claim_ledger.md`](sources/gerunds_reunion_astra/paper_claim_ledger.md) (`96` historical `GR-*` rows) · [`sources/qm_path_integral_projection/paper_claim_ledger.md`](sources/qm_path_integral_projection/paper_claim_ledger.md) (`8` archived `QP-01..08` action-phase rows reconciled here as `PI-01..06`)  
**AuthorityEffect:** None.

**Terms & Ledger Rule:** Every row states a claim of [`paper.md`](paper.md) that holds on its declared **terms** (`Terms`, `supplies_terms`, `holds_on`). No row inherits broader force solely by sharing words such as *obstruction*, *holonomy*, or *presence* with another row. Every lower bound, minimum state/bit count, or optimal ceiling states its **(1) task**, **(2) comparison class**, and **(3) cost or score measure**. Each row carries a unique HTML anchor `<a id="..."></a>` matching its lowercase claim identifier.

## Closed Status Taxonomy

- `REUSED` — Established in a promoted mainline Omega Codex module (`lean4/` or `code/rust/`) with a committed verification receipt.
- `LEAN4_CHECKED` — Checked in a standalone Lean `4.33.0` module under [`lean4/`](lean4/README.md) (`import Init` / `import ChalmersCore` only, zero `sorryAx`, zero `Classical.choice`, axioms strictly within `{propext, Quot.sound}`).
- `EXACT_PY_CHECKED` — Checked in deterministic zero-floating-point Python arithmetic (`int`, `bool`, `fractions.Fraction`, `QSqrt2`, or `QSqrt2I`) with a SHA-256 receipt under [`evidence/`](evidence/unified_package_receipt.json).
- `BENCHMARK` — Quantitative model prediction under explicitly declared physical and channel terms with checked finite or algebraic arithmetic.
- `CANDIDATE` — Proposed operational or unifying formal mechanism under active adversarial test against finite mimics.
- `EMPIRICAL_HYPOTHESIS` — Testable prospective protocol about human participants or laboratory/spaceflight hardware not yet performed.
- `OPEN_BRIDGE` — Irreducible constitutive, modal, or psychophysical link not settled by public behavioral or physical equations alone.

---

## Canonical Claim Register (`CH-*`, `CS-*`, `GR-*`, `PI-*`, `QP-*`, `SD-*`, `UM-*`)

| ID | Claim (with task / class / cost for bounds) | Status | Evidence | What would defeat or supersede it |
| --- | --- | --- | --- | --- |
| CH-01 <a id="ch-01"></a> | Opening pink-squares word revision (`"glowed"` revised to `"haloed"` upon re-inspecting rim brightness, strictly lexical revision rather than bodily recoil per `AB-PHEN-01`, with `LEAN4_CHECKED` formal two-look `DER-9167` junction prerequisite: *task:* classify cross-look occupant `Touch` across `{pathFill, freshFill}` on fixed `("glowed", "haloed", true)`; *classes:* uncarried local-reading classifiers vs `Prod.snd` reading a stipulated `1`-bit carried `Touch` input; *score:* balanced pair accuracy `1/2` vs `1`, `U x Bool` trace-invariant, while generating that `Touch` bit from an independently recorded cross-look event against a separately established target remains open as `EMPIRICAL_HYPOTHESIS` / Phase 2) and prospective randomized second-rim, caption, and live-access vs occluded-replay human discrimination protocol (`C-RIM-FRESH`) without postselection on the initial word (`IssuedSchedule`-bound synthetic custody & regressions `R1`–`R7` enforce row-bound `schedule_digest` recomputation, non-empty row-derived rim/word conditions, full anchor metadata digest recomputation, valid `cannotTell` retained in the scheduled denominator, singleton `n = 1` covariance rejection, and `>= 2`-condition cell occupancy; independently hardware/clock-anchored live schedule issuance and human trials remain open). | EMPIRICAL_HYPOTHESIS | [`paper.md`](paper.md) §§1, 5.2; [`lean4/ContinuingCorrectionJunction.lean`](lean4/ContinuingCorrectionJunction.lean) (`look1_to_look2_junction_inherits_obstruction_on_fixed_verdict`, `two_look_junction_uncurried_half_score_vs_carried_locus`, `rim_live_access_vs_occluded_replay_and_motor_recoil_separation`); [`code/python/continuing_correction_audit.py`](code/python/continuing_correction_audit.py); [`docs/continuing_correction_and_junction.md`](docs/continuing_correction_and_junction.md); [`docs/unified_experiment_protocol.md`](docs/unified_experiment_protocol.md) §5.1; [`docs/preregistered_tabletop_execution_guide.md`](docs/preregistered_tabletop_execution_guide.md); [`code/python/preregistered_tabletop_harness.py`](code/python/preregistered_tabletop_harness.py); [`lean4/PreregisteredTabletopSeal.lean`](lean4/PreregisteredTabletopSeal.lean); [`evidence/preregistered_tabletop_harness_receipt.json`](evidence/preregistered_tabletop_harness_receipt.json); [`sources/chalmers_v1/paper_v1.md`](sources/chalmers_v1/paper_v1.md) §§1, 6 | Performed randomized human trials showing zero sensitivity of word revision to live rim access vs occluded caption replay, a local-reading classifier exceeding `1/2` across `{pathFill, freshFill}` without carried locus state, treating the stipulated `Prod.snd` `Touch` bit as already generated from an independent cross-look event, postselection on the initial word or `cannotTell` slots, empty or mutated schedule rows, mutated anchor metadata, or misconstruing word withdrawal as motor retreat. |
| CH-02 <a id="ch-02"></a> | Three-qubit chain `A-B-C` proper-time carrier minima under static Schwarzschild lapse ratio `2/3` (`r_in = 4L/3`, `r_out = 16L/7`, invariant across static `t` and rescaled `u = (r/L)t`): (*task:* zero-error recovery of `s XOR q` across all `4` fair `(s, q)` pairs; *class:* subsets `M` of `{A, B, C}` accessed via `X`/`Z` CNOT ports or reduced states; *cost:* register count) has exact minima `(1, 3, 1)` at readout `tau in {2, 4, 12}` and `(2, 3, 3)` across intervening cuts, while a `2`-bit-per-site classical model matches all `3,584` `X/Z` probe distributions. | EXACT_PY_CHECKED | [`code/python/correction_carriers.py`](code/python/correction_carriers.py); [`code/python/classical_control.py`](code/python/classical_control.py); [`docs/correction_carriers.md`](docs/correction_carriers.md); [`evidence/unified_ghz_bell_probe_receipt.json`](evidence/unified_ghz_bell_probe_receipt.json) | A smaller subset achieving advantage at `tau in {2, 4, 12}`, a chart discrepancy between `t` and `u`, or a mismatch among the `3,584` `X/Z` stabilizer distributions. |
| CH-03 <a id="ch-03"></a> | Hidden-cut clock decoding between `tau = 5` (`X_B`) and `tau = 7` (`Z_B`): (*task:* single-trial `s XOR q` recovery across equiprobable cuts and fair `(s, q)`; *classes:* cut-blind `X/Z` port mixtures, cut-blind joint quantum POVMs, and cut-informed basis selection; *score:* win probability) obeys `3/4 < (2 + sqrt(2))/4 < 1` (attained at `(2 + sqrt(2))/4` on each cut by Breidbart `(X_B + Z_B)/sqrt(2)`), while the clock cut carries zero bias/mutual information about `s` (`AB-WAVE2-03`). | LEAN4_CHECKED | [`lean4/GhzBellSeparation.lean`](lean4/GhzBellSeparation.lean) (`hidden_cut_clock_hierarchy`, `clock_carries_zero_cue_bias`); [`code/python/unified_ghz_bell_probe.py`](code/python/unified_ghz_bell_probe.py); [`evidence/unified_lean4_receipt.json`](evidence/unified_lean4_receipt.json) | A cut-blind `X/Z` mixture exceeding `3/4`, a cut-blind POVM exceeding `(2 + sqrt(2))/4`, or nonzero cue bias from the cut label alone. |
| CH-04 <a id="ch-04"></a> | Closing the `3,584`-distribution stabilizer gap on companion arm `C-CHAIN-GHZ` at `tau = 4` (`GHZ_s`) by adding one diagonal axis `D = (Z - X)/sqrt(2)` at `A`: (*task:* satisfy the `4` `s`-indexed GHZ parity equations across uniform `(x, y)` on all issued slots; *class:* noncommunicating local classical mixtures over all `32` strategies under spacelike local readouts; *score:* win probability) enforces `P_L <= 3/4` vs ideal unit-efficiency (`eta = 1`) quantum benchmark `P_Q(eta = 1) = (5 + sqrt(2))/8 ≈ 0.801777`, whereas under independent outcome-independent three-site detection at `eta = 9/10` with the specified bit-`0` fallback all-issued win rate drops to `483/800 + (1539/16000)*sqrt(2) ≈ 0.739780 < 3/4` for either `s` (all-issued violation on `eta in [0, 1]` holds iff `eta^2*(1 + eta)^2 > 2*(4 - 3*eta)^2`, starting above `eta_* = [sqrt(19 + 22*sqrt(2)) - (1 + 3*sqrt(2))]/2 ≈ 0.918196` / `~91.82%`; `AB-WAVE2-09`); meanwhile a strict two-hop sequential probe `A -> B -> C` where Charlie receives strictly `1`-bit `m_BC` (`c = lam3` on `m_BC = 0`, zero `x` or `y` access) reaches `P_seq = 1` and matches all `32` Born cells on fixed or source-stamped `s` yet is capped at `6/8 = 3/4` across all `16,384` `s`-blind sequential strategies when fair `s` goes strictly to `O` (`AB-WAVE2-08`, `3/4` when blocked), unconditioned `s`-mixing drops fixed-`s` scoring to `(10 + sqrt(2))/16 < 3/4`, and setting `(Z_A, Z_B, X_C)` at `tau = 4` erases `s` from outcomes and post-measurement states (`1/2` downstream ceiling, separating `C-CHAIN-GHZ` from `C-CHAIN-CUT`). | LEAN4_CHECKED | [`lean4/GhzBellSeparation.lean`](lean4/GhzBellSeparation.lean) (`weighted_convex_ghz_bound`, `ghz_quantum_exceeds_local_bound`, `ghz_deterministic_zero_fallback_loss_reversal_and_threshold`, `ghz_asymmetric_zero_fallback_closed_form_and_cue_invariance`, `strict_two_hop_probe_wins_all_four`, `s_blind_two_hop_probe_bounded_by_three_quarters`, `blocked_two_hop_probe_reduces_to_local_bound`, `ghz_zzx_setting_erases_cue_sign`, `ghz_cue_branch_parity_and_dephasing_control`); [`code/python/unified_ghz_bell_probe.py`](code/python/unified_ghz_bell_probe.py) | Quoting `(5 + sqrt(2))/8` without scoping `eta = 1` or ignoring `0.739780 < 3/4` at `eta = 9/10` (`AB-WAVE2-09`), a setting-independent spacelike local strategy or `s`-blind sequential strategy exceeding `3/4`, giving Charlie direct `y` access in the blocked control, or claiming one `tau = 4` `(Z,Z,X)`-measured copy feeds `tau in {5, 7}` recovery. |
| CH-05 <a id="ch-05"></a> | Five-spin Ising ring graph state `rho` vs marginal-product retraction `Pi(rho) = I_32/32`: identical `I_4/4` on all `10` two-spin marginals, `-1` vs `0` on all `5` three-spin `K_j = Z_{j-1} X_j Z_{j+1}`, additive vertex-gauge residual `>= 1` (*task:* cancel `(-1)^5` around the `5`-cycle; *class:* vertex potentials in `R^5`; *cost:* mean absolute residual), and product-state bound `1 <= d + d^3` (`r^3 + r = 1`, `r ≈ 0.682328`; *task:* match `15` `X_j, Z_j, K_j` expectations; *class:* factorized `5`-spin product states; *cost:* max expectation error `d`). | EXACT_PY_CHECKED | [`code/python/verify_paper.py`](code/python/verify_paper.py); [`sources/chalmers_v1/paper_v1.md`](sources/chalmers_v1/paper_v1.md) §3; [`docs/unified_experiment_protocol.md`](docs/unified_experiment_protocol.md) §3.4 | A factorized `5`-spin product state achieving max error `< r` across the `15` observables, or conflating factorized product states with convex mixtures. |
| CH-06 <a id="ch-06"></a> | Held-branch two-mass Newtonian QGEM correlation rate `nu_e = abs(E_00 - E_01 - E_10 + E_11)/(2 hbar) = G m_A m_B a^2 / [hbar d(d^2 - a^2)]`: equals `1/24` at `a = 1, d = 3, G m_A m_B / hbar = 1`, reaching concurrence `C = 1` and trace-norm defect `D_e = 3/2` at `t = 12 pi`, with dynamical lower window `D_e(t) >= nu_e t - 24 g^2 t^2` (`D(2.50 s) >= 0.00913` in the held-branch review model). | BENCHMARK | [`code/python/verify_paper.py`](code/python/verify_paper.py); [`sources/chalmers_v1/three_family_section_skeleton.md`](sources/chalmers_v1/three_family_section_skeleton.md) §I; [`reviews/README.md`](reviews/README.md) | Arithmetic failure in `verify_paper.py`, or inferring graviton mediation without an explicit mediator model and competing-force exclusion. |
| CH-07 <a id="ch-07"></a> | Entangled clock reunion (`1/2 -> 1` with partner's route bit) and phase-reference-free three-lab clock triangle `H_0 = (0,0,0)` vs `H_pi = (0,0,pi)` (realizable gravitationally or via a `sqrt(3)c/2` flat detour at `C`): (*task:* equal-prior discrimination of `H_0` vs `H_pi`; *class:* local number-conserving POVMs + classical pooling; *score:* success probability) has `1`-lab marginal `I_4/4`, `2`-lab ceiling `1/2`, `1`-copy `3`-lab Helstrom optimum `5/8`, and `2`-copy `12`-qubit Helstrom optimum `(9 + 3*sqrt(2))/16` across all `19` joint number sectors via `D_A = diag(1, i)`. | EXACT_PY_CHECKED | [`code/python/verify_paper.py`](code/python/verify_paper.py); [`code/python/unified_ghz_bell_probe.py`](code/python/unified_ghz_bell_probe.py); [`evidence/unified_ghz_bell_probe_receipt.json`](evidence/unified_ghz_bell_probe_receipt.json) | A `2`-lab local number-conserving protocol exceeding `1/2`, a `1`-copy protocol exceeding `5/8`, or a `2`-copy protocol exceeding `(9 + 3*sqrt(2))/16`. |
| CH-08 <a id="ch-08"></a> | Pointwise pullback `U x_X V` (`Proposition 1`): at inhabited conscious realization `(u, v_1)` (`r(u) = s(v_1)`, `v_1 not in V_0`, `AB-MINED-02`), no compatible null lift exists over `u` iff `r(u) not in s(V_0)`; globally across `W`, `Q(Z_0) intersect Q(Z_1) = empty` iff `E` factors through a binary indicator on `im(Q)` (constructive `Bool` extractor on `Fin n` without `Classical.choice`). | LEAN4_CHECKED | [`lean4/UnifiedPullbackObstruction.lean`](lean4/UnifiedPullbackObstruction.lean) (`no_compatible_null_lift_iff_not_in_image`, `finite_inhabited_pullback_coexistence_and_exclusion`, `fiber_disjoint_iff_bool_extractor`) | A null lift in `U x_X V` when `r(u) not in s(V_0)`, or conflating uniform consciousness subtraction with Chalmers's single-history existential target (`AB-PHEN-02`). |
| CH-09 <a id="ch-09"></a> | Strict Mirroring (`SM`: `v(p) < v(q) => phi(p) <_Q phi(q)`) vs Weak Monotonicity (`WM`) on ordered rating pairs into `Q_bot`: `SM` excludes `phi(O) = bot` (`4/64` lifts on `3` trials into `4` levels, all non-`bot`), `WM` admits constant `bot` (`20/64`), and `presence_premise_boundary_separation` separates physical rating inequality and duplicated assertions from `PresenceBridge` (`AB-PHEN-04`). | LEAN4_CHECKED | [`lean4/UnifiedPullbackObstruction.lean`](lean4/UnifiedPullbackObstruction.lean) (`strict_mirroring_excludes_bot`, `finite_weak_monotonicity_collapse_witness`, `presence_premise_boundary_separation`); [`code/python/self_awareness_revision_audit.py`](code/python/self_awareness_revision_audit.py) | Assigning `phi(O) = bot` under `SM` with `v(c) < v(O)`, or treating duplicate `D`'s spoken token as a non-circular derivation of `P_D`. |
| CH-10 <a id="ch-10"></a> | `Proposition 2` dark-copy product extension `U x {0, 1}`: lifting interventions by `(u, e) -> (T(u), e)` and factoring physical readouts through `U` preserves outcome-trace distributions identically across `e = 0` and `e = 1` for all finite single-step and adaptive stochastic/deterministic protocols (`32/32` checked in Python), extended in Lean to weighted transition kernels on `EnactedCarrierPi x Bool` (`PiFactors K <-> PiFullTraceInvariant K` for ordered branch lists, the weighted-kernel result for PR #517 Gap 3 across multi-step adaptive branch weights, `S_3` regauge updates, and Mind locus-write steps). | LEAN4_CHECKED | [`lean4/UnifiedPullbackObstruction.lean`](lean4/UnifiedPullbackObstruction.lean) (`dark_copy_preserves_all_protocol_distributions`, `dark_copy_deterministic_trace_invariant`); [`lean4/ManyShadowsUnifiedCarrier.lean`](lean4/ManyShadowsUnifiedCarrier.lean) (`pi_kraus_product_lift_preserves_all_branch_weights`, `pi_kraus_factors_iff_full_selective_trace_invariant`, `pi_kraus_example_factors_and_leak_controls`); [`code/python/self_awareness_revision_audit.py`](code/python/self_awareness_revision_audit.py); [`code/python/many_shadows_unified_carrier.py`](code/python/many_shadows_unified_carrier.py) | Claiming that GHZ nonlocality, loop holonomy, physical re-probing, or `EnactedCarrierPi`-factoring weighted kernels refute `U x {0, 1}` without an added constitutive bridge (`AB-PHEN-03`). |
| CH-11 <a id="ch-11"></a> | Constitutive shared-stalk coupling conjecture (`r(u) = 1_X not in s(V_0) = {0_X}` on embodied edge-fit correction `omega_1`): whether shared-stalk presentation or `SM` constrains metaphysically possible histories against `Proposition 2`'s `(u, 0)` copy remains open. | OPEN_BRIDGE | [`paper.md`](paper.md) §§5.1–5.3; [`lean4/Prop2DarkCopyResolution.lean`](lean4/Prop2DarkCopyResolution.lean); [`docs/prop2_dark_copy_resolution.md`](docs/prop2_dark_copy_resolution.md); [`sources/chalmers_v1/paper_v1.md`](sources/chalmers_v1/paper_v1.md) §§6–8; [`sources/chalmers_v1/chalmers_no_zombie.md`](sources/chalmers_v1/chalmers_no_zombie.md) §3 | Either a non-question-begging modal bridge excluding `(u, 0)` or a coherent metaphysical model realizing `omega_1` with `v_0 in V_0`. |
| CH-12 <a id="ch-12"></a> | Fork A/B/C Pairwise Exclusivity, Three-Way Exhaustion, and four-gate constitutive verdict on `Chalmers.Core.EnactedCarrierPi`: `qualia_three_way_pairwise_exclusive` establishes mutual exclusion among `HasForkAOnPi E`, `HasForkBOnPi E`, and `ReflectiveBivalence E` (`HasForkAOnPi` without `E.present` self-reference; `HasForkBOnPi` bound directly to `E.carrier`/`E.present` with `¬ ReflectiveBivalence E` as a separate supplied conjunct), and every certified `QualiaVerdictCertificate E` yields `HasForkAOnPi E v HasForkBOnPi E v (ReflectiveBivalence E ^ ClosedFiberView E)` (`qualia_three_way_exhaustion_and_conditional_independence_on_pi`, tested across `fork_a_lit_extension_and_regressions`, `fork_b_quiddity_witness_and_constant_carrier_rejection`, and `rigid_reset_bundle_satisfies_strong_block_with_product_section`). Fork A establishes `N >= 1` minimum step count and `NoticingSync <-> CrossFiberNoticingTerm` along `N`-step gradual replacement (*task:* synchronize noticing with endpoint-flipping replacement chain on fixed enacted `base`; *class:* noticing maps `EnactedCarrierPi x Bool -> Bool` and step indices `N`; *score:* cross-fiber inequality / minimum steps `N >= 1`), separating `forkAPassingCandidate` from single-gate mutants (`fork_a_four_gate_characterization`). Fork B records forward non-projectability (`non_projectable_intrinsic_step_breaks_physical_determinism_or_signals`) alongside mismatched supplied `stepU` without nondeterminism (`wrong_supplied_stepU_breaks_stepProjectable_without_nondeterminism`), twisted deck inversion (`twisted_non_product_bundle_admits_deck_inversion`, `AB-PHEN-17`), `StrongBlock <-> TrivialVertical /\ QuiddityCoupled`, closed section restriction `Iso (sectionSubtype sec) U` vs off-section stalks (`rigid_deterministic_lift_isomorphic_to_quotient_or_has_dead_states`, `AB-PHEN-18`), and exact per-fiber `FiniteFiberBivalence` vs coarse cross-base presence (`flat_true_tidal_false_not_fiber_bivalent`, `1,554` exact `FiniteCarrierBase` models in Python with `0` pairwise overlaps) — leaving metaphysical selection among Forks A, B, and C strictly `OPEN_BRIDGE` ([`CH-11`](#ch-11), [`UM-07`](#um-07), [`SD-08A`](#sd-08a)). | LEAN4_CHECKED | [`lean4/QualiaThreeWayVerdict.lean`](lean4/QualiaThreeWayVerdict.lean) (`qualia_three_way_pairwise_exclusive`, `qualia_three_way_exhaustion_and_conditional_independence_on_pi`, `fork_a_lit_extension_and_regressions`, `fork_b_quiddity_witness_and_constant_carrier_rejection`, `flat_true_tidal_false_not_fiber_bivalent`, `rigid_reset_bundle_satisfies_strong_block_with_product_section`, `wrong_supplied_stepU_breaks_stepProjectable_without_nondeterminism`, `publicly_grounded_bridge_cannot_separate_dark_twin`, `no_zero_step_replacement_chain`, `noticing_sync_iff_cross_fiber_term`, `gradual_replacement_fading_qualia_requires_noticing_bridge_term`, `fork_a_four_gate_characterization`, `twisted_non_product_bundle_admits_deck_inversion`, `russellian_intrinsic_monism_blocks_product_typing_iff_quiddity_coupled`, `rigid_deterministic_lift_isomorphic_to_quotient_or_has_dead_states`); [`code/python/qualia_three_way_verdict_audit.py`](code/python/qualia_three_way_verdict_audit.py); [`docs/qualia_three_way_verdict.md`](docs/qualia_three_way_verdict.md); [`evidence/qualia_three_way_verdict_receipt.json`](evidence/qualia_three_way_verdict_receipt.json) | Claiming metaphysical choice among Forks A, B, and C is resolved without added `Terms`, feeding `E.present` back into Fork A bridge antecedents, dropping `¬ ReflectiveBivalence E` from `HasForkBOnPi`, conflating coarse cross-base `true`/`false` presence with `FiniteFiberBivalence`, conflating wrong supplied `stepU` with same-fiber nondeterminism, ignoring `AB-PHEN-17` or `AB-PHEN-18`, or promoting `darkOnlyExtension` / `constantCarrierDarkExtension` to bivalence. |
| CS-01 <a id="cs-01"></a> | Computation second-end erasure equivalence, program-grammar vs. run-charge `Terms` independence, and shared-first-end Fano target separation: (a) for any `DeclaredCalculus` and polynomial `Pairing`, `PEqualsNP` holds iff erasing a polynomially bounded second end from any polynomially checkable binary relation leaves a relation decidable in polynomial cost (`p_equals_np_iff_second_end_erasure`, zero axioms `[]`); (b) under shared `BitWord` carrier, shared `tpair`, and identical exact output-length run charge `cost p w = (eval p w).length` instantiating all four calculus/pairing structures, `fnModel` makes both `InP` and `InNP` constructively equivalent (`0` `Classical.choice`) to `Nonempty (DecidablePred L)` (`PEqualsNP` holds, `L_diag in InP fnModel`) whereas `bqModel diagOracle` places same-length witness language `L_diag` in `InNP` (`1` query, output-length charge `<= 1`) yet outside `InP` (*task:* decide `L_diag` from first end `x` alone at diagonal length `n = diagInputLen(p)`; *class:* all adaptive `BoundedQueryProg` programs of query budget `q = queryBudget(p) < 2^n`; *score:* zero-error decision on `diagInput(p)` under exact output-length charge, defeated on every `p`), separating admitted program grammar from run charge while keeping mainline `OWE-51` (`StandardP` vs `StandardNP`, alongside discharged `OWE-54` and `OWE-62`) explicitly `OPEN`; and (c) on `SharedFirstEndOcc = {o0, o1}` (`occFst o0 = occFst o1`, `occSnd o0 != occSnd o1`, involution `occSwap`), lift-existence holds and is preserved under `occSwap` (Fano Target 1), `2` deterministic sections exist, and `0/2` commute with `occSwap` (*task:* select one witnessed occurrence from first end `()` alone; *class:* deterministic sections `Unit -> SharedFirstEndOcc`; *score:* `occSwap`-equivariant section count `0`, Fano Target 2, instantiating `Chalmers.Core.LocalGlobalObstructionSchema`). | LEAN4_CHECKED | [`lean4/WitnessedSecondEndErasure.lean`](lean4/WitnessedSecondEndErasure.lean) (`p_equals_np_iff_second_end_erasure`, `fnModel_inP_and_inNP_iff_nonempty_decidablePred`, `boundedQuery_outputLength_inNP_not_inP`, `shared_first_end_section_exists_no_swap_equivariant_section`, `second_end_erasure_instantiates_core_obstruction_schema`); [`code/python/witnessed_second_end_audit.py`](code/python/witnessed_second_end_audit.py); [`docs/witnessed_second_end_computation_shadow.md`](docs/witnessed_second_end_computation_shadow.md); [`evidence/witnessed_second_end_audit_receipt.json`](evidence/witnessed_second_end_audit_receipt.json) | Any axiom dependency on `p_equals_np_iff_second_end_erasure`, any `Classical.choice` dependency in `WitnessedSecondEndErasure.lean`, claiming output-length run charge alone determines `PEqualsNP` independent of program grammar, conflating Fano Target 1 lift preservation with Target 2 equivariant section existence, or claiming bounded-query separation resolves `OWE-51` on clocked Turing machines. |
| GR-01 <a id="gr-01"></a> | Mainline `ReportDescent` (`DER-13002`), `SequentialRetention`, `SideRecordMinimum` (*task:* exact recovery of `s` on `X` given summary `C`; *class:* deterministic `b`-bit side encoders; *cost:* worst-case bit width `b >= ceil(log2(maxMult))`), `ResidueRefinement` (`DER-15020..15022`), `EngineObstructionGate` (`DER-15050` lex-first `MinResidue`), and `ChshRepairFloor` (`DER-200`, `TV >= (abs(S) - 2)/8`) reused with committed mainline receipts. | REUSED | [`ReportDescent.lean`](../../lean4/Reasoning/ReportDescent.lean); [`EngineObstructionGate.lean`](../../lean4/WitnessedDifference/EngineObstructionGate.lean); [`ChshRepairFloor.lean`](../../lean4/WitnessedDifference/ChshRepairFloor.lean); [`code/rust/README.md`](code/rust/README.md); [`sources/gerunds_reunion_astra/paper_claim_ledger.md`](sources/gerunds_reunion_astra/paper_claim_ledger.md) (`#gr-rd`, `#gr-side`, `#gr-n3-cont`, `#gr-n4-gate`) | A deterministic decoder separating a colliding report fiber without added side input, or a local model violating `TV >= (abs(S) - 2)/8`. |
| GR-02 <a id="gr-02"></a> | Mainline legwise passage-clock calibration (`DER-16570`, `OWE-11003`): positive rational tick weights match independent clock increments along every `Forward` itinerary iff they match on each single forward leg (`calibrated_iff_forward_elapsed`); fixed twin signal pairs `[(5,5),(5,5)]` and `[(2,8),(8,2)]` yield `(10, 4)`, `(10, 10)`, and `(10, 16)` under balanced-leg combinators vs `(10, 8)` under Lorentzian product `u*v`, with static/moving Schwarzschild legs checked in `twin_supplied_rate`. | REUSED | [`EncounterClocks.lean`](../../lean4/Reasoning/EncounterClocks.lean); [`encounter_and_replay/README.md`](../../dag/derivations/integration/encounter_and_replay/README.md); [`sources/gerunds_reunion_astra/docs/tally_and_experience.md`](sources/gerunds_reunion_astra/docs/tally_and_experience.md) | Claiming bare signal counts force `(10, 8)` without supplying the quadratic Lorentzian leg rule, or treating `.bwd` edge negation as physical return travel. |
| GR-03 <a id="gr-03"></a> | Mainline sealed self-report testimony (`DER-16571`, `OWE-11004`): sealing `A`'s uncertainty answer prior to post-trial review and confirming speaker, event, and readback (`account_controls`); pretrial pulse `S` resolves delivery (`adding_pulse_identifies_delivery`), every predetermined proxy on `(F, S)` fails on at least one of the `4` histories (`proxy_disagrees`), and appending `A`'s confirmed answer recovers all `4` rows (`sharing_answer_recovers`). | REUSED | [`EncounterTestimony.lean`](../../lean4/Reasoning/EncounterTestimony.lean); [`encounter_and_replay/README.md`](../../dag/derivations/integration/encounter_and_replay/README.md); [`sources/gerunds_reunion_astra/docs/tally_and_experience.md`](sources/gerunds_reunion_astra/docs/tally_and_experience.md) | Treating an operational delivery or ambiguity flag computed from `(F, S)` as equivalent to `A`'s confirmed sealed self-report. |
| GR-04 <a id="gr-04"></a> | Stationary Schwarzschild camera and hover benchmarks (`Case V`: `R = 175,320`, `40` Julian yr in `2` hr, `97.4 min` frame spacing; `Case H`: `R = 20`, `40` hr, `2/3 s` spacing; `B1`: `5/6` clock ratio, `540 nm -> 648 nm`), exposure/shutter collisions, and static-hover radial gap bound (*task:* realize stationary `R > 1`; *class:* static radial segments with `a(ell) <= a_max`; *cost:* proper radial slice distance `D_1 >= c^2 ln(R)/a_max`). | BENCHMARK | [`sources/gerunds_reunion_astra/paper.md`](sources/gerunds_reunion_astra/paper.md) §2; [`sources/gerunds_reunion_astra/code/python/replay.py`](sources/gerunds_reunion_astra/code/python/replay.py); [`sources/gerunds_reunion_astra/paper_claim_ledger.md`](sources/gerunds_reunion_astra/paper_claim_ledger.md) (`#gr-v`, `#gr-h`, `#gr-hover`, `#gr-lab-b1`) | Applying static radial hover bounds to moving/geodesic worldlines, or mixing Case V and Case H numbers. |
| GR-05 <a id="gr-05"></a> | Case M spacelike coordination (`T06` rational slice `S = 14/5` on `Phi^+` with `B_{0,1} = (3Z +- 4X)/5`): scores `17/20 = 68/80` across all issued slots (`197 s` and `205 s` bilateral margins) against local classical ceiling `3/4 = 60/80` (*task:* win `a XOR b = x*y` on uniform settings across all scheduled slots; *class:* noncommunicating local strategies; *score:* win rate), with `l1 >= 4/5`, `TV >= 1/10`, `negMass >= 1/5`, and postselection control `S_post = 4` vs `S_all = 3/2`. | EXACT_PY_CHECKED | [`sources/gerunds_reunion_astra/lean4/T06Verified.lean`](sources/gerunds_reunion_astra/lean4/T06Verified.lean); [`sources/gerunds_reunion_astra/lean4/EncounterPayoff.lean`](sources/gerunds_reunion_astra/lean4/EncounterPayoff.lean); [`sources/gerunds_reunion_astra/code/python/replay.py`](sources/gerunds_reunion_astra/code/python/replay.py) | Postselecting away refusals/no-clicks (`AB-PHYS-09`), violating spacelike input isolation, or claiming `17/20` equals `cos^2(pi/8)`. |
| GR-06 <a id="gr-06"></a> | Living Decision cutoff inference, accelerometer separation, and minimax floors (`100, 200, 400 r_s`): clock-zero offset `delta in {0, 1}` requires `1` retained pretrial bit (`2` pulses for affine rate `805/807`); accelerometer error `<= 0.18 m/s^2` around `0.56 m/s^2` separates Schwarzschild `0.3757 m/s^2` from common-boost flat mimics `>= 0.7518 m/s^2` (*task:* match reciprocal `C-L` clock transfers; *class:* common-boost flat triples; *cost:* crew acceleration); uncalibrated binary-qubit POVM minimax floors (*task:* maximize worst-branch issued-trial win rate; *class:* crew qubit POVMs `(I +- M)/2`; *score:* worst-case win probability) equal `11/16`, `13/18`, `203/288` (4-map cue-specific), and `23/32` (pre-cue common-offset), plus lamp/reserve consent controls (`6` vs `3`). | EXACT_PY_CHECKED | [`code/python/unified_ghz_bell_probe.py`](code/python/unified_ghz_bell_probe.py); [`sources/gerunds_reunion_astra/code/python/replay.py`](sources/gerunds_reunion_astra/code/python/replay.py); [`code/rust/README.md`](code/rust/README.md) | Applying `23/32` to cue-dependent branch selection (`83/160`), omitting accelerometer calibration against Rindler mimics, or conflating understanding with consent. |
| GR-07 <a id="gr-07"></a> | Eight-packet `(p, g, c)` reset retention (`L7`) and conditional decision law (`P1/L4`): (*task:* deterministic zero-error recovery of `p XOR g XOR c` under reset menu `M` without fresh queries; *class:* deterministic finite summaries `Packet8 -> Sigma` commuting with `M`; *cost:* state count `abs(Sigma)`) requires `2`, `4`, and `8` states (`1, 2, 3` bits) for `empty`, `{p:=0}*`, and `{p:=0, g:=0, c:=0}*`; conditional choice law gives `(1 + v*C)/2 = 43/50` at `v = 9/10, C = 4/5` and `1/2` at `v = 0` or across all `48` missing-bit policies. | LEAN4_CHECKED | [`lean4/ReflectiveRevisionBoundary.lean`](lean4/ReflectiveRevisionBoundary.lean) (`no_bool_summary_suffices_for_reset`, `two_bit_summary_retains_reset_prep`, `retention_signature_counts_2_4_8`); [`code/python/self_awareness_revision_audit.py`](code/python/self_awareness_revision_audit.py) | A `1`-bit summary surviving `p := 0` without fresh queries, or violating conditional independence `D perp K` (`AB-PHYS-12`). |
| GR-08 <a id="gr-08"></a> | Prospective human and apparatus protocols `L1`–`L8`, `P1`, and `S1` (colour translation vs appearance match, active vs yoked replay, counterbalanced posture without gravitational-qualia inflation `AB-PHYS-06`, pre-readout dyadic forecasts, reciprocity channels, ledger restoration, human retention, held-out transfer, optical-clock pre-calibration, and remote-worldline extension; `IssuedSchedule`-bound synthetic custody & regressions `R1`–`R7` enforce row-bound `schedule_digest` recomputation, non-empty row-derived arm conditions, full anchor metadata digest recomputation, valid `cannotTell` retention in the scheduled denominator, `SD-04B` replay-trace presence, singleton `n = 1` covariance rejection, and `>= 2`-condition cell occupancy, while independently hardware/clock-anchored live schedule issuance and live trials remain open). | EMPIRICAL_HYPOTHESIS | [`docs/unified_experiment_protocol.md`](docs/unified_experiment_protocol.md) §4.2; [`docs/preregistered_tabletop_execution_guide.md`](docs/preregistered_tabletop_execution_guide.md); [`code/python/preregistered_tabletop_harness.py`](code/python/preregistered_tabletop_harness.py); [`lean4/PreregisteredTabletopSeal.lean`](lean4/PreregisteredTabletopSeal.lean); [`evidence/preregistered_tabletop_harness_receipt.json`](evidence/preregistered_tabletop_harness_receipt.json); [`sources/gerunds_reunion_astra/docs/laboratory_and_space_tests.md`](sources/gerunds_reunion_astra/docs/laboratory_and_space_tests.md); [`sources/gerunds_reunion_astra/paper_claim_ledger.md`](sources/gerunds_reunion_astra/paper_claim_ledger.md) (`#gr-lab-l1`..`#gr-lab-s1`) | Reporting unperformed human/flight protocols or synthetic `IssuedSchedule` fixtures as completed observations, cloning or emptying schedule rows, mutating commitment anchor metadata, dropping `cannotTell` rows, admitting singleton `n = 1` covariance or `1`-condition report cells, or treating tabletop phase shifters as gravity sensors (`AB-WAVE2-05`). |
| GR-09 <a id="gr-09"></a> | Byte-preserved Reunion archive custody (`96` ledger rows and `20` evidence-bound files verified offline with historical Git blob check), `GR-FOIL` assistant-proposal quarantine (`G02/G03`, `G06`, `T10` not attributed to Jeremy), and legacy `.ps1` defect quarantine (`GR-DEF1..6`). | EXACT_PY_CHECKED | [`sources/gerunds_reunion_astra/tools/check_paper.py`](sources/gerunds_reunion_astra/tools/check_paper.py); [`code/python/check_unified_package.py`](code/python/check_unified_package.py); [`sources/gerunds_reunion_astra/paper_claim_ledger.md`](sources/gerunds_reunion_astra/paper_claim_ledger.md) (`#gr-foil`, `#gr-def1`..`#gr-def6`) | Any byte/SHA-256 drift in `sources/gerunds_reunion_astra/**`, attributing `GR-FOIL` conjectures to Jeremy, or citing `$g06FoilBitDecodes` as positive evidence (`AB-WAVE2-06`). |
| QP-01 <a id="qp-01"></a> | Equatorial circular Schwarzschild geodesic spin clocks at `r_A = 16m, r_B = 8m > r_ISCO = 6m` referenced to polar beacon `O` at `r_0 = 10^5 m`: exact algebraic differential rate ordering `G = (sqrt(13/16) - sqrt(5/8))/sqrt(49999/50000) > G_N > F = sqrt(13/14) - sqrt(5/6)` certified via disjoint rational square enclosures at `10^-10` precision (`AB-PHYS-05`). | EXACT_PY_CHECKED | [`code/python/unified_ghz_bell_probe.py`](code/python/unified_ghz_bell_probe.py); [`evidence/unified_ghz_bell_probe_receipt.json`](evidence/unified_ghz_bell_probe_receipt.json); [`sources/qualia_qm_gr_probe/task2_answer.md`](sources/qualia_qm_gr_probe/task2_answer.md) | Mixing static-hover lapse `sqrt(1 - 2m/r)` with geodesic `sqrt(1 - 3m/r)`, placing massive clocks at `r <= 6m`, or overlap of the rational enclosures. |
| QP-02 <a id="qp-02"></a> | Main end-to-end active push-pull colour-pad model (`M-ORB-PAD` / `L9`): four-case counterphase matched-movie prediction across randomized `(h, b, d) in {-1, +1}^3` (*task:* predict `sgn(c(+1) - c(0)) = b` before a fresh positive push across all `8` equiprobable encounters; *classes:* movement-only `d` predictors, passive five-frame predictors, and joint `d * sgn(c_2 - c_1)` predictors; *score:* accuracy) caps movement-only at `1/2` (`4/8`, closing the `b = d` eyes-closed shortcut `AB-PHYS-14`) and frames-only at `1/2` (`4/8`) while joint prediction achieves `1` (`8/8`, invariant across all gravitational phases `delta`); under archived independent local fair missed-click fallback with **outcome-independent detector losses** (`E_rec = E[I_A I_B K_A K_B given x, y] = eta_A * eta_B * E_ideal`, vs `I_i = 1[K_i = +1]` countermodel where independent `1/2` click rates on `E_ideal = 0` give `E_rec = 1/4`, `AB-PHYS-15`, and avoiding `+2*(1 - eta)^2*W = 6627/390625` flat-clock offset of `+1` fallback at `eta = 9/10`), conditionally independent local report errors (`Cov = 0`, vs shared-sign countermodel `r_i = Z*ell_i*k_i` where `p_i = 0` yet `M_xy = E_xy`, `AB-PHYS-13`), and Markovian ballot transfer, independent switches conceal the correlation on the raw ballot (`P(D = SAME given x, y, delta) = 51/100` at every phase) while ledger-joined `C_D(eta_A, eta_B) = eta_A*eta_B * 2*sqrt(2)*W*V*cos(delta - delta_*)` (`2.351246` at `eta = 1`, `1.904509` at `eta = 9/10`) exceeds the **general Bell-local ceiling** `2*abs(W) = 26508/15625 = 1.696512` (*task:* maximize `abs(C_D)` under independent switches and the calibrated channel; *class:* all setting-independent local shared-randomness spin models; *score:* `abs(C_D) <= 2*abs(W)`), the **specific noisy equatorial rotor** `2*W*V = 649446/390625 ≈ 1.662582`, and `0` on flat clock `F` and single-role pad ablations. | LEAN4_CHECKED | [`lean4/ReflectiveRevisionBoundary.lean`](lean4/ReflectiveRevisionBoundary.lean) (`four_case_matched_movie_separates_joint_from_motor_and_frames`, `raw_ballot_same_51_100_hides_phase`); [`lean4/GhzBellSeparation.lean`](lean4/GhzBellSeparation.lean) (`missed_click_fallback_offset_vs_fair_attenuation`, `state_dependent_loss_breaks_fair_fallback_attenuation`); [`code/python/unified_ghz_bell_probe.py`](code/python/unified_ghz_bell_probe.py); [`sources/gerunds_reunion_astra/code/python/switched_pad.py`](sources/gerunds_reunion_astra/code/python/switched_pad.py) | Using the `2`-case `b = d` subset (`AB-PHYS-14`), omitting outcome-independence of detector losses (`AB-PHYS-15`), using `+1` missed-click fallback without accounting for `+2*(1-eta)^2*W`, omitting conditional report independence (`AB-PHYS-13`), or conflating `2*abs(W)*V` with `2*abs(W)`. |
| QP-03 <a id="qp-03"></a> | Prospective main end-to-end human experiment (`M-ORB-PAD` / `L9`): testing whether participants score above `1/2` on four-case `(h, b, d)` pre-push change-direction predictions (invariant across clock models), lock private `(h_i, b_i)` estimates with zero held-out paired-error covariance `Cov(r_A, r_B given h_A, b_A, h_B, b_B)` (`n >= 2` per planned cell, rejecting singletons `n = 1`) and zero within-`(r_A, r_B)`-cell pad leakage (`>= 2` observed conditions per cell), transmit calibrated orbital correlations into `C_D(eta_A, eta_B)` under independent fair missed-click fallback, and record a separate pre-review sealed first-person account (`DER-16571`, row-bound `schedule_digest` recomputation over all `8` distinct `(h, b, d)` cases, full anchor metadata digest recomputation, and valid `cannotTell` retained in the scheduled denominator; synthetic custody checked against a supplied `IssuedSchedule`, while independently hardware/clock-anchored live schedule issuance and human trials remain open). | EMPIRICAL_HYPOTHESIS | [`docs/unified_experiment_protocol.md`](docs/unified_experiment_protocol.md) §§1.1, 4.1; [`docs/preregistered_tabletop_execution_guide.md`](docs/preregistered_tabletop_execution_guide.md); [`code/python/preregistered_tabletop_harness.py`](code/python/preregistered_tabletop_harness.py); [`lean4/PreregisteredTabletopSeal.lean`](lean4/PreregisteredTabletopSeal.lean); [`evidence/preregistered_tabletop_harness_receipt.json`](evidence/preregistered_tabletop_harness_receipt.json); [`sources/gerunds_reunion_astra/docs/laboratory_and_space_tests.md`](sources/gerunds_reunion_astra/docs/laboratory_and_space_tests.md) `#l9` | Non-zero paired-error covariance or singleton `n = 1` cell degeneracy (`AB-PHYS-13`), single-condition report-cell degeneracy, cloning schedule conditions (`R6`) or empty schedule rows (`R7`), missed-click or `cannotTell` postselection (`AB-PHYS-09`), mutated anchor metadata or unsealed retrospective testimony, residual pad-type leakage on held-out paired trials, or four-case pre-push predictions failing to beat the `1/2` motor-only and frames-only ceilings. |
| QP-04 <a id="qp-04"></a> | Relational tuple binding (`GR-BIND`): ungrouped feature/adverb bags collide `{(red, square), (blue, circle)}` with `{(blue, square), (red, circle)}` while ordered tuple incidence separates them, without unexperienced tuple tables supplying phenomenal acquaintance (`AB-PHEN-07`, `AB-MINED-04`). | EXACT_PY_CHECKED | [`code/python/self_awareness_revision_audit.py`](code/python/self_awareness_revision_audit.py); [`docs/ultimate_mystery_synthesis.md`](docs/ultimate_mystery_synthesis.md) §4.4.4; [`sources/gerunds_reunion_astra/paper_claim_ledger.md`](sources/gerunds_reunion_astra/paper_claim_ledger.md) `#gr-bind` | Claiming flat bags separate swapped conjunctions, or claiming relational database incidence certifies lived appearance. |
| QP-05 <a id="qp-05"></a> | Non-Transfer (`NT`) bijective episode redescription invariance: pushing episode priors forward by any bijection `f in Sym(E)` (`abs(E) >= 2`) and pulling report kernels back by `f^-1` leaves all public joint outcome and ballot laws unchanged (`24/24` episode permutations checked in Python), kept distinct from `Proposition 2` absent-qualia extension and blocking both behavioral overclaim and eliminativist denial (`AB-PHEN-08`, `AB-MINED-05`). | LEAN4_CHECKED | [`lean4/ReflectiveRevisionBoundary.lean`](lean4/ReflectiveRevisionBoundary.lean) (`nt_bijection_preserves_public_joint_marginals`, `inverted_private_labels_preserve_all_public_marginals`); [`code/python/self_awareness_revision_audit.py`](code/python/self_awareness_revision_audit.py) | Conflating `NT` inverted-label symmetry on `abs(E) >= 2` with `Prop. 2` `U x {0, 1}`, or using `NT` to assert that experience is zero/nonexistent. |
| UM-01 <a id="um-01"></a> | Formal baseline (`DER-333` `WitnessedDifference.Beginning.oneOcc` and `DER-01` `PrimitiveDifference`): initial irreflexive occurrence with unglued ends embeds injectively (`beginning_embeds`), endpoint identification violates irreflexivity (`merge_makes_loop`), and static distinction leaves refusal activity unforced (`static_relation_does_not_force_refusal`). | REUSED | [`Beginning.lean`](../../lean4/WitnessedDifference/Beginning.lean); [`PrimitiveDifference.lean`](../../lean4/PrimitiveDifference.lean); [`docs/ultimate_mystery_synthesis.md`](docs/ultimate_mystery_synthesis.md) §§2.1, 3.1 | Treating formal sort tokens as lived events, or claiming `Irrefl` alone forces a third vertex or active refusal gate. |
| UM-02 <a id="um-02"></a> | Narrowed finite policy identification and post-audit repair for Dossier §10 on declared public terms: (*task:* satisfy `4`-packet warrant-gated local revision `16 -> 4 -> 2 -> 1` at `direct`, identify unannounced active gate `rho` in `selfTag` across three known local policies `{direct, inverted, faultZ}` under fixed `announcedCmd = direct` without `DER-16412` absorbing-halt collapse, and satisfy independent varying external warrant `externalWarrantVerdict(targetPol, x) = xor(targetPol, x)` across all `3 x 2 x 4 = 24` post-perturbation `(rho, targetPol, (x, z))` trials; *classes:* gate-blind static homeostats / open-loop command-ID copiers vs `2`-query `probeActiveGate` `selfAudit` on `3`-policy identification, and memoryless always-`direct`, un-repaired `selfAudit` continuing to run `rho`, all `16` audit-blind relative repair policies `(announcedCmd, targetPol) -> RepairAct`, and `selfAudit -> repairFromAudit` on varying-warrant repair; *score:* `selfTag` regime matches out of `3` and warrant-responsive verdicts out of `24`) separates `2`-query `selfAudit` (`3/3 = 1`) from gate-blind homeostats/copiers (`<= 1/3`, `0/2` on faults) and `DER-16412` `constHaltedSim` targets, shows explicitly that `selfAudit` alone updates `selfTag` while continuing to run `rho = faultZ` unless paired with `repairFromAudit`, and separates `selfAudit -> repairFromAudit` (`24/24 = 1`) from always-`direct` (`12/24 = 1/2`), un-repaired `selfAudit` (`12/24 = 1/2`), and all `16` audit-blind relative repair policies (`<= 16/24 = 2/3`), while remaining `U x Bool` product-lift trace-invariant and leaving both open-ended autonomous correction beyond a finite known-policy table and phenomenal acquaintance (`UM-07`) open. | LEAN4_CHECKED | [`lean4/ContinuingCorrectionJunction.lean`](lean4/ContinuingCorrectionJunction.lean) (`continuing_correction_gate_separates_from_static_homeostat`, `self_audit_identifies_faultZ_without_repairing_active_policy`, `repair_from_audit_beats_always_direct_and_audit_blind_on_varied_warrant`, `two_look_junction_dark_copy_product_invariant`); [`code/python/continuing_correction_audit.py`](code/python/continuing_correction_audit.py); [`evidence/continuing_correction_audit_receipt.json`](evidence/continuing_correction_audit_receipt.json); [`docs/continuing_correction_and_junction.md`](docs/continuing_correction_and_junction.md); [`docs/ultimate_mystery_synthesis.md`](docs/ultimate_mystery_synthesis.md) §§2.1–2.5; [`sources/qualia_qm_gr_probe/thought_experience_research_dossier_v2.md`](sources/qualia_qm_gr_probe/thought_experience_research_dossier_v2.md) §10 | A gate-blind static homeostat matching `> 1/3` on `{direct, inverted, faultZ}`, an audit-blind relative repair policy exceeding `16/24` across the varying-warrant grid, claiming `selfAudit` alone repairs active `rho` without `repairFromAudit`, claiming open-ended correction beyond a finite known-policy table, or inflating finite probing/repair into phenomenal acquaintance (`AB-PHEN-03`). |
| UM-03 <a id="um-03"></a> | Four-packet warrant-gated revision census `(16, 4, 2, 1)` isolating `f(x, z) = x`, paired with minimal static mimic `M_3` (*task:* match `f(x, z) = x` on all `4` static packets `P_4`; *class:* nonempty deterministic Mealy transducers; *cost:* state count `abs(S) = 1` / `0` bits and `4` lookup entries), which ties all single-step `P_4` queries and fails (`0/4`) after occluded warrant inversion (`AB-PHEN-06`). | LEAN4_CHECKED | [`lean4/ReflectiveRevisionBoundary.lean`](lean4/ReflectiveRevisionBoundary.lean) (`policy_census_16_4_2_1`, `unique_warrant_sensitive_function`, `static_four_packet_allows_lookup_mimic`); [`code/python/self_awareness_revision_audit.py`](code/python/self_awareness_revision_audit.py) | Claiming static `4`-packet compliance certifies memory or deliberation, or an error in the `16 -> 4 -> 2 -> 1` policy filter. |
| UM-04 <a id="um-04"></a> | Six-rung finite transducer ladder, `2`-state minimal Rung-4 repeater, Myhill-Nerode minimality of `M_refl`, `108`-transition command-ID copier equivalence, and secret gate-fault separation: (*task:* realize `DIRECT`, `INVERTED`, and `FAULT_Z` under `PERTURB`, preserve pre-audit self-tag, and synchronize `self_tag = rho` on `SELF_AUDIT`; *class:* deterministic Mealy transducers on `12`-symbol `Sigma_6`; *cost:* state count `abs(S)` / state bits) requires `abs(S) >= 9` (`4` bits, `108` transitions), separating (`1` vs `0`) from `1`-state `M_3`, minimal `2`-state (`1`-bit) Rung-4 last-answer repeater `M_4` (`4/4 = 1` in-sample, `0/4` held-out vs `2/4` ceiling for `1`-state maps and `1/2` held-out for the `3`-state pre-cal-`id` variant; `AB-PHEN-11`), `2`-state `M_5b`, and `6`-state `M_5`, while a `9`-state command-ID copier matches all `108` named-`PERTURB` transitions without gate inspection (`command_id_copier_matches_all_108_named_perturb_transitions`) and is separated (`3/3 = 1` vs `1/3`, `0/2` on faults) by `2`-query internal gate probing under fixed `announced_cmd = DIRECT` and secret gate faults (`secret_gate_fault_separates_internal_probe_from_command_copier`, `AB-PHEN-10`, `AB-MINED-06`). | LEAN4_CHECKED | [`lean4/ReflectiveRevisionBoundary.lean`](lean4/ReflectiveRevisionBoundary.lean) (`rung4_two_state_last_answer_mimic_minimal`, `reflective_updater_separated_from_self_tag_mimics`, `command_id_copier_matches_all_108_named_perturb_transitions`, `secret_gate_fault_separates_internal_probe_from_command_copier`); [`code/python/self_awareness_revision_audit.py`](code/python/self_awareness_revision_audit.py); [`evidence/self_awareness_revision_audit_receipt.json`](evidence/self_awareness_revision_audit_receipt.json) | A `1`-state machine passing all `4` Rung-4 in-sample cases, a `< 9`-state deterministic transducer over `Sigma_6` realizing all `9` `(EVAL(0,0), EVAL(0,1))` signatures, claiming named `PERTURB` alone establishes internal gate inspection, or inflating `3`-mode probing into unbounded agency. |
| UM-05 <a id="um-05"></a> | `N2` non-collapse gate (`DER-15009`, `WitnessedDifference.FiniteCorrespondenceGate`) + `8`-state classical baseline countermodel (`{0,1}^2 x {0,1}`, *task:* simultaneous descent collision, projected non-semigroup `R_1 o R_1 != R_2`, and `3`-patch `Z/2` parity holonomy; *class:* deterministic finite overlap systems; *cost:* `8` states, `4` public classes): coarse `SystemTranslation` holds across obstructed systems while explicit collisions refute domain-tag descent, abelian `(Int, Z/2, H^1)` shadow descent of `Fin 5` / `V4` commutator curvature, and combinatorial graph-cut descent of `W_6` / `K_5` Heron Regge areas (`1/4, 3/4`; totals `9/2` vs `15/8`; `380` HaPPY cuts). | REUSED | [`FiniteCorrespondenceGate.lean`](../../lean4/WitnessedDifference/FiniteCorrespondenceGate.lean); [`code/python/self_awareness_revision_audit.py`](code/python/self_awareness_revision_audit.py); [`docs/antibody_catalog.md`](docs/antibody_catalog.md) (`AB-PHEN-05`, `AB-MINED-03`) | Claiming QM, GR, reasoning, and qualia are operationally isomorphic or deriving Hilbert phases / Riemann curvature from finite discrete parity cycles. |
| UM-06 <a id="um-06"></a> | Bounded four-pillar unifying architecture (*Perspectival Projection Obstructions on Local Terms*) **on declared external four-pillar `Terms`**: one shared meta-structural diagnostics grammar (`ReportDescent`, `LocalGlobalObstructionSchema`, `EngineObstructionGate`) paired with explicit externally supplied fiber invariants across all four pillars (Hilbert/Born terms in QM; Lorentzian/lapse/connection terms in GR; warrant/closed-loop self-probe terms in Self-Awareness; and external Qualia stalk/acquaintance `FirstPersonEncounterTerms` + `QualiaShadowView` via `piPublicTraceObstruction`, `piEncounterTermsObstruction`, `core_qualia_stalk_schema_and_encounter_terms`, and `um06_four_pillar_qualia_stalk_and_local_global_obstruction`, showing simultaneous 4-shadow witness preservation alongside `enactedStalkPresent = true` on `piStarFlat` under `closedEncounterTerms`, `false` under `publicOnlyEncounterTerms` with unchanged `publicTrace`, and `false` on `comparatorPiFlat`, paired with operational `QM + SR + GR + Mind` enactment in [`UM-06A`](#um-06a)). | LEAN4_CHECKED | [`docs/ultimate_mystery_synthesis.md`](docs/ultimate_mystery_synthesis.md) §§3–5; [`docs/qualia_three_way_verdict.md`](docs/qualia_three_way_verdict.md); [`lean4/ChalmersCore.lean`](lean4/ChalmersCore.lean) (`LocalGlobalObstructionSchema`, `core_schema_fiber_constancy_iff`, `FirstPersonEncounterTerms`, `QualiaShadowView`, `piPublicTraceObstruction`, `piEncounterTermsObstruction`, `core_qualia_stalk_schema_and_encounter_terms`); [`lean4/QualiaThreeWayVerdict.lean`](lean4/QualiaThreeWayVerdict.lean) (`um06_four_pillar_qualia_stalk_and_local_global_obstruction`); [`code/python/qualia_three_way_verdict_audit.py`](code/python/qualia_three_way_verdict_audit.py); [`evidence/qualia_three_way_verdict_receipt.json`](evidence/qualia_three_way_verdict_receipt.json) | Omitting any external domain `Terms` supply, claiming stalk closure holds unconditionally without `closedEncounterTerms`, triggering comparator panpsychism on `comparatorPiFlat`, or discovering a pillar obstruction violating `LocalGlobalObstructionSchema` on its declared `Terms`. |
| UM-06A <a id="um-06a"></a> | Operational four-shadow unified primitive carrier `Chalmers.Core.EnactedCarrierPi` (`QM`, `SR`, `GR`, and `Mind/Self-Awareness` projections `projectQM`, `projectSR`, `projectGR`, `projectMind` under explicit four-component `N2` `PiShadowTerms` in [`ChalmersCore.lean`](lean4/ChalmersCore.lean)): concrete simultaneous 4-shadow inhabitation (`(5, 1) > (6, 0)` in `QSqrt2`, valid timelike `properTimeDiff = -16`, assigned `S_3` holonomy `.e` with `4*p_+ = 4` vs `.c021` with `4*p_+ = 2`, and `faultZ` vs `direct` active-tag separation) and shared `LocalGlobalObstructionSchema` instantiation across all four shadows; cross-shadow non-interference (`0` spacelike `QM` marginal signaling from local Mind locus-writes/steps, `1,296/1,296` `S_3^4` vertex-regauging invariance of `4*p_+`, `QM`, `Mind`, and `SR` views, and pairwise commutation of disjoint `mindLocalStep`, `locusBStep`, and `regauge` updates); surgical `N2` `Terms`-erasure non-recovery (*task:* recover `qmGhzQuantumNum8`, `properTimeDiff`, assigned `S_3` holonomy / `4*p_+`, or `locusAStamp` / `carriedTouch` / `reflState.rho` across colliding witness pairs from stripped or `bareShadowTerms` views; *class:* all maps out of `QMShadowView`, `SRShadowView`, `GRShadowView`, and `MindShadowView`; *score:* `1` for recovering both targets on the pair and `0` otherwise. Every map scores `0` for its stated individual view. The SR pair uses a stored hold-leg duration that fails `validTimelike`. The GR view retains all leg durations, so joined views can recover the stored SR target. The GR result includes `erase_gr_connection_loses_holonomy_and_readout_recovery` keeping [`SD-08D`](#sd-08d) open). On `EnactedCarrierPi x Bool`, factoring the ordered list of projected weighted branches preserves finite adaptive outcome traces (`PiFactors K <-> PiFullTraceInvariant K`, the weighted-kernel result for PR #517 Gap 3 while leaving `UM-06`'s Qualia stalk/acquaintance clause, [`UM-07`](#um-07), [`CH-11`](#ch-11), [`SD-08A`](#sd-08a), [`SD-08C`](#sd-08c), and [`SD-08D`](#sd-08d) open). | LEAN4_CHECKED | [`lean4/ChalmersCore.lean`](lean4/ChalmersCore.lean) (`EnactedCarrierPi`, `PiShadowTerms`, `projectQM`, `projectSR`, `projectGR`, `projectMind`, `core_enacted_carrier_pi_shadow_commutation_and_erasure`); [`lean4/ManyShadowsUnifiedCarrier.lean`](lean4/ManyShadowsUnifiedCarrier.lean) (`pi_concrete_inhabited_and_well_typed`, `four_shadows_share_local_global_obstruction`, `mind_locus_write_preserves_qm_nosignaling`, `local_frame_regauging_preserves_qm_visibility_and_mind_trace`, `ghz_and_reflective_separation_coexist_on_pi`, `disjoint_causal_swap_commutes_across_all_shadows`, `drop_qm_phase_collapses_to_local_ceiling`, `drop_sr_causal_collapses_proper_time_asymmetry`, `erase_gr_connection_loses_holonomy_and_readout_recovery`, `drop_mind_locus_write_collapses_freshness_retention`, `n2_no_terms_free_all_shadow_isomorphism`, `pi_kraus_product_lift_preserves_all_branch_weights`, `pi_kraus_factors_iff_full_selective_trace_invariant`, `pi_kraus_example_factors_and_leak_controls`); [`code/python/many_shadows_unified_carrier.py`](code/python/many_shadows_unified_carrier.py); [`evidence/many_shadows_unified_carrier_receipt.json`](evidence/many_shadows_unified_carrier_receipt.json); [`evidence/m3_unified_carrier_pi_swarm_receipt.json`](evidence/m3_unified_carrier_pi_swarm_receipt.json); [`evidence/m3_swarm_runs_bundle.tar.gz`](evidence/m3_swarm_runs_bundle.tar.gz); [`docs/many_shadows_one_primitive_model.md`](docs/many_shadows_one_primitive_model.md) | Any cross-shadow signaling or `S_3^4` regauging corruption on `EnactedCarrierPi`, redefining incompatible per-packet carriers instead of `Chalmers.Core.EnactedCarrierPi`, any stripped-term recovery map succeeding across the colliding witness pairs, claiming connection erasure forces zero curvature rather than non-recovery, or conflating operational `UM-06A` with `UM-06`'s Qualia stalk/acquaintance clause. |
| UM-07 <a id="um-07"></a> | Enactment and duplicate-acquaintance boundary: neither `9`-state closed-loop `M_refl` (`S_refl x {0}` vs `S_refl x {1}`), nor `GR-BIND` tuple incidence, nor `C_D ≈ 2.351246` crossover statistics settles lived enactment or excludes `P_D = False` on a physical duplicate without an added psychophysical or constitutive law. | OPEN_BRIDGE | [`docs/ultimate_mystery_synthesis.md`](docs/ultimate_mystery_synthesis.md) §§2.1, 2.5, 4.4, 6; [`lean4/UnifiedPullbackObstruction.lean`](lean4/UnifiedPullbackObstruction.lean); [`lean4/Prop2DarkCopyResolution.lean`](lean4/Prop2DarkCopyResolution.lean); [`docs/prop2_dark_copy_resolution.md`](docs/prop2_dark_copy_resolution.md) | Either an agreed constitutive bridge on `U x_X V` or an accepted countermodel separating enactment from public transition tables. |
| UM-08 <a id="um-08"></a> | Occurrence freshness vs. rereading (`"I heard it again"`: `[a, a]` from `[o_0, o_0]` vs `[o_0, o_1]` anchored in `OWE-203`/`DER-800`/`OWE-05`, `DER-14201`/`OWE-250`/`OWE-07`, `DER-209`): (*task:* output `1` on `[o_0, o_0]` and `2` on `[o_0, o_1]` with `markOf(o_0) = markOf(o_1) = a`; *classes:* token-only machines on `[a, a]`, locus-mutating `readAndStampStep` vs read-only `passiveReadStep`, boundary-release `onsetEdgeStep` on `Option alpha`, and `b`-bit second-read side encoders; *cost:* exact occurrence recovery and worst-case side bits) has `0` separating token-only machines (`0/64` 2-state, `0/729` 3-state; `readingCounterRun` `(2, 2)` vs `markSeenLatchRun` `(1, 1)`), exact `(1, 2)` separation under locus-addressed write-on-read stamping or an intervening `none` boundary release, and `1` side bit (`0` bits fails) when freshness encoding is external (`AB-PHEN-09`). | LEAN4_CHECKED | [`lean4/ReflectiveRevisionBoundary.lean`](lean4/ReflectiveRevisionBoundary.lean) (`token_only_witness_indistinguishable_on_reread_vs_fresh`, `no_token_only_counter_counts_distinct_occurrences`, `write_on_read_locus_stamp_separates_fresh_from_reread`, `intervening_boundary_gap_separates_fresh_from_reread`, `one_freshness_bit_necessary_and_sufficient_on_second_read`); [`code/python/self_awareness_revision_audit.py`](code/python/self_awareness_revision_audit.py); [`paper.md`](paper.md) §1.3 | A token-only update separating `[o_0, o_0]` from `[o_0, o_1]` on `[a, a]`, or omitting the locus-mutation / boundary-release / `1`-bit encoder term that activates freshness recognition. |
| UM-09 <a id="um-09"></a> | Conditional independence of phenomenal stalk presence on third-person `PublicOperationalTheoryPi` traces and `AB-PHEN-08` equivalence on `Chalmers.Core.EnactedCarrierPi`: for every enacted `pi` satisfying `PublicOperationalTheoryPi pi`, both `piQualiaModel pi true` and `piQualiaModel pi false` share identical `fullPublicTrace pi` (`qm`, `sr`, `gr`, `mind`) so zero maps `PublicOperationalTracePi -> Bool` recover `enactedStalkPresent` (`phenomenal_presence_independent_of_public_operational_theory`); supplying external `closedEncounterTerms : FirstPersonEncounterTerms` uniquely closes `QualiaShadowView` on `piStarFlat` (`ClosedSelectionFlat m <-> m = piQualiaModel piStarFlat true`) while `publicOnlyEncounterTerms` keeps `enactedStalkPresent = false` and `comparatorPiFlat` yields `false` (`first_person_encounter_terms_uniquely_close_stalk`); `darkOnlyExtension` refutes uncertified `ReflectiveBivalence` (`arbitrary_extension_bivalence_fails`); and `(SeparatingPredicate P /\ RelabelInvariantPredicate P)` on `U x Bool` is constructively equivalent to supplying `T : U -> FirstPersonEncounterTerms` (`disguised_acquaintance_index_is_equivalent_to_external_terms_row`), pairing operationally with `OPEN_BRIDGE` boundaries [`CH-11`](#ch-11), [`UM-07`](#um-07), and [`SD-08A`](#sd-08a). | LEAN4_CHECKED | [`lean4/QualiaThreeWayVerdict.lean`](lean4/QualiaThreeWayVerdict.lean) (`phenomenal_presence_independent_of_public_operational_theory`, `first_person_encounter_terms_uniquely_close_stalk`, `arbitrary_extension_bivalence_fails`, `disguised_acquaintance_index_is_equivalent_to_external_terms_row`); [`code/python/qualia_three_way_verdict_audit.py`](code/python/qualia_three_way_verdict_audit.py); [`docs/qualia_three_way_verdict.md`](docs/qualia_three_way_verdict.md); [`evidence/qualia_three_way_verdict_receipt.json`](evidence/qualia_three_way_verdict_receipt.json) | A deterministic third-person readout `PublicOperationalTracePi -> Bool` recovering `enactedStalkPresent`, closing `QualiaShadowView` under `publicOnlyEncounterTerms`, or claiming operational traces resolve `UM-07` / `CH-11` / `SD-08A`. |
| PI-01 <a id="pi-01"></a> | Doubled partial-trace path-sum weighting for finite graph preparations over common external words: tracing out an outside word leaves an exact `Fraction` sum over shared external histories without floating-point approximation (reconciling archived `QP-01`, `QP-02`). | EXACT_PY_CHECKED | [`sources/qm_path_integral_projection/paper.md`](sources/qm_path_integral_projection/paper.md); [`sources/qm_path_integral_projection/code/finite_projection.py`](sources/qm_path_integral_projection/code/finite_projection.py); [`sources/qm_path_integral_projection/code/tests/test_finite_projection.py`](sources/qm_path_integral_projection/code/tests/test_finite_projection.py) | A local density entry of a graph preparation failing exact rational agreement between doubled history sum and `partial_trace`. |
| PI-02A <a id="pi-02a"></a> | Five-cycle `C_5` `+1` graph-state `q_{<=2}` report equality and stabilizer values: the `+1` graph state `prod CZ H^5 ket0^5` has `15` one- and two-qubit regions (`180` scalar entries) identical to `I_32/32` while all five three-site stabilizers `K_j = Z_{j-1} X_j Z_{j+1}` take value `+1` (`32` in unnormalized scale; reconciled from archived `QP-03`, `QP-04`). | LEAN4_CHECKED | [`sources/qm_path_integral_projection/lean4/FiniteProjection.lean`](sources/qm_path_integral_projection/lean4/FiniteProjection.lean) (`report_shape`, `action_marginals`, `equal_reports`, `stabilizer_values`) | Any deviation among the `180` `q_{<=2}` entries or any `K_j` expectation differing from `+1` in the `+1` graph convention. |
| PI-02B <a id="pi-02b"></a> | Exact `Z^{otimes 5}` sign-convention bridge: conjugating `FiniteProjection.lean`'s `+1` `C_5` graph state by factorized `Z^{otimes 5}` flips all five `K_j` eigenvalues `+1 -> -1` and matches `CH-05`'s `-1` Ising state across all `32` computational-basis amplitudes (`(-1)^{changes/2}`) while keeping all `180` `q_{<=2}` entries unchanged (`AB-SD-02`). | EXACT_PY_CHECKED | [`code/python/sustained_difference_calculus.py`](code/python/sustained_difference_calculus.py) (`test_advance1_echo_and_presentation_hierarchy`) | Any computational-basis amplitude or `q_{<=2}` marginal mismatch under `Z^{otimes 5}` conjugation between `finite_projection.py` and `verify_paper.py`. |
| PI-02C <a id="pi-02c"></a> | Five-cycle `C_5` Bell-local separation `B = sum_{j=0}^4 <K_j> - <X^{otimes 5}>`: (*task:* maximize `B` across local `X/Z` settings on `5` spacelike sites with zero postselection; *class:* deterministic and convex mixtures of local hidden-variable `X/Z` assignments across all `2^{10} = 1,024` vertices; *score:* `B`) enforces `B <= 4` (attained at `4`) against quantum `C_5` `+1` graph-state value `B_Q = 5 - (-1) = 6`, white-noise threshold `v > 2/3`, requiring `4` local measurement contexts (`3` covering `{K_0..K_4}` plus `1` added all-`X` context `X^{otimes 5}`). | LEAN4_CHECKED | [`lean4/EnactedProcessCalculus.lean`](lean4/EnactedProcessCalculus.lean) (`c5_bell_local_ceiling_four_vs_quantum_six`); [`code/python/sustained_difference_calculus.py`](code/python/sustained_difference_calculus.py) | A local hidden-variable `X/Z` assignment exceeding `B = 4`, omitting the extra all-`X` measurement context or no-postselection terms, or quoting `v <= 2/3` as violating `B <= 4`. |
| PI-03A <a id="pi-03a"></a> | Five-cycle `q_{<=2}` stabilizer non-factorization: no deterministic function of `q_{<=2}` recovers `Tr(K_j sigma)` across `{rho_{C_5}, I_32/32}` because both states produce identical `180`-entry `q_{<=2}` reports (archived `QP-04`). | LEAN4_CHECKED | [`sources/qm_path_integral_projection/lean4/FiniteProjection.lean`](sources/qm_path_integral_projection/lean4/FiniteProjection.lean) (`no_stabilizer_from_report`) | A deterministic map factoring `K_j` through `q_{<=2}` on `{rho_{C_5}, I_32/32}`. |
| PI-03B <a id="pi-03b"></a> | Function-of-`q_{<=2}` and Bell-marginal worst-case error floors: (*task:* predict fixed `F_j(sigma) = Tr(K_j sigma)` across `{rho_{C_5}, I_32/32}` from `q_{<=2}`, or `X tensor X` across Bell `Phi_+, Phi_-` from `1`-site marginals; *class:* all real-valued functions of those marginals; *cost:* worst-case absolute error) enforces error `>= 1/2` (`C_5`) and `>= 1` (Bell), explicitly separated from `CH-05`'s `r ≈ 0.682328` bound (*class:* factorized `5`-spin product states over `15` observables; `AB-SD-02`). | EXACT_PY_CHECKED | [`sources/qm_path_integral_projection/code/tests/test_finite_projection.py`](sources/qm_path_integral_projection/code/tests/test_finite_projection.py); [`docs/sustained_witnessed_difference_program.md`](docs/sustained_witnessed_difference_program.md) §2.2 | A function of `q_{<=2}` achieving worst-case error `< 1/2` on `{rho_{C_5}, I_32/32}`, or conflating `1/2` with `r ≈ 0.682328`. |
| PI-04 <a id="pi-04"></a> | Constructive factor-through iff on reached reports `Reached q`: given a picked representative map `r -> {x // q x = r}`, a target `future` factors through `q` on `Reached q` iff `future` is constant on every `q`-fiber (paired with the discrete `1`-bit opened-cycle Walsh parity recovery control; archived `QP-05`). | LEAN4_CHECKED | [`sources/qm_path_integral_projection/lean4/FiniteProjection.lean`](sources/qm_path_integral_projection/lean4/FiniteProjection.lean) (`future_factors_iff`); [`sources/qm_path_integral_projection/code/tests/test_finite_projection.py`](sources/qm_path_integral_projection/code/tests/test_finite_projection.py) | A fiber-constant future failing to factor constructively given a section on `Reached q`. |
| PI-05 <a id="pi-05"></a> | Heisenberg Bell decoder `D = (H tensor I) CNOT` pullback: pulling computational `Z_A` and `Z_B` back through `D` recovers `X_A X_B` and `Z_A Z_B`, separating maximally entangled Bell states while confirming local single-qubit Clifford equivalence preserves non-factorization (archived `QP-06`). | EXACT_PY_CHECKED | [`sources/qm_path_integral_projection/code/tests/test_finite_projection.py`](sources/qm_path_integral_projection/code/tests/test_finite_projection.py); [`sources/qm_path_integral_projection/paper.md`](sources/qm_path_integral_projection/paper.md) | Any single-qubit local Clifford factorization equating Bell marginals with full joint parity correlation. |
| PI-06 <a id="pi-06"></a> | Disjoint causal-swap integrability vs. continuum bridge boundary: local operations on disjoint qubit subsets yield identical joint channels regardless of causal ordering (`H_a CNOT_{bc}`), while extending finite discrete checks to interacting lattice/continuum QFT remains unverified here (archived `QP-07`, `QP-08`). | EXACT_PY_CHECKED | [`sources/qm_path_integral_projection/code/tests/test_finite_projection.py`](sources/qm_path_integral_projection/code/tests/test_finite_projection.py); [`sources/qm_path_integral_projection/docs/sources.md`](sources/qm_path_integral_projection/docs/sources.md) | An order dependence among disjoint unitary supports, or unverified promotion to continuum QFT. |
| SD-01 <a id="sd-01"></a> | Advance 1 — Endpoint channel collision vs. enacted intermediate occurrence and causal presentation hierarchy: `CNOT^2 = I_4` on all `GMat4` over `GaussInt` (replayed across all `16` two-qubit Paulis in Python) collides `[I, I]` and `[CNOT, CNOT]` on every endpoint-channel functional while separating intermediate `<Z_Q Z_W> = 0` vs `+1`; disjoint swaps commute while preserving site incidence (`6/6` 3-qubit linearizations in Python), whereas formal Walsh summand cancellation (`+1 + (-1) = 0`) stays separate from enacted step incidence (`AB-SD-01`). | LEAN4_CHECKED | [`lean4/EnactedProcessCalculus.lean`](lean4/EnactedProcessCalculus.lean) (`cnot_echo_endpoint_identity_and_intermediate_collision`, `disjoint_swap_preserves_incidence_and_channel`, `walsh_summand_cancellation_not_enacted_occurrence`); [`code/python/sustained_difference_calculus.py`](code/python/sustained_difference_calculus.py) | An input density matrix violating `CNOT^2 = I_4`, or conflating signed path summands with enacted physical occurrences. |
| SD-02A <a id="sd-02a"></a> | Advance 2 (Formal Kernel) — Phase-echo gap, unified `(Q, W, F)` flag vs. which-way carrier, exact clock angles, and calculated static-hold Rindler vs. Schwarzschild collision: `[CNOT, S_W, CNOT]` gives `<Y_Q> = +1` vs `0` projected/classical; branch-independent flag `F: 0 -> 1` keeps `V^2 = 1` with `Z_F = -1` vs `V^2 = 0` orthogonal `W` (`AB-SD-03`); two-level clocks satisfy `V^2 = cos^2(w*dt/2)` at `{0, pi/4, pi/3, pi/2, 2pi/3, pi}`; and calculated static-hold Rindler (`xi_1 = 1/2, xi_2 = 3/4, a_2/a_1 = 2/3, K = 0`) collides with Schwarzschild (`r_1 = 4/3, r_2 = 16/7, r_s = 1, a_2/a_1 = 49/216, K_1 = 2187/1024`) at `dtau = 1/4, V^2 = 1/2` on the static-hold segment (separated across all `1,296` vertex regaugings under an assigned discrete `S_3` connection and calibrated recombination phase plus the `95/512` radial boost-connection rectangle benchmark in [`SD-08B`](#sd-08b), with geometry-to-transport two-arm derivation tracked in [`SD-08D`](#sd-08d)). | LEAN4_CHECKED | [`lean4/EnactedProcessCalculus.lean`](lean4/EnactedProcessCalculus.lean) (`phase_echo_actual_vs_projected_gap`, `branch_flag_preserves_visibility_vs_which_way_erasure`, `clock_record_visibility_exact_angles`, `rindler_vs_schwarzschild_static_hold_clock_collision`); [`lean4/ClosedInterferometerRegge.lean`](lean4/ClosedInterferometerRegge.lean) (`closed_loop_separates_sr_rindler_from_gr_tidal_across_all_vertex_regaugings`, `carroll_radial_boost_rectangle_rindler_zero_vs_schwarzschild_95_512`) | Any branch-independent flag `F` reducing `V^2` below `1`, failing exact `V^2 = cos^2(w*dt/2)`, or claiming static-hold `V^2 = 1/2` includes travel/recombination legs. |
| SD-02B <a id="sd-02b"></a> | Advance 2 (Exact 3-Qubit `QSqrt2I` Replay) — Full `8x8` density-matrix replay of `(Q, W, F)` phase echo, flag/which-way visibility, explicit `mu_8` clock-ket partial traces (`{0, pi/4, pi/2, 3pi/4, pi}`) vs rational cosine identities (`{pi/3, 2pi/3}`), and calculated static-hold Rindler vs. Schwarzschild reduced visibility `V^2 = 1/2`. | EXACT_PY_CHECKED | [`code/python/sustained_difference_calculus.py`](code/python/sustained_difference_calculus.py) (`test_advance2_unified_three_qubit_phase_record_clock_carrier`) | A discrepancy between `8x8` `QSqrt2I` density traces and Lean `SD-02A` integers, or conflating rational cosine entries with `mu_8` kets. |
| SD-03A <a id="sd-03a"></a> | Advance 3 (Target A Formal Closure & Selective Separation) — (*task:* find minimal closed operator subspace containing `W_0` under an inflationary monotone dual step `F` in ambient dimension `D`; *class:* finite-dimensional ascending subspace chains with `dim(F W) = dim W => F W = W`; *cost:* strict expansion steps `r`) stabilizes permanently (`iterStep (r + k) w0 = iterStep r w0`) in `r <= D - dim W_0` steps, is minimal among `F`-invariant subspaces containing `W_0`, preserves adaptive branch-path leaf probabilities under dual adjointness, exhibits `Phi_{CNOT}^*(Y_Q tensor I_W) = Y_Q tensor X_W`, and separates unitary-only `{H_Q, CNOT}` from selective measurement on `rho_+- = I_4/4 +- (I tensor X)/8` (`(3/8, 1/8, 1/8, 3/8)` vs `(1/8, 3/8, 3/8, 1/8)`). | LEAN4_CHECKED | [`lean4/EnactedProcessCalculus.lean`](lean4/EnactedProcessCalculus.lean) (`backward_closure_stabilizes_le_codim`, `backward_closure_plateau_permanent_and_minimal`, `adaptive_tree_leaf_prob_agrees_on_invariant_closure`, `two_qubit_cnot_pullback_exits_local_subspace`, `two_qubit_selective_measurement_separates_unitary_only_blind_pair`) | A monotone chain taking `> D - dim W_0` strict steps, an invariant closure failing adaptive path equivalence, or claiming unitary-only closure suffices for selective adaptive measurements. |
| SD-03B <a id="sd-03b"></a> | Advance 3 (Target A Instrumented Exact Pauli Closure) — Exact `Fraction` 2-qubit Pauli backward closure from `span{II, ZI}` (`dim = 2`): Z-dephasing `[2]` (`2` apps / `512` mults), unitary-only `{H_Q, CNOT}` negative control `[2, 3, 4, 5]` (`28` apps / `7,168` mults, blind to `I tensor X`), selective `{H_Q, CNOT, P_0^Q, P_1^Q}` closure `[2, 3, 4, 5, 6]` (`80` apps / `20,480` mults) with a branching adaptive tree (`a=0 -> H CNOT H`, `a=1 -> CNOT`) agreeing across `I tensor Z` (`ker(W_sel^perp)`), and local Clifford + `CNOT` saturation `[2, 3, 5, 9, 13, 15, 16]` (`315` apps / `80,640` mults). | EXACT_PY_CHECKED | [`code/python/sustained_difference_calculus.py`](code/python/sustained_difference_calculus.py) (`test_advance3_target_a_backward_span_and_target_b_defect`, `test_semantic_mutants_rejected`) | A branching adaptive tree diverging across `ker(W_sel^perp)`, or misreporting exact rational closure work counters. |
| SD-04A <a id="sd-04a"></a> | Advance 3 (Target B Defect, Nonlinear `Pi` & Active Maintenance) — Linear defect `D = p_2 U_{21}(I - i_1 p_1) U_{10} i_0` (`p_1 i_1 = id`, `Q_1^2 = Q_1`) transforms covariantly as `D' = H_2 D H_0^-1` under local **invertible** presentation/gauge changes (preserving rank), whereas alternative reconstruction sections `i_1` alter both `D` and its rank (`1` vs `0`); nonlinear `Pi(rho) = rho_Q tensor rho_W` violates linearity yet commutes with factorized local unitaries on non-maximally-mixed states (`|00><00|` under `H_Q tensor I_W`, rejecting `badPiDephase`, `AB-SD-04`); and active 2-probe recalibration (`2x` probe cost) restores `1` vs `1/2` passive under correlated drift, drops to `1/2` under independent drift, and obeys `1 - 2p(1-p)` (`41/50` at `p = 1/10`) under independent readout noise. | LEAN4_CHECKED | [`lean4/EnactedProcessCalculus.lean`](lean4/EnactedProcessCalculus.lean) (`linear_continuation_defect_factorization_and_covariance`, `defect_depends_on_reconstruction_section`, `marginal_product_nonlinear_yet_locally_covariant`, `active_syndrome_repair_sustains_capacity_vs_passive_trace`); [`code/python/sustained_difference_calculus.py`](code/python/sustained_difference_calculus.py) | Any invertible gauge failing `D' = H_2 D H_0^-1`, claiming section changes preserve defect rank, applying linear `I - i_1 p_1` to nonlinear `Pi`, or omitting independent-drift/noise limits. |
| SD-04B <a id="sd-04b"></a> | Advance 3 (Prospective Active-Maintenance Protocol) — Preregistered tabletop extension of `M-ORB-PAD` holding identical pre-drift transcripts across live four-case `(h, b, d)` probing vs yoked passive replay after an unannounced display-coupling sign shift, paired with `DER-16571` sealed accounts (`IssuedSchedule`-bound synthetic custody & regressions `R1`–`R7` enforce row-bound `schedule_digest` recomputation, non-empty multi-slot shift rows, full anchor metadata digest recomputation, valid `cannotTell` retained in the scheduled denominator, mandatory blinded replay traces rejecting self-declared `1`-slot records, singleton `n = 1` covariance rejection, and `>= 2`-condition cell occupancy; independently hardware/clock-anchored live schedule issuance and human trials remain open). | EMPIRICAL_HYPOTHESIS | [`docs/sustained_witnessed_difference_program.md`](docs/sustained_witnessed_difference_program.md) Part IV; [`docs/preregistered_tabletop_execution_guide.md`](docs/preregistered_tabletop_execution_guide.md); [`code/python/preregistered_tabletop_harness.py`](code/python/preregistered_tabletop_harness.py); [`lean4/PreregisteredTabletopSeal.lean`](lean4/PreregisteredTabletopSeal.lean); [`evidence/preregistered_tabletop_harness_receipt.json`](evidence/preregistered_tabletop_harness_receipt.json) | Performed human trials showing zero active-vs-yoked separation after unannounced coupling shifts, omitting the scheduled replay trace or submitting empty (`R7`) or self-declared `1`-slot (`R1`) records, mutating commitment anchor metadata or dropping `cannotTell` rows, pre-forecast shift-cue leakage into the yoked lane, or reporting this prospective design as completed data. |
| SD-05A <a id="sd-05a"></a> | Advance 4 (Formal 12-Dim `EnactedInterferometerProcess`, Genuine `S_3` & Calculated 5-Way Transport) — Genuine 6-element `S_3` with orthogonal `R : S_3 -> O(3)` and nontrivial parity `signS3` whose `[s_{01}, s_{12}] = c_{021} != e` commutator is annihilated by every `h : S_3 -> (Bool, xor)`; typed 12-dim `(Q_path, Qutrit_S3, F)` interferometer `EnactedInterferometerProcess` establishing compatibility preservation under reversible `S_3 x S_3` vertex regauging (extended to 4-vertex `S_3^4` closed-loop regauging under an assigned `S_3` connection and calibrated recombination phase in [`SD-08B`](#sd-08b)), forward = backward `p_+`, causal-order swap invariance, commutator vs abelian-shadow separation (`4*p_+ = 2` vs `4`, `Z_F = -1`), and zero-rep mutant rejection (`AB-SD-05`); plus calculated 5-bit `diagnoseWitness` separating five explicit chosen transport witnesses (`(T,F,F,F,F)`, `(F,T,T,F,F)`, `(T,T,T,F,F)`, `(F,T,F,F,T)`, `(F,T,F,T,T)`). | LEAN4_CHECKED | [`lean4/EnactedProcessCalculus.lean`](lean4/EnactedProcessCalculus.lean) (`s3_group_laws`, `repS3_id`, `repS3_comp`, `repS3_orthogonal`, `signS3_nontrivial_hom_and_commutator_loss`, `enacted_interferometer_full_compatibility_and_gauge_invariance`, `enacted_interferometer_commutator_vs_shadow_and_mutant_rejection`, `five_way_transport_diagnostic_separation`); [`lean4/ClosedInterferometerRegge.lean`](lean4/ClosedInterferometerRegge.lean) (`plaquette_holonomy_regauge_conjugation`, `interferometer_reads_assigned_connection_and_phase_controls`) | Using non-bijective maps instead of `S_3`, decoupling process fields from readout, passing broken rep mutants, or colliding any of the `5` calculated transport signatures. |
| SD-05B <a id="sd-05b"></a> | Advance 4 (Exact 12-Dim `QSqrt2I` Replay, Semantic Mutants & Cone Calibration) — Full `12x12` `QSqrt2I` unitary/Heisenberg replay of `EnactedInterferometerProcess` across all `36` reversible `S_3 x S_3` regaugings and `1,296` four-vertex closed-loop `S_3^4` regaugings on assigned connections (`p_+ = 1/2` actual vs `1` shadow, `Z_F = -1`, plus connection-swap and `i`-phase controls in [`SD-08B`](#sd-08b)), rejection of 6-field and single-field semantic mutants, calculated 5-way `TransportWitness` diagnostics matching Lean identically, and `ConeIntervalCalibration` `dilate 2` / `t^4 - x^4` checks. | EXACT_PY_CHECKED | [`code/python/sustained_difference_calculus.py`](code/python/sustained_difference_calculus.py) (`test_advance4_and_5_enacted_process_transport_and_action`, `test_semantic_mutants_rejected`); [`code/python/closed_interferometer_regge_audit.py`](code/python/closed_interferometer_regge_audit.py) (`test_closed_interferometer_12d_and_1296_regaugings`) | Any `S_3 x S_3` or `S_3^4` regauging altering `p_+` or `Z_F`, any broken process mutant passing validation, or Lean/Python transport schema drift. |
| SD-06A <a id="sd-06a"></a> | Advance 5 (Formal Integer Stiffness Dichotomy) — On discrete `S_total(kappa) = (alpha/2)(kappa - kappa_0)^2 + g*kappa*tau + S_matter` over `Int`, nonzero stiffness `alpha > 0` makes any stationary integer `kappa` unique, requires divisibility for integer existence (`alpha = 2, kappa_0 = 0, g = 1, tau = 1 => 8k + 4 != 0` for all `k : Int`), and reproduces box Regge's `alpha = 0` dichotomy (`g*tau != 0` has no solution; `g*tau = 0` leaves all `kappa` degenerate; `OWE-10705`). | LEAN4_CHECKED | [`lean4/EnactedProcessCalculus.lean`](lean4/EnactedProcessCalculus.lean) (`coupled_stiffness_action_vs_zero_stiffness_degeneracy`) | Claiming `alpha > 0` ensures integer stationary existence without divisibility, or inflating scalar stiffness into 3+1D Einstein equations (`AB-SD-06`). |
| SD-06B <a id="sd-06b"></a> | Advance 5 (Scoped 3-Hinge Constrained Uniqueness Modulo `im B^T`, 4-Simplex `d^2 = 0` & Nonzero-Mass Scalar Species Ratio) — (a) On 3-hinge `MultiHingeReggeComplex` (`B = (1, 1, 1)`), linearized coboundary satisfies `bianchi (d0 phi) = 0`, positive-definite stiffness `alpha_i > 0` makes any existing Bianchi-stationary point unique (`BianchiStationary3`), and for `denom > 0` two matter loads share a constrained equilibrium iff `T_1 - T_2 in im B^T` (witnessed by unit-stiffness zero-reference loads `(0, 0, 0)` and `(1, 1, 1)` sharing constrained equilibrium `(0, 0, 0)`, whereas `T_1 - T_2 notin im B^T` forces `k_1 != k_2`); (b) the 10-hinge / 5-tetrahedron 4-simplex cochain operators satisfy `d_2 o d_1 = 0` in exact Python; (c) in the separate unconstrained scalar species model under explicit nonzero mass guards (`alpha > 0, tau != 0, m_a != 0, m_b != 0`, rejecting `m = 0`), equal mass-normalized shift `(kappa_0 - k_i^*)/m_i` holds (`ratEqNonzeroDen`) iff `g_a * m_b = g_b * m_a` (`1/2 = 1/2` at `g_a/m_a = g_b/m_b = 2/3, m_a = 3, m_b = 6` vs `1/200 != 1/2` at `m_b = 600`); and `OWE-10704` scale freedom (`s > 0`) and `OWE-10705` `alpha = 0` degeneracy remain intact. | LEAN4_CHECKED | [`lean4/ClosedInterferometerRegge.lean`](lean4/ClosedInterferometerRegge.lean) (`multi_hinge_bianchi_identity_and_stiffness_uniqueness`, `bianchi_im_bt_kernel_witness_and_load_distinguishability`, `multi_hinge_preserves_owe10704_scale_freedom_and_owe10705_zero_alpha_degeneracy`); [`code/python/closed_interferometer_regge_audit.py`](code/python/closed_interferometer_regge_audit.py); [`code/python/sustained_difference_calculus.py`](code/python/sustained_difference_calculus.py); [`docs/closed_interferometer_and_multi_hinge_regge.md`](docs/closed_interferometer_and_multi_hinge_regge.md) | Any violation of `bianchi (d0 phi) = 0`, claiming constrained equilibria distinguish loads differing inside `im B^T`, omitting nonzero mass guards (`m_a, m_b != 0`) on species ratios, or claiming discrete multi-hinge coupling selects bare Newton/Planck scales (`OWE-10704`, `AB-SD-06`). |
| SD-07 <a id="sd-07"></a> | Advance 6 — Participant continuity algebra, `4->2` equivariant pole split, & adverbial mode separation: branching fission `{(O, L), (O, R)}` is vacuously transitive, asymmetric, and not an equivalence relation, while every symmetric transitive extension forces `E(L, R)` (`512` relations checked in Python; `AB-SD-07`); post-merge origin recovery holds iff `ker(merge) <= ker(origin)` (`4/16` tables); `Fin 3` has `0/8` fixed-point-free (`0/27` total) involutions and `0/27` end-exchange-equivariant maps on `pathFill`, while (*task:* end-exchange-equivariant opposite-pole separation keeping Look-1 and Look-2 disjoint, plus `4->2` `(Bool, not)` reduction; *class:* finite report carriers `Fin 0..3`, `Bool x Bool` across `256` maps, and `Pole Bool -> Bool`; *cost:* carrier size `abs(R) >= 4` and explicit return-copy bit `ret : Bool`) fails on `abs(R) <= 3` (`0` disjoint witnesses), succeeds at `abs(R) = 4` (`16/256` equivariant: `8` disjoint + `8` single-orbit `4->2`), and yields `2` Look-1-anchored `4->2` `Bool` splitters `splitWithReturn(ret)` swapped by Look-2 pole flip (with `2/2` `Prod.snd` two-look junction recovery in `two_look_junction_uncurried_half_score_vs_carried_locus` reading a stipulated carried `Touch` bit while generating that bit from an independent cross-look event against a separately established target remains open as `EMPIRICAL_HYPOTHESIS` / Phase 2); token-only automata fail freshness separation (`0/32` total 2-state deterministic machines, `0/16` with fixed `s_0 = 0`) while locus-write mutation (`1` locus-ID bit for `2` loci + `1` writable stamp bit per locus) separates `(1, 2)`; freeze-thaw preserving private correlation diverges from destructive transcript reload; and binary scalar summaries collide at least two of `(livePerceive, internalRecall, captionRead)`. | LEAN4_CHECKED | [`lean4/EnactedProcessCalculus.lean`](lean4/EnactedProcessCalculus.lean) (`branching_fission_not_equivalence`, `merge_origin_recovery_iff_retained`, `report_copy_vs_fresh_use_occurrence`, `freeze_thaw_vs_transcript_reload_separation`, `scalar_summary_collides_adverbial_modes`); [`lean4/ContinuingCorrectionJunction.lean`](lean4/ContinuingCorrectionJunction.lean) (`fin3_no_fixed_point_free_involution`, `fin3_census_27_8_4_0`, `bool_pair_256_equivariant_census`, `bool_pair_split_report_minimal_four_to_two`, `two_look_junction_uncurried_half_score_vs_carried_locus`); [`code/python/sustained_difference_calculus.py`](code/python/sustained_difference_calculus.py); [`code/python/continuing_correction_audit.py`](code/python/continuing_correction_audit.py) | Calling fission "non-transitive" instead of vacuously transitive and asymmetric, modeling fission as an equivalence relation, a `Fin 3` fixed-point-free involution or `abs(R) <= 3` disjoint equivariant split, omitting `ret : Bool` on `4->2` splitting, treating `Prod.snd`'s stipulated `Touch` bit as generated from an independent cross-look event, miscounting 2-state token machines, or recovering `3` modes in `2` values. |
| SD-08A <a id="sd-08a"></a> | Constitutive Enacted-Process Dark-Copy Frontier: whether active-maintenance `(Q, W, F)` enactment pairs with an independent constitutive or psychophysical law ruling out `Proposition 2`'s `U x {0}` dark copy without circular premises (`AB-SD-08`; PR #517 Gap 3 weighted-kernel `EnactedCarrierPi x Bool` product-lift trace invariance and `PiFactors <-> PiFullTraceInvariant` are checked in [`ManyShadowsUnifiedCarrier.lean`](lean4/ManyShadowsUnifiedCarrier.lean), confirming `EnactedCarrierPi`-factoring selective instruments preserve all multi-step adaptive branch weights across `true` and `false` while leaving the constitutive bridge open). | OPEN_BRIDGE | [`docs/sustained_witnessed_difference_program.md`](docs/sustained_witnessed_difference_program.md) Part I; [`docs/prop2_dark_copy_resolution.md`](docs/prop2_dark_copy_resolution.md); [`lean4/Prop2DarkCopyResolution.lean`](lean4/Prop2DarkCopyResolution.lean); [`lean4/ManyShadowsUnifiedCarrier.lean`](lean4/ManyShadowsUnifiedCarrier.lean) (`pi_kraus_product_lift_preserves_all_branch_weights`, `pi_kraus_factors_iff_full_selective_trace_invariant`); [`docs/many_shadows_one_primitive_model.md`](docs/many_shadows_one_primitive_model.md); [`packets/enacted_process_presentation_audit.yaml`](packets/enacted_process_presentation_audit.yaml) | Either an explicit non-circular constitutive bridge excluding `(u, 0)` or an accepted countermodel showing independence. |
| SD-08B <a id="sd-08b"></a> | Closed-Interferometer Holonomy Separation Under Assigned Connection, Connection-Swap & Connection-Erasure Controls, Carroll `95/512` Radial Boost Benchmark, `2x2` Thomas-Wigner Coboundary & `pi`-Phase Aliasing Fence: `ClosedInterferometerLoop` supplies leg kinematics, the `S_3` connection, and recombination phase as independent fields; under an assigned discrete connection and calibrated recombination phase, closing the 4-leg loop separates static-hold `V^2 = 1/2`-colliding `srBoostDiamondLoop` (`(3,4,5)` and `(5,12,13)` boosts, `dtau_loop = -16`, pure-coboundary `K = e`, `4*p_+ = 4`) from `grTidalPlaquetteLoop` (`dtau_loop = -2`, `[s_{01}, s_{12}] = c_{021} != e`, `4*p_+ = 2`) across all `6^4 = 1,296` four-vertex `S_3` regaugings, while diagnostic controls confirm `p_+` reads the assigned connection and phase (`SR` legs + tidal `conn` gives `p_+ = 1/2`; tidal legs + flat `conn` gives `p_+ = 1`; flat `conn` + phase `i` gives `p_+ = 1/2`) and erasing `conn` (`eraseConnection`) identifies `srBoostDiamondLoop` with `srLegsWithGrConnLoop` so neither holonomy nor `4*p_+` factors through `ErasedConnectionLoopRecord`; in `ds^2 = -N(ell)^2 dt^2 + d ell^2` over unit coordinate time `dt = 1`, the orthonormal-frame radial boost connection `N'(ell) dt` cancels on Rindler (`a - a = 0`) and equals `9/32 - 49/512 = 95/512 != 0` on Schwarzschild (`r_s = 1, N'(r) = 1/(2 r^2)` across `r_1 = 4/3, r_2 = 16/7`); contractible `2x2` grids over any `GroupLaw G` factor as pure vertex coboundaries (`SO^+(1,2)` Wigner `cos/sin = (40/41, -9/41)`); and `NoPiAlias` (*task:* separate `+a` from `-a` under `pi` sign inversion; *class:* tagged contrast readouts `(SignedContrast x T)` under fixed vs free two-frame selection; *score:* zero alias collisions) holds iff `a != .zero` and `(free = false \/ tag false != tag true)`. | LEAN4_CHECKED | [`lean4/ClosedInterferometerRegge.lean`](lean4/ClosedInterferometerRegge.lean) (`sr_boost_diamond_zero_curvature_holonomy`, `gr_tidal_plaquette_regauging_invariant`, `closed_loop_separates_sr_rindler_from_gr_tidal_across_all_vertex_regaugings`, `interferometer_reads_assigned_connection_and_phase_controls`, `erased_connection_loses_holonomy_and_detector_readout_recovery`, `carroll_radial_boost_rectangle_rindler_zero_vs_schwarzschild_95_512`, `thomas_wigner_flat_holonomy_factors_as_pure_coboundary`, `rindler_matches_single_edge_hold_not_tidal_2cell`, `tagged_pi_alias_and_orientation_boundary`); [`code/python/closed_interferometer_regge_audit.py`](code/python/closed_interferometer_regge_audit.py); [`docs/closed_interferometer_and_multi_hinge_regge.md`](docs/closed_interferometer_and_multi_hinge_regge.md); [`evidence/closed_interferometer_regge_receipt.json`](evidence/closed_interferometer_regge_receipt.json) | Claiming `ClosedInterferometerLoop` derives `S_3` transport from leg displacements without [`SD-08D`](#sd-08d), claiming holonomy or `p_+` factors through `eraseConnection`, any 4-vertex `S_3` regauging canceling `c_{021}` holonomy, misreporting Schwarzschild radial boost rectangle `95/512` or Wigner sine `-9/41`, or omitting frame-tag separation at `pi` when `free = true`. |
| SD-08C <a id="sd-08c"></a> | Continuum 3+1D Gravity & QFT Refinement Limit (`OWE-10706`): explicit 4-hinge sub-triangulation fans `refinementRA` (`[8,8,8,8]`) and `refinementRB` (`[4,8,12,8]`) share coarse plaquette projection `(8, 8)` and discrete `RefinementBianchi` yet diverge on bare quadratic curvature energy (`16 < 18` ticks^2; `1/64 < 9/512` turns^2) unless external UV regulator `Terms` (`terms R_A = 2 + terms R_B`, unreachable by coarse-only `f o coarseProject`) are supplied; recovering continuum 3+1D Einstein dynamics, diffeomorphism invariance, and interacting QFT remains open (`AB-SD-08`). | OPEN_BRIDGE | [`lean4/ClosedInterferometerRegge.lean`](lean4/ClosedInterferometerRegge.lean) (`refinements_share_coarse_holonomy_and_bianchi`, `refinements_diverge_on_quadratic_curvature_energy`); [`code/python/closed_interferometer_regge_audit.py`](code/python/closed_interferometer_regge_audit.py); [`docs/closed_interferometer_and_multi_hinge_regge.md`](docs/closed_interferometer_and_multi_hinge_regge.md); [`docs/sustained_witnessed_difference_program.md`](docs/sustained_witnessed_difference_program.md) Part I | Either a geometrically admissible continuum refinement measure and convergence derivation on explicit regulator `Terms` or a countermodel refuting convergence in the claimed family. |
| SD-08D <a id="sd-08d"></a> | Geometry-to-Transport Two-Arm Interferometer Derivation & Detector-Phase Calibration: deriving two-arm timelike frame and phase transport directly from Lorentzian/curved leg geometry (carrying the `95/512` radial orthonormal-frame boost-connection rectangle residual through two physical timelike interferometer arms without stipulating independent edge `S_3` labels) and independently calibrating recombination/detector phase. | OPEN_BRIDGE | [`lean4/ClosedInterferometerRegge.lean`](lean4/ClosedInterferometerRegge.lean) (`interferometer_reads_assigned_connection_and_phase_controls`, `erased_connection_loses_holonomy_and_detector_readout_recovery`, `carroll_radial_boost_rectangle_rindler_zero_vs_schwarzschild_95_512`); [`code/python/closed_interferometer_regge_audit.py`](code/python/closed_interferometer_regge_audit.py); [`docs/closed_interferometer_and_multi_hinge_regge.md`](docs/closed_interferometer_and_multi_hinge_regge.md) | Either a constructive geometry-to-connection derivation of two-arm transport and calibrated detector phase from metric/Regge leg data on explicit `Terms` or a countermodel obstructing unique transport lifting. |

**Anchor Lineage Note (<a id="sd-08"></a>`SD-08`):** Wave 7–9 composite row `SD-08` (`#sd-08`) is partitioned in Slice M2 into atomic rows [`SD-08A`](#sd-08a) (constitutive dark-copy frontier, `OPEN_BRIDGE`), [`SD-08B`](#sd-08b) (closed-interferometer holonomy separation under assigned connection + `95/512` radial boost rectangle benchmark, `LEAN4_CHECKED`), [`SD-08C`](#sd-08c) (`OWE-10706` 3+1D continuum limit, `OPEN_BRIDGE`), and [`SD-08D`](#sd-08d) (geometry-to-transport two-arm derivation & detector-phase calibration, `OPEN_BRIDGE`).

---

## Four-Point Claim Hygiene Summary

1. **What this ledger supports:** A complete, machine-validated `62`-row atomic unified claim register (`CH-01..12`, `CS-01`, `GR-01..09`, `PI-01..06` with `PI-02A/B/C` and `PI-03A/B`, `QP-01..05`, `SD-01..08D` with `SD-02A/B..SD-06A/B` and `SD-08A/B/C/D`, `UM-01..09` with `UM-06` and `UM-06A`: `5 REUSED`, `30 LEAN4_CHECKED`, `16 EXACT_PY_CHECKED`, `2 BENCHMARK`, `0 CANDIDATE`, `4 EMPIRICAL_HYPOTHESIS`, `5 OPEN_BRIDGE`) partitioning the consolidated Chalmers and Sustained Witnessed Difference manuscript across Wave-1 `Join1` (`M1b` `#523`, `M2` `#522`, `M5-Harness` `#521`, `ChalmersCore.lean`, and `WitnessedSecondEndErasure.lean`), Wave-2 Slice `M3` (`ManyShadowsUnifiedCarrier.lean`, operational `UM-06A`), and Wave-2 Slice `M4` (`QualiaThreeWayVerdict.lean`, upgrading `UM-06` on declared external four-pillar `Terms` and adding `CH-12` and `UM-09`) into exact epistemic statuses where every `LEAN4_CHECKED` row strictly matches its Lean theorem statements, every lower bound specifies `(task, comparison class, cost/score measure)`, and custody links preserve both `96` Reunion claims and `8` reconciled action-phase claims (`sources/qm_path_integral_projection/`).
2. **What this ledger does not support:** It does not upgrade prospective empirical studies (`CH-01`, `GR-08`, `QP-03`, `SD-04B`), synthetic `IssuedSchedule` custody fixtures, or independent cross-look `Touch` generation into performed live trials (`0` live human or hardware trials executed, and independently hardware/clock-anchored live schedule issuance stays open), does not treat `UM-02`'s narrowed three-policy fault identification and varying-warrant `repairFromAudit` witness as open-ended autonomous correction or phenomenal acquaintance, does not extrapolate four-pillar `UM-06` beyond its declared external `Terms` (`FirstPersonEncounterTerms` / `LocalGlobalObstructionSchema`) or promote open constitutive/continuum/transport bridges (`CH-11`, `UM-07`, `SD-08A`, `SD-08C`, `SD-08D`) into theorems (metaphysical selection among Forks A, B, and C stays open), does not resolve mainline `OWE-51` (`StandardP` vs `StandardNP` on clocked Turing machines), does not derive bare physical units (`OWE-10704`), and does not promote `experiments/chalmers/` files into mainline DAG nodes beyond already-landed `DER-16570` and `DER-16571`.
3. **The narrowest defensible claim:** Every mathematical, finite-automaton, closed-loop holonomy, 3-hinge discrete Regge, computation second-end erasure (`CS-01`), shared-core four-shadow `EnactedCarrierPi` (`UM-06A`), three-way Fork A/B/C exhaustion and `FirstPersonEncounterTerms` four-pillar closure (`CH-12`, `UM-09`, `UM-06`), and row-bound `IssuedSchedule` custody row in [`paper.md`](paper.md), [`docs/sustained_witnessed_difference_program.md`](docs/sustained_witnessed_difference_program.md), [`docs/continuing_correction_and_junction.md`](docs/continuing_correction_and_junction.md), [`docs/closed_interferometer_and_multi_hinge_regge.md`](docs/closed_interferometer_and_multi_hinge_regge.md), [`docs/preregistered_tabletop_execution_guide.md`](docs/preregistered_tabletop_execution_guide.md), [`docs/witnessed_second_end_computation_shadow.md`](docs/witnessed_second_end_computation_shadow.md), [`docs/many_shadows_one_primitive_model.md`](docs/many_shadows_one_primitive_model.md), and [`docs/qualia_three_way_verdict.md`](docs/qualia_three_way_verdict.md) resolves cleanly to its exact evidence tier—an offline-executable zero-float Python verifier, a standalone Lean `4.33.0` theorem within `{propext, Quot.sound}`, or a pinned mainline repository receipt—while prospective experiments and constitutive/continuum/transport bridges carry non-promotional status tags.
4. **The next test needed:** Run `py -3.12 experiments/chalmers/code/python/check_unified_package.py --verify-history` and `py -3.12 experiments/chalmers/code/python/run_chalmers_derivation_swarm.py --mode verify` across all `5/5` committed receipts (`m1b`, `m2`, `m5`, `m3`, `m4`) with `experiments/chalmers/runs/` absent to verify all `62` unified claim rows, all `96` preserved Reunion claim rows, all anchor/link bindings, and all `19` standalone Python and `13` Lean `4.33.0` checks offline.

```

## `experiments/chalmers_gr_sr_qm_qualia_review/Chalmers_Review_Receipts/Chalmers_Review_Receipts/sources/README(1).md`

- original: `experiments/chalmers_gr_sr_qm_qualia_review/Chalmers_Review_Receipts/Chalmers_Review_Receipts/sources/README(1).md`
- sha256: `47bbd748786c00897f009ff478fcf3ebfa0259125e045a14a3ee1d85dcc16a54`
- words: 1583

```markdown
# Chalmers Consolidation — Unified Experiment, Four-Pillar Synthesis, and Preserved Sources

**AuthorityEffect:** None.

## Experimental Scope and Mainline Promotion Status

Per [`../README.md`](../README.md), `experiments/chalmers/` is an **experimental research package**: nothing inside `experiments/` counts as a promoted repository result until promoted slice by slice into `dag/derivation_dag.json`, `lean4/`, or `code/rust/` with its committed receipt.

- **Already landed in mainline Omega Codex:** The legwise passage-clock calibration (`DER-16570`, [`../../lean4/Reasoning/EncounterClocks.lean`](../../lean4/Reasoning/EncounterClocks.lean)) and pre-review sealed testimony controls (`DER-16571`, [`../../lean4/Reasoning/EncounterTestimony.lean`](../../lean4/Reasoning/EncounterTestimony.lean)) are promoted mainline results documented in [`../../dag/derivations/integration/encounter_and_replay/README.md`](../../dag/derivations/integration/encounter_and_replay/README.md). Mainline theorems from `DER-01`, `DER-200`, `DER-333`, `DER-13002..13004`, `DER-14502`, `DER-15009` ([`FiniteCorrespondenceGate.lean`](../../lean4/WitnessedDifference/FiniteCorrespondenceGate.lean)), `DER-15020..15022`, `DER-15050`, and Rust suite `checks_g03::test_report_closure` are reused by reference (`REUSED` in [`paper_claim_ledger.md`](paper_claim_ledger.md)).
- **Experimental in this folder (pending author review):** The unified manuscript [`paper.md`](paper.md), unified four-stage protocol [`docs/unified_experiment_protocol.md`](docs/unified_experiment_protocol.md), four-pillar synthesis [`docs/ultimate_mystery_synthesis.md`](docs/ultimate_mystery_synthesis.md), six-advance sustained witnessed difference & presentation-independent action-phase program [`docs/sustained_witnessed_difference_program.md`](docs/sustained_witnessed_difference_program.md), Proposition 2 dark-copy resolution [`docs/prop2_dark_copy_resolution.md`](docs/prop2_dark_copy_resolution.md), Wave-1 `Join1` slice derivations (`M1b` [`docs/continuing_correction_and_junction.md`](docs/continuing_correction_and_junction.md), `M2` [`docs/closed_interferometer_and_multi_hinge_regge.md`](docs/closed_interferometer_and_multi_hinge_regge.md), `M5-Harness` [`docs/preregistered_tabletop_execution_guide.md`](docs/preregistered_tabletop_execution_guide.md)), shared kernel [`lean4/ChalmersCore.lean`](lean4/ChalmersCore.lean), exact zero-float Python verifiers under `code/python/`, bounded multi-provider swarm runners, retrievable Wave-1 bundle [`evidence/wave1_swarm_runs_bundle.tar.gz`](evidence/wave1_swarm_runs_bundle.tar.gz), and standalone Lean `4.33.0` modules under [`lean4/`](lean4/README.md).

---

## Package Entry Table

| To inspect | Start here |
| --- | --- |
| **Unified manuscript, claim register (`62` atomic rows), and history** | [`paper.md`](paper.md) · [`paper_claim_ledger.md`](paper_claim_ledger.md) · [`paper_change_log.md`](paper_change_log.md) |
| **Main Orbital-to-Pad Experiment (`M-ORB-PAD`) & Companion Arms (`C-CHAIN-GHZ`, `C-CHAIN-CUT`, `C-LOOP-RING`, `C-REUNION`, `C-RIM-FRESH`)** | [`docs/unified_experiment_protocol.md`](docs/unified_experiment_protocol.md) · [`code/python/unified_ghz_bell_probe.py`](code/python/unified_ghz_bell_probe.py) · [`evidence/unified_ghz_bell_probe_receipt.json`](evidence/unified_ghz_bell_probe_receipt.json) |
| **Ultimate Mystery Four-Pillar Synthesis (QM, GR, 6-rung Self-Awareness `M_refl`, Qualia, `N2`, `[a, a]` freshness)** | [`docs/ultimate_mystery_synthesis.md`](docs/ultimate_mystery_synthesis.md) · [`code/python/self_awareness_revision_audit.py`](code/python/self_awareness_revision_audit.py) · [`evidence/self_awareness_revision_audit_receipt.json`](evidence/self_awareness_revision_audit_receipt.json) |
| **Sustained Witnessed Difference & Action-Phase Program (Advances 1–6, Targets A–B, reconciled `PI-01..06`, `SD-01..08D`)** | [`docs/sustained_witnessed_difference_program.md`](docs/sustained_witnessed_difference_program.md) · [`code/python/sustained_difference_calculus.py`](code/python/sustained_difference_calculus.py) · [`evidence/sustained_difference_calculus_receipt.json`](evidence/sustained_difference_calculus_receipt.json) · [`packets/enacted_process_presentation_audit.yaml`](packets/enacted_process_presentation_audit.yaml) |
| **Proposition 2 Dark-Copy Boundary (`CH-11`, `UM-07`, `SD-08A`, `UMS-08`, Genesis Rung-8 disambiguation)** | [`docs/prop2_dark_copy_resolution.md`](docs/prop2_dark_copy_resolution.md) · [`code/python/prop2_dark_copy_audit.py`](code/python/prop2_dark_copy_audit.py) · [`code/python/run_prop2_dark_copy_swarm.py`](code/python/run_prop2_dark_copy_swarm.py) · [`evidence/prop2_dark_copy_audit_receipt.json`](evidence/prop2_dark_copy_audit_receipt.json) · [`evidence/prop2_dark_copy_swarm_receipt.json`](evidence/prop2_dark_copy_swarm_receipt.json) |
| **Wave-10 M1b Continuing Correction, `4 -> 2` Split & Two-Look Junction (`UM-02`, `SD-07`, `CH-01`; PR `#523`)** | [`docs/continuing_correction_and_junction.md`](docs/continuing_correction_and_junction.md) · [`lean4/ContinuingCorrectionJunction.lean`](lean4/ContinuingCorrectionJunction.lean) · [`code/python/continuing_correction_audit.py`](code/python/continuing_correction_audit.py) · [`evidence/continuing_correction_audit_receipt.json`](evidence/continuing_correction_audit_receipt.json) · [`evidence/m1b_twolook_junction_swarm_receipt.json`](evidence/m1b_twolook_junction_swarm_receipt.json) |
| **Wave-10 M2 Closed-Interferometer SR vs. GR Holonomy & Multi-Hinge Regge (`SD-06B`, `SD-08A..D`, `OWE-10704..10706`; PR `#522`)** | [`docs/closed_interferometer_and_multi_hinge_regge.md`](docs/closed_interferometer_and_multi_hinge_regge.md) · [`lean4/ClosedInterferometerRegge.lean`](lean4/ClosedInterferometerRegge.lean) · [`code/python/closed_interferometer_regge_audit.py`](code/python/closed_interferometer_regge_audit.py) · [`evidence/closed_interferometer_regge_receipt.json`](evidence/closed_interferometer_regge_receipt.json) · [`evidence/m2_sr_gr_holonomy_swarm_receipt.json`](evidence/m2_sr_gr_holonomy_swarm_receipt.json) |
| **Wave-10 M5-Harness `IssuedSchedule`-Bound Preregistered Tabletop & `DER-16571` Seal Suite (`0` live trials; PR `#521`)** | [`docs/preregistered_tabletop_execution_guide.md`](docs/preregistered_tabletop_execution_guide.md) · [`lean4/PreregisteredTabletopSeal.lean`](lean4/PreregisteredTabletopSeal.lean) · [`code/python/preregistered_tabletop_harness.py`](code/python/preregistered_tabletop_harness.py) · [`evidence/preregistered_tabletop_harness_receipt.json`](evidence/preregistered_tabletop_harness_receipt.json) · [`evidence/m5_tabletop_seal_harness_swarm_receipt.json`](evidence/m5_tabletop_seal_harness_swarm_receipt.json) |
| **Wave-10 Computation Shadow — Witnessed Second-End Erasure & Grammar-vs-Charge `Terms` Independence (`CS-01`, `OWE-51` open)** | [`docs/witnessed_second_end_computation_shadow.md`](docs/witnessed_second_end_computation_shadow.md) · [`lean4/WitnessedSecondEndErasure.lean`](lean4/WitnessedSecondEndErasure.lean) · [`code/python/witnessed_second_end_audit.py`](code/python/witnessed_second_end_audit.py) · [`evidence/witnessed_second_end_audit_receipt.json`](evidence/witnessed_second_end_audit_receipt.json) |
| **Wave-2 M3 "Many Shadows, One Primitive Model" — Unified Carrier `Π` / `EnactedCarrierPi` (`UM-06A`)** | [`docs/many_shadows_one_primitive_model.md`](docs/many_shadows_one_primitive_model.md) · [`lean4/ManyShadowsUnifiedCarrier.lean`](lean4/ManyShadowsUnifiedCarrier.lean) · [`code/python/many_shadows_unified_carrier.py`](code/python/many_shadows_unified_carrier.py) · [`evidence/many_shadows_unified_carrier_receipt.json`](evidence/many_shadows_unified_carrier_receipt.json) · [`evidence/m3_unified_carrier_pi_swarm_receipt.json`](evidence/m3_unified_carrier_pi_swarm_receipt.json) · [`evidence/m3_swarm_runs_bundle.tar.gz`](evidence/m3_swarm_runs_bundle.tar.gz) |
| **Wave-2 M4 Three-Way Qualia / Dark-Copy Verdict & 4th-Pillar Closure (`CH-12`, `UM-09`, `UM-06`, preserving `OPEN_BRIDGE` on `CH-11`, `UM-07`, `SD-08A/C/D`)** | [`docs/qualia_three_way_verdict.md`](docs/qualia_three_way_verdict.md) · [`lean4/QualiaThreeWayVerdict.lean`](lean4/QualiaThreeWayVerdict.lean) · [`code/python/qualia_three_way_verdict_audit.py`](code/python/qualia_three_way_verdict_audit.py) · [`evidence/qualia_three_way_verdict_receipt.json`](evidence/qualia_three_way_verdict_receipt.json) · [`evidence/m4_dark_copy_fork_swarm_receipt.json`](evidence/m4_dark_copy_fork_swarm_receipt.json) · [`evidence/m4_swarm_runs_bundle.tar.gz`](evidence/m4_swarm_runs_bundle.tar.gz) |
| **Monograph Completion Plan, Shared `ChalmersCore.lean`, Retrievable Swarm Bundles & `#524` Preflight Gate** | [`docs/monograph_completion_plan.md`](docs/monograph_completion_plan.md) · [`lean4/ChalmersCore.lean`](lean4/ChalmersCore.lean) · [`code/python/test_review_524_preflight.py`](code/python/test_review_524_preflight.py) · [`evidence/wave1_swarm_runs_bundle.tar.gz`](evidence/wave1_swarm_runs_bundle.tar.gz) · [`evidence/m3_swarm_runs_bundle.tar.gz`](evidence/m3_swarm_runs_bundle.tar.gz) · [`evidence/m4_swarm_runs_bundle.tar.gz`](evidence/m4_swarm_runs_bundle.tar.gz) · [`code/python/run_chalmers_derivation_swarm.py`](code/python/run_chalmers_derivation_swarm.py) · [`code/python/promote_verified_swarm_packets.py`](code/python/promote_verified_swarm_packets.py) · [`manifests/m1b_swarm_manifest.json`](manifests/m1b_swarm_manifest.json) · [`manifests/m2_sr_gr_holonomy_manifest.json`](manifests/m2_sr_gr_holonomy_manifest.json) · [`manifests/m3_unified_carrier_pi_manifest.json`](manifests/m3_unified_carrier_pi_manifest.json) · [`manifests/m4_dark_copy_fork_manifest.json`](manifests/m4_dark_copy_fork_manifest.json) · [`manifests/m5_tabletop_harness_manifest.json`](manifests/m5_tabletop_harness_manifest.json) |
| **Standalone Lean `4.33.0` formalizations (`292` theorems across `13` files in `{propext, Quot.sound}`)** | [`lean4/README.md`](lean4/README.md) · [`lean4/ChalmersCore.lean`](lean4/ChalmersCore.lean) · [`lean4/UnifiedPullbackObstruction.lean`](lean4/UnifiedPullbackObstruction.lean) · [`lean4/GhzBellSeparation.lean`](lean4/GhzBellSeparation.lean) · [`lean4/ReflectiveRevisionBoundary.lean`](lean4/ReflectiveRevisionBoundary.lean) · [`lean4/EnactedProcessCalculus.lean`](lean4/EnactedProcessCalculus.lean) · [`lean4/Prop2DarkCopyResolution.lean`](lean4/Prop2DarkCopyResolution.lean) · [`lean4/ContinuingCorrectionJunction.lean`](lean4/ContinuingCorrectionJunction.lean) · [`lean4/ClosedInterferometerRegge.lean`](lean4/ClosedInterferometerRegge.lean) · [`lean4/PreregisteredTabletopSeal.lean`](lean4/PreregisteredTabletopSeal.lean) · [`lean4/WitnessedSecondEndErasure.lean`](lean4/WitnessedSecondEndErasure.lean) · [`lean4/ManyShadowsUnifiedCarrier.lean`](lean4/ManyShadowsUnifiedCarrier.lean) · [`lean4/QualiaThreeWayVerdict.lean`](lean4/QualiaThreeWayVerdict.lean) · [`sources/qm_path_integral_projection/lean4/FiniteProjection.lean`](sources/qm_path_integral_projection/lean4/FiniteProjection.lean) · [`evidence/unified_lean4_receipt.json`](evidence/unified_lean4_receipt.json) |
| **Mainline & preserved Rust controls** | [`code/rust/README.md`](code/rust/README.md) · [`sources/gerunds_reunion_astra/code/rust/tests/README.md`](sources/gerunds_reunion_astra/code/rust/tests/README.md) |
| **Red-team antibody catalog (`60` failure modes) & PFP review record** | [`docs/antibody_catalog.md`](docs/antibody_catalog.md) · [`reviews/README.md`](reviews/README.md) · [`packets/chalmers_stalk_adversary.yaml`](packets/chalmers_stalk_adversary.yaml) · [`packets/ultimate_mystery_four_pillar_audit.yaml`](packets/ultimate_mystery_four_pillar_audit.yaml) · [`packets/enacted_process_presentation_audit.yaml`](packets/enacted_process_presentation_audit.yaml) · [`packets/prop2_dark_copy_escapes.yaml`](packets/prop2_dark_copy_escapes.yaml) · [`packets/prop2_dark_copy_adversary.yaml`](packets/prop2_dark_copy_adversary.yaml) |
| **Preserved v1 calculators & notes** | [`code/python/verify_paper.py`](code/python/verify_paper.py) · [`code/python/correction_carriers.py`](code/python/correction_carriers.py) · [`code/python/classical_control.py`](code/python/classical_control.py) · [`docs/correction_carriers.md`](docs/correction_carriers.md) · [`docs/Chalmers_condensed.md`](docs/Chalmers_condensed.md) |
| **Byte-preserved consolidated source archives (`c609ca44...` & `cb6c5f298...`)** | [`sources/chalmers_v1/paper_v1.md`](sources/chalmers_v1/paper_v1.md) · [`sources/gerunds_reunion_astra/README.md`](sources/gerunds_reunion_astra/README.md) · [`sources/qm_path_integral_projection/paper.md`](sources/qm_path_integral_projection/paper.md) · [`sources/qualia_qm_gr_probe/task2_answer.md`](sources/qualia_qm_gr_probe/task2_answer.md) · [`sources/qualia_qm_gr_probe/thought_experience_research_dossier_v2.md`](sources/qualia_qm_gr_probe/thought_experience_research_dossier_v2.md) |
| **Single offline package gate & master receipt** | [`code/python/check_unified_package.py`](code/python/check_unified_package.py) · [`evidence/unified_package_receipt.json`](evidence/unified_package_receipt.json) |

**Relocated Archival Link Adapter (`sources/qm_path_integral_projection/paper.md`):** To preserve exact Git blob parity with commit `cb6c5f298`, [`sources/qm_path_integral_projection/paper.md`](sources/qm_path_integral_projection/paper.md) is kept unmodified; its two pre-relocation relative links map from `experiments/chalmers/` to [`projection_obstruction.md`](../../atlas/archive/080_projection_obstruction/010_projection_obstruction/projection_obstruction.md) (archived line 46) and [`paper.md`](paper.md) (archived line 62; see [`docs/sustained_witnessed_difference_program.md`](docs/sustained_witnessed_difference_program.md) §2.2).

---

## Wave-1 `Join1` Baseline & Inherited `M3` Scope Contract (`UM-06A` vs `UM-06`)

Wave-2 Slice **`M3`** (`feat/chalmers-m3-unified-carrier-pi`) branches directly from `feat/chalmers-wave1-join1`, compiles against shared [`lean4/ChalmersCore.lean`](lean4/ChalmersCore.lean) (`Chalmers.Core.EnactedCarrierPi` & `PiShadowTerms`), targets operational [`UM-06A`](paper_claim_ledger.md#um-06a) (keeping [`UM-06`](paper_claim_ledger.md#um-06) at `CANDIDATE` until `M4` maps the Qualia stalk/acquaintance clause), and inherits strictly [`docs/monograph_completion_plan.md`](docs/monograph_completion_plan.md):

1. **From `M1b` (`#523`):** Fault identification (`selfAudit`) over the 3-policy family `{direct, inverted, faultZ}` + finite `24`-trial varying-warrant `repairFromAudit` (`24/24` vs `12/24` always-`direct`), `4->2` equivariant split minimality (`|R| >= 4`, `ret : Bool`), `1/2` uncarried two-look ceiling (`Prod.snd` reading a stipulated `Touch` bit), and generic `U × Bool` product-lift trace invariance; open-ended external-warrant adaptation and independent cross-look event recording stay open.
2. **From `M2` (`#522`):** Closed-loop holonomy separation across all `1,296` vertex `S_3` regaugings under an assigned discrete connection and calibrated recombination phase (with connection-swap/`i`-phase controls, connection-erasure non-recovery `erased_connection_loses_holonomy_and_detector_readout_recovery`, and Wigner `(40/41, -9/41)`), Carroll `95/512` Schwarzschild vs `0` Rindler radial boost-connection rectangle benchmark, and 3-hinge Bianchi uniqueness modulo `im B^T` (`(0,0,0)` vs `(1,1,1)` witness, 4-simplex `d^2 = 0`, nonzero-mass `m_A, m_B != 0` scalar species ratio); geometry-derived two-arm transport & detector-phase calibration ([`SD-08D`](paper_claim_ledger.md#sd-08d)) and `3+1D` continuum convergence ([`SD-08C`](paper_claim_ledger.md#sd-08c)) stay open.
3. **From `M5-Harness` (`#521`):** Synthetic `IssuedSchedule`-bound commitment custody and hostile-regression checks `R1`–`R7` (row-bound `computeIssuedScheduleDigest` recomputation, non-empty row-derived arm conditions, full anchor metadata digest recomputation, valid `cannotTell` retained in denominator `N`, mandatory `SD-04B` replay trace, singleton `n = 1` covariance rejection, `>= 2`-condition cell occupancy); independently hardware/clock-anchored live schedule issuance and live human/hardware trials (`0` live trials claimed) stay open (`EMPIRICAL_HYPOTHESIS`).

---

## Offline Reproduction Commands

Run from the repository root (`c:\Users\a343o\source\repos\omega_codex`) with Python `3.12` and standalone Lean `4.33.0` on `PATH` (zero network calls; zero `runs/` directory required; direct `lean` invocation, never `lake build`):

``​`powershell
# 1. Run the complete read-only offline package gate (including Git blob & tar.gz swarm bundle verification)
py -3.12 experiments/chalmers/code/python/check_unified_package.py --verify-history

# 2. Verify all 5 Wave-1 + M3 + M4 swarm receipts directly from tracked tar.gz bundles
py -3.12 experiments/chalmers/code/python/run_chalmers_derivation_swarm.py --mode verify --receipt experiments/chalmers/evidence/m1b_twolook_junction_swarm_receipt.json
py -3.12 experiments/chalmers/code/python/run_chalmers_derivation_swarm.py --mode verify --receipt experiments/chalmers/evidence/m2_sr_gr_holonomy_swarm_receipt.json
py -3.12 experiments/chalmers/code/python/run_chalmers_derivation_swarm.py --mode verify --receipt experiments/chalmers/evidence/m5_tabletop_seal_harness_swarm_receipt.json
py -3.12 experiments/chalmers/code/python/run_chalmers_derivation_swarm.py --mode verify --receipt experiments/chalmers/evidence/m3_unified_carrier_pi_swarm_receipt.json
py -3.12 experiments/chalmers/code/python/run_chalmers_derivation_swarm.py --mode verify --receipt experiments/chalmers/evidence/m4_dark_copy_fork_swarm_receipt.json

# 3. Individual exact zero-float Python verifiers
py -3.12 experiments/chalmers/code/python/unified_ghz_bell_probe.py -v
py -3.12 experiments/chalmers/code/python/self_awareness_revision_audit.py -v
py -3.12 experiments/chalmers/code/python/sustained_difference_calculus.py -v
py -3.12 experiments/chalmers/code/python/prop2_dark_copy_audit.py -v
py -3.12 experiments/chalmers/code/python/continuing_correction_audit.py -v
py -3.12 experiments/chalmers/code/python/closed_interferometer_regge_audit.py -v
py -3.12 experiments/chalmers/code/python/preregistered_tabletop_harness.py -v
py -3.12 experiments/chalmers/code/python/witnessed_second_end_audit.py -v
py -3.12 experiments/chalmers/code/python/many_shadows_unified_carrier.py -v
py -3.12 experiments/chalmers/code/python/qualia_three_way_verdict_audit.py -v
py -3.12 experiments/chalmers/code/python/test_review_524_preflight.py -v
py -3.12 experiments/chalmers/code/python/run_prop2_dark_copy_swarm.py --verify-receipt

# 4. Preserved v1, Reunion, and relocated qm_path_integral_projection Python suites
py -3.12 experiments/chalmers/code/python/verify_paper.py -v
py -3.12 experiments/chalmers/code/python/correction_carriers.py
py -3.12 experiments/chalmers/code/python/classical_control.py
py -3.12 experiments/chalmers/sources/gerunds_reunion_astra/code/python/replay.py
py -3.12 -m unittest discover -s experiments/chalmers/sources/gerunds_reunion_astra/code/python -p "test_*.py" -v
py -3.12 experiments/chalmers/sources/gerunds_reunion_astra/tools/check_paper.py --verify-history
py -3.12 -m unittest discover -s experiments/chalmers/sources/qm_path_integral_projection/code/tests -v

# 5. Direct standalone Lean 4.33.0 kernel checks (do NOT run lake build)
lean experiments/chalmers/lean4/ChalmersCore.lean
lean experiments/chalmers/lean4/UnifiedPullbackObstruction.lean
lean experiments/chalmers/lean4/GhzBellSeparation.lean
lean experiments/chalmers/lean4/ReflectiveRevisionBoundary.lean
lean experiments/chalmers/lean4/EnactedProcessCalculus.lean
lean experiments/chalmers/lean4/Prop2DarkCopyResolution.lean
lean experiments/chalmers/lean4/ContinuingCorrectionJunction.lean
lean experiments/chalmers/lean4/ClosedInterferometerRegge.lean
lean experiments/chalmers/lean4/PreregisteredTabletopSeal.lean
py -3.12 experiments/chalmers/code/python/check_unified_package.py --lean-module experiments/chalmers/lean4/WitnessedSecondEndErasure.lean
py -3.12 experiments/chalmers/code/python/check_unified_package.py --lean-module experiments/chalmers/lean4/ManyShadowsUnifiedCarrier.lean
py -3.12 experiments/chalmers/code/python/check_unified_package.py --lean-module experiments/chalmers/lean4/QualiaThreeWayVerdict.lean
lean experiments/chalmers/sources/qm_path_integral_projection/lean4/FiniteProjection.lean
``​`

To regenerate [`evidence/unified_lean4_receipt.json`](evidence/unified_lean4_receipt.json) and [`evidence/unified_package_receipt.json`](evidence/unified_package_receipt.json) after an authorized edit, pass `--write-lean-receipt --write-receipt`:

``​`powershell
py -3.12 experiments/chalmers/code/python/check_unified_package.py --write-lean-receipt --write-receipt --verify-history
``​`

---

## Four-Point Claim Hygiene Summary

1. **What this package supports:** One self-contained, offline-verifiable consolidation of the Chalmers no-zombie manuscript, the Reunion / Living Decision encounter archive, the Qualia–QM–GR research dossier, the relocated `qm_path_integral_projection` action-phase note (`7` byte-preserved files at `cb6c5f298`), the Wave 7–8 Sustained Witnessed Difference Program, the Wave 9 Proposition 2 dark-copy resolution, the Wave-1 `Join1` integration (`M1b` `#523`, `M2` `#522`, `M5-Harness` `#521`, `ChalmersCore.lean`, `WitnessedSecondEndErasure.lean` `CS-01`, and `wave1_swarm_runs_bundle.tar.gz`), Wave-2 Slice `M3` (`ManyShadowsUnifiedCarrier.lean`, `many_shadows_unified_carrier.py`, `many_shadows_one_primitive_model.md`, and `m3_swarm_runs_bundle.tar.gz`, promoting operational `UM-06A` to `LEAN4_CHECKED`), and Wave-2 Slice `M4` (`QualiaThreeWayVerdict.lean`, `qualia_three_way_verdict_audit.py`, `qualia_three_way_verdict.md`, and `m4_swarm_runs_bundle.tar.gz`, adding `CH-12` and `UM-09` and upgrading `UM-06` on declared external four-pillar `Terms`), backed by `19` offline Python suites (`12` AST zero-float verifiers including explicit semantic-mutant, `R1`–`R7` schedule-custody, second-end erasure, four-shadow `EnactedCarrierPi` replay, Fork A/B/C verdict & `1,554`-model `FiniteCarrierBase` checks, PR `#547` review regressions, and `#524` preflight checks), `292` standalone Lean `4.33.0` theorems (`286` in `{propext, Quot.sound}` via `import Init` / `import ChalmersCore` across `12` modules plus `6` preserved in `FiniteProjection.lean`), `60` structured antibodies, and `62` machine-checked atomic unified claim rows on declared terms (`0 CANDIDATE`).
2. **What this package does not support:** It contains no performed live human psychophysical or relativistic flight measurements (`0` live trials claimed, with independently anchored live schedule issuance remaining open), does not treat experimental `experiments/chalmers/` files as promoted mainline DAG results beyond `DER-16570` and `DER-16571`, does not resolve mainline `OWE-51` (`StandardP` vs `StandardNP` on clocked Turing machines), does not resolve metaphysical selection among Forks A, B, and C (`CH-11`, `UM-07`, and `SD-08A` stay `OPEN_BRIDGE`, and `UM-06` holds strictly on declared external `FirstPersonEncounterTerms` / `LocalGlobalObstructionSchema`), does not derive open-ended autonomous correction beyond the 3-policy family, independent cross-look `Touch` generation, geometry-derived two-arm transport (`SD-08D`), bare physical scales (`OWE-10704`), or 3+1D continuum gravity/QFT (`OWE-10706`), and does not close the constitutive zombie bridge (`SD-08A`) by physical predictions alone.
3. **The narrowest defensible claim:** Every file (`92` tracked package files), digest, relative link, claim anchor, lexicon guard, zero-float AST invariant, definitional parity check (`ChalmersCore.lean`), bundled Wave-1 + `M3` + `M4` swarm artifact (`54 + 21 + 21 = 96` files), Python test suite, relocated historical blob (`c609ca44...` and `cb6c5f298...`), and standalone Lean `4.33.0` theorem in `experiments/chalmers/` is verified offline on a clean checkout (`runs/` absent) by `check_unified_package.py --verify-history` against [`evidence/unified_package_receipt.json`](evidence/unified_package_receipt.json).
4. **The next test needed:** Author review of Wave-2 Slice `M4` (`feat/chalmers-m4-qualia-verdict`, `CH-12`, `UM-09`, `UM-06`) ahead of tabletop execution (`M5`) and mainline graduation (`M6`).

```

## `experiments/chalmers_gr_sr_qm_qualia_review/Chalmers_Review_Receipts/Chalmers_Review_Receipts/sources/README(2).md`

- original: `experiments/chalmers_gr_sr_qm_qualia_review/Chalmers_Review_Receipts/Chalmers_Review_Receipts/sources/README(2).md`
- sha256: `20ac99bf555aa52c0a0d3677d8ff26820f0fedb301b2d79bb046975c95fc232e`
- words: 4945

```markdown
# Lean 4 Formalizations for the Unified Chalmers Experiment

This directory contains twelve standalone Lean `4.33.0` modules (`import Init` / `import ChalmersCore` only, zero external dependencies, zero `sorry`, zero custom `axiom` declarations, zero `Classical.choice`, with ephemeral `ChalmersCore.olean` `LEAN_PATH` precompilation exercised by [`WitnessedSecondEndErasure.lean`](WitnessedSecondEndErasure.lean), [`ManyShadowsUnifiedCarrier.lean`](ManyShadowsUnifiedCarrier.lean), and [`QualiaThreeWayVerdict.lean`](QualiaThreeWayVerdict.lean)) plus the byte-preserved action-phase source [`FiniteProjection.lean`](../sources/qm_path_integral_projection/lean4/FiniteProjection.lean) (`import Std`, `6` theorems), checking the structural, algebraic, transport, closed-loop holonomy, discrete Regge, continuity, finite-automaton, computation second-end erasure (`CS-01`), shared-core `EnactedCarrierPi` four-shadow enactment (`UM-06A`), conditional Fork A/B/C verdict & `UM-06` Qualia fourth-pillar stalk mapping (`CH-12`, `UM-09`, `UM-06`), and row-bound `IssuedSchedule` custody claims of the consolidated Chalmers folder on their declared terms alongside links to the preserved Reunion Lean modules under [../sources/gerunds_reunion_astra/lean4/](../sources/gerunds_reunion_astra/lean4/README.md).

## Standalone Wave 2C–10 Modules

Compile each file directly with `lean` from the repository root (no `lake build` required):

``​`powershell
lean --version
lean experiments/chalmers/lean4/ChalmersCore.lean
lean experiments/chalmers/lean4/UnifiedPullbackObstruction.lean
lean experiments/chalmers/lean4/GhzBellSeparation.lean
lean experiments/chalmers/lean4/ReflectiveRevisionBoundary.lean
lean experiments/chalmers/lean4/EnactedProcessCalculus.lean
lean experiments/chalmers/lean4/Prop2DarkCopyResolution.lean
lean experiments/chalmers/lean4/ContinuingCorrectionJunction.lean
lean experiments/chalmers/lean4/ClosedInterferometerRegge.lean
lean experiments/chalmers/lean4/PreregisteredTabletopSeal.lean
py -3.12 experiments/chalmers/code/python/check_unified_package.py --lean-module experiments/chalmers/lean4/WitnessedSecondEndErasure.lean
py -3.12 experiments/chalmers/code/python/check_unified_package.py --lean-module experiments/chalmers/lean4/ManyShadowsUnifiedCarrier.lean
py -3.12 experiments/chalmers/code/python/check_unified_package.py --lean-module experiments/chalmers/lean4/QualiaThreeWayVerdict.lean
lean experiments/chalmers/sources/qm_path_integral_projection/lean4/FiniteProjection.lean
``​`

| Module | Namespace | Public Theorems | Axiom Footprint | Scope Checked on Declared Terms |
| --- | --- | ---: | --- | --- |
| [ChalmersCore.lean](ChalmersCore.lean) | `Chalmers.Core` | 5 | `[]` (2), `[propext]` (3) | Shared Wave 2C–10 kernel (`GaussInt`, `GVec4`, `GMat4`, `QSqrt2`, `QSqrt2I`, `Matrix`, `S3`, `PhaseMu4`, `Vec3`, `EnactedInterferometerProcess`, `Mealy`, `ReflMode`, `ReflInput`, `ReflState9`, `mRefl`, `Pullback`, `CompatibleNullLift`, `FactorsThrough`, `Dist`, `AdaptiveProtocol`, `runKernel` verified token-identical to Wave 2C–9 modules by `check_core_definitional_parity()`), `LocalGlobalObstructionSchema` (`core_schema_fiber_constancy_iff`), `core_mRefl_108_transition_count`, canonical `M3` carrier `EnactedCarrierPi` + `PiShadowTerms` + `projectQM`/`projectSR`/`projectGR`/`projectMind` + `ErasedConnectionLoopRecord` (`core_enacted_carrier_pi_shadow_commutation_and_erasure`, `UM-06A`), and shared `M4` verdict types (`PublicOperationalTracePi`, `IsBijection`, `ConstitutiveBridgeCandidate` + `PubliclyGrounded`/`NonCircularTerms`/`ExcludesTwoStateComparator`/`SurvivesNTBijection`/`AllNullQuantified`, `IntrinsicBundleLift`, `isEnactedReflectivePi`, `FirstPersonEncounterTerms`, `QualiaShadowView`, `piPublicTraceObstruction`, `piEncounterTermsObstruction`, `core_publicly_grounded_bridge_preserves_null_lifts`, `core_qualia_stalk_schema_and_encounter_terms`). |
| [UnifiedPullbackObstruction.lean](UnifiedPullbackObstruction.lean) | `Chalmers.UnifiedPullbackObstruction` | 19 | `[]` (16), `[propext]` (3) | Pointwise pullback `Pullback U V X r s` no-null-lift equivalence (`¬ CompatibleNullLift r s nullSet u ↔ ¬ InImage s nullSet (r u)`) plus inhabited conscious pullback witnesses for both null-coexistence and null-exclusion (`finite_inhabited_pullback_coexistence_and_exclusion`); fixed-history counterpart and global fiber-disjointness equivalences (`FiberDisjointImages q e` iff predicate extractor on `U`, and constructive `Bool` extractor on `Fin n` without `Classical.choice`); Proposition 2 dark-copy extension `U × Bool` preserving outcome-trace distributions across all finite adaptive stochastic and deterministic intervention protocols; `QOrder` strict mirroring (`StrictMirroring`) non-collapse (`phi o ≠ ord.bot`) vs weak monotonicity constant-`bot` collapse on the `"glowed"` word-revision contrast (`wordRevisionTrial`, modeling lexical withdrawal of a word rather than bodily or actuator withdrawal); and `presence_premise_boundary_separation` separating physical rating inequality `v c < v o` and duplicated verbal presence assertions from `PresenceBridge`. |
| [GhzBellSeparation.lean](GhzBellSeparation.lean) | `Chalmers.GhzBellSeparation` | 39 | `[]` (23), `[propext]` (10), `[propext, Quot.sound]` (6) | Exhaustive 32-strategy check of PR #444 GHZ parity conditions matched to `D = (Z - X)/√2` (`strategyWins s ≤ 3`, attained at `3`, contrasted with strict two-hop sequential probe signaling `A → B → C` on fixed/source-carried `s` in `strict_two_hop_probe_wins_all_four`, blocked two-hop reduction `blocked_two_hop_probe_reduces_to_local_bound`, and `s`-blind sequential probe ceiling `6/8 = 3/4` when fair `s` is routed strictly to the future interlock in `s_blind_two_hop_probe_bounded_by_three_quarters`); non-negative integer and `Nat` convex-mixture bounds (`4 * totalWins ≤ 3 * totalWeight`); exact ordered ring `QSqrt2`; operator-level derivation of ideal (`η = 1`) GHZ quantum win numerator `(5 + √2)/8`, `s`-indexed branch parity preservation vs unconditioned `s`-mixture dephasing `(10 + √2)/16 < 3/4`, and three-site detector-loss replay under deterministic `0` fallback (`483/800 + 1539√2/16000 < 3/4` at `η = 9/10` for both `s`, threshold bracket `0.918195 < η_* < 0.918196` in `ghz_deterministic_zero_fallback_loss_reversal_and_threshold`, plus arbitrary asymmetric site weights `(η_A, miss_A, η_B, miss_B, η_C, miss_C)` closed-form and cue-sign invariance in `ghz_asymmetric_zero_fallback_closed_form_and_cue_invariance`); exact `(Z_A, Z_B, X_C)` cue-sign erasure at `τ = 4` (`ghz_zzx_setting_erases_cue_sign`); hidden-cut clock hierarchy `3/4 < (2 + √2)/4 < 4/4` plus zero cue-bias from the cut label alone; missed-click fallback comparison showing deterministic `+1` adds `+2(1 - η)²` (`+0.02` at `η = 9/10` on the flat clock) whereas independent fair local fallback scales by `η_A η_B` (`0` on the flat clock, `missed_click_fallback_offset_vs_fair_attenuation`); and explicit `64`-branch outcome-independent loss factorization (`outcomeIndepFairFallbackSum`) vs both the click-on-`+` and pairwise-independent XOR state-dependent-loss countermodels (`E_ideal = 0`, independent `1/2` click rates, `E_rec = 1/4 ≠ 0` in `state_dependent_loss_breaks_fair_fallback_attenuation`). |
| [ReflectiveRevisionBoundary.lean](ReflectiveRevisionBoundary.lean) | `Chalmers.ReflectiveRevisionBoundary` | 29 | `[]` (24), `[propext]` (4), `[propext, Quot.sound]` (1) | Exact 4-packet policy census `(16, 4, 2, 1)` isolating `(x, _z) ↦ x` and 4-entry `lookupTable` mimic; 8-packet `(p, g, c)` reset collision, constructive 1-bit exclusion, 2-bit sufficiency, and `(2, 4, 8)` signature counts; Rung 4 minimal `2`-state (`1`-bit) last-authenticated-answer repeater (`4/4` in-sample, `auth = false` invariant, `0/4` held-out vs `2/4` ceiling for all `1`-state machines and `(4, 4)` for the `2`-state polarity updater in `rung4_two_state_last_answer_mimic_minimal`); four-case matched-movie pre-push prediction across randomized `(h, b, d) ∈ Bool³` (`4/8 = 1/2` for every movement-only predictor and every frames-only predictor vs `8/8 = 1` for the joint movement-and-appearance predictor in `four_case_matched_movie_separates_joint_from_motor_and_frames`); phase-invariant raw pair ballot `P(D = SAME | k_A, k_B) = 51/100` concealed by independent switches vs ledger-joined `E[ℓ_A ℓ_B D | k_A, k_B] = (13254/15625) k_A k_B` (`raw_ballot_same_51_100_hides_phase`); `NT` bijection pushforward invariance (`nt_bijection_preserves_public_joint_marginals`); occurrence freshness vs rereading on `[a, a]` (`5` theorems); and both 108-transition command-ID copier equivalence under named perturbations and secret gate-fault separation (`2` theorems). |
| [EnactedProcessCalculus.lean](EnactedProcessCalculus.lean) | `Chalmers.EnactedProcessCalculus` | 43 | `[]` (15), `[propext]` (10), `[propext, Quot.sound]` (18) | Six-advance presentation-independent action-phase, selective backward closure, genuine `S_3` 12-dim interferometer, calculated static-hold relativistic collision, `C_5` Bell-local ceiling, stiffness, and participant continuity calculus (`PI-02C`, `SD-01`..`SD-07`): `CNOT` echo endpoint identity on all `GMat4` vs `<Z_Q Z_W> = +1` intermediate separation, disjoint causal swap channel/incidence invariance, and Walsh summand separation; phase-echo `<Y_Q> = +1` vs `0` projection/classical parity, branch-independent flag (`V^2 = 1`) vs orthogonal which-way record (`V^2 = 0`), clock visibility (`clock_record_visibility_exact_angles`), calculated Rindler vs Schwarzschild static-hold `V^2 = 1/2` collision (`rindler_vs_schwarzschild_static_hold_clock_collision`), and `C_5` Bell-local ceiling `B <= 4` vs quantum `6` (`c5_bell_local_ceiling_four_vs_quantum_six`); constructive Target A permanent minimal backward closure `r ≤ D - dim W_0` (`backward_closure_plateau_permanent_and_minimal`), adaptive branch-path leaf-probability agreement (`adaptive_tree_leaf_prob_agrees_on_invariant_closure`), and selective measurement separation over unitary-only `{H_Q, CNOT}` on `I_4/4 ± (I ⊗ X)/8` (`two_qubit_selective_measurement_separates_unitary_only_blind_pair`); linear continuation defect factorization and invertible gauge covariance `D' = H2 D H0⁻¹` vs section rank shifts (`1` vs `0`), non-maximally-mixed local covariance of nonlinear `Pi` rejecting `badPiDephase`, and active 2-probe drift/readout-noise laws (`1 - 2p(1-p)`); genuine 6-element `S_3` with orthogonal `repS3` and nontrivial `signS3` (`s3_group_laws`, `repS3_orthogonal`, `signS3_nontrivial_hom_and_commutator_loss`), typed 12-dim `(Q_path, Qutrit_S3, F)` interferometer `EnactedInterferometerProcess` verifying forward = backward `p_+`, causal-swap invariance, reversible `S_3 × S_3` regauging invariance, commutator vs abelian shadow separation (`4*p_+ = 2` vs `4`, `Z_F = -1`), and zero-rep mutant rejection (`enacted_interferometer_full_compatibility_and_gauge_invariance`, `enacted_interferometer_commutator_vs_shadow_and_mutant_rejection`); calculated 5-bit `diagnoseWitness` separation (`five_way_transport_diagnostic_separation`); `α > 0` integer stiffness uniqueness + non-existence (`8k + 4 ≠ 0`) vs `α = 0` degeneracy; and participant continuity (vacuously transitive asymmetric fission forcing `E(L, R)` on every symmetric transitive extension, merge-kernel recovery, generalized token-only freshness vs locus-write separation, freeze-thaw vs reload, and adverbial mode collision). |
| [Prop2DarkCopyResolution.lean](Prop2DarkCopyResolution.lean) | `Chalmers.Prop2DarkCopyResolution` | 30 | `[]` (22), `[propext]` (8) | Lifted `Mealy` / `9`-state `mRefl` trace invariance across `false` and `true` (`mRefl_dark_copy_all_traces_invariant`), `GR-BIND` tuple separation with `U × Bool` invariance, Genesis Rung-8-style `CleanBasisIso` cross-basis count invariance across `U × Bool`, physical-parity comparator transfer (`physical_parity_stalk_preserves_null_lift`, `excluding_u_over_parity_excludes_comparator`), constructive `FactorsThrough Prod.fst r ↔ ∀ u, r (u, false) = r (u, true)` and `Fin n` witness extraction, pullback-product rebracketing (`pullback_product_rebracket_coexistence`), `e`-flip-only trace invariance (`e_flip_only_preserves_physical_traces`), bidirectional `PhysicalFactors ↔ FullTraceInvariant` and `FactorsAsProduct ↔ FullTraceInvariant` (given `KeepsBit`), plus finite countermodels for `X_reprobe` comparator horn, `ω₁` vs `ω₂` lexical revision, fading/dancing qualia premise gap, mute-readout coupled step, and designated-null vs all-null `V₀` separation (`CH-11`, `UM-07`, `SD-08A`, `UMS-08`). |
| [ContinuingCorrectionJunction.lean](ContinuingCorrectionJunction.lean) | `Chalmers.ContinuingCorrectionJunction` | 21 | `[]` (12), `[propext]` (7), `[propext, Quot.sound]` (2) | Wave-10 M1b continuing correction, `4 -> 2` equivariant split, and two-look rim junction (`UM-02`, `SD-07`, `CH-01`): `EdgeWithoutNodes`-aligned `Pole`, `LocalQuestion`, `LocallyDistinct`, `Touch`, `pathFill`, `freshFill`, and `EndExchangeEquivariant`; `Fin 3` fixed-point-free involution obstruction (`fin3_no_fixed_point_free_involution`, `fin3_no_surjective_equivariant_split`, `pathFill_not_end_exchange_equivariant`, and decidable `27 -> 8 -> 4 -> 0` census `fin3_census_27_8_4_0`); `Bool × Bool` minimal disjoint equivariant split and `ret : Bool`-parameterized `4 -> 2` `splitWithReturn` classification (`bool_pair_split_report_minimal_four_to_two`, `bool_pair_256_equivariant_census`, `look2_flip_swaps_return_copy_bit`); two-look `"glowed"` → `"haloed"` `TwoLookRimJunction` inheriting the `DER-9167` classifier obstruction on fixed `(word, verdict)` with `Prod.snd` reading a stipulated carried `Touch` bit (`look1_to_look2_junction_inherits_obstruction_on_fixed_verdict`, `two_look_junction_uncurried_half_score_vs_carried_locus`, `rim_live_access_vs_occluded_replay_and_motor_recoil_separation`); narrowed `UM-02` `2`-query `selfAudit` policy identification (`3/3` vs `<= 1/3`) above gate-blind homeostats/command-copiers and `DER-16412` absorbing `constHaltedSim` targets, explicit check that `selfAudit` alone identifies `faultZ` while leaving active `rho` un-repaired (`self_audit_identifies_faultZ_without_repairing_active_policy`), and `24/24` post-audit `repairFromAudit` across a `24`-trial varying external warrant vs `12/24` always-`direct`, `12/24` un-repaired `selfAudit`, and `<= 16/24` across all `16` audit-blind relative repair policies (`continuing_correction_gate_separates_from_static_homeostat`, `repair_from_audit_beats_always_direct_and_audit_blind_on_varied_warrant`); and `U × Bool` product-lift trace invariance vs bit-coupled readout (`two_look_junction_dark_copy_product_invariant`, `bit_coupled_readout_breaks_dark_copy_parity`). |
| [ClosedInterferometerRegge.lean](ClosedInterferometerRegge.lean) | `Chalmers.ClosedInterferometerRegge` | 16 | `[]` (1), `[propext]` (12), `[propext, Quot.sound]` (3) | Closed 4-leg discrete interferometer (`ClosedInterferometerLoop`) supplying leg displacements, `S_3` connection, and recombination phase as independent fields: under an assigned discrete connection and calibrated recombination phase, separates static-hold `V^2 = 1/2`-colliding `srBoostDiamondLoop` (`(3,4,5)` / `(5,12,13)` rational boosts, `Δτ = -16`, pure-coboundary `K = e`, `4*p_+ = 4`) from `grTidalPlaquetteLoop` (`Δτ = -2`, `[s01, s12] = c021 ≠ e`, `4*p_+ = 2`) across all `6^4 = 1,296` four-vertex `S_3` regaugings (`closed_loop_separates_sr_rindler_from_gr_tidal_across_all_vertex_regaugings`), paired with connection-swap and `i`-phase diagnostic controls (`interferometer_reads_assigned_connection_and_phase_controls`), connection-erasure non-recovery of holonomy and `4*p_+` (`erased_connection_loses_holonomy_and_detector_readout_recovery`), and the exact Carroll radial orthonormal-frame boost-connection rectangle benchmark (`0` on Rindler vs `9/32 - 49/512 = 95/512` on Schwarzschild `r_1 = 4/3, r_2 = 16/7` in `carroll_radial_boost_rectangle_rindler_zero_vs_schwarzschild_95_512`, with geometry-derived two-arm transport tracked as open bridge `SD-08D`); contractible `2×2` `GridBoard G` Thomas-Wigner coboundary factorization (`thomas_wigner_flat_holonomy_factors_as_pure_coboundary`), single-edge hold vs tidal 2-cell non-cancellation (`rindler_matches_single_edge_hold_not_tidal_2cell`), and `π`-phase sign-aliasing / angle-reflection boundary (`tagged_pi_alias_and_orientation_boundary`); plus 3-hinge `MultiHingeReggeComplex` discrete Bianchi cocycle identity, positive-definite constrained equilibrium uniqueness modulo `im B^T` (`(0,0,0)` vs `(1,1,1)` collision witness in `bianchi_im_bt_kernel_witness_and_load_distinguishability`), nonzero-mass scalar species-ratio criterion (`m_a, m_b ≠ 0`, `1/2 = 1/2` vs `1/200` in `multi_hinge_bianchi_identity_and_stiffness_uniqueness`), `OWE-10704` bare-scale freedom, `OWE-10705` `α = 0` degeneracy, and `OWE-10706` 4-hinge sub-triangulation quadratic-energy divergence (`16 < 18` unless external UV regulator `Terms` are supplied; `SD-06B`, `SD-08B`, `SD-08C`, `SD-08D`). |
| [PreregisteredTabletopSeal.lean](PreregisteredTabletopSeal.lean) | `Chalmers.PreregisteredTabletopSeal` | 37 | `[]` (24), `[propext]` (12), `[Quot.sound]` (1) | `IssuedSchedule`-bound preregistered tabletop commitment-seal ordering, row-level `scheduleDigest` recomputation (`computeIssuedScheduleDigest`, `verifyIssuedSchedule_rejects_digest_mismatch`), row-derived arm-completeness checks, and statistical gate calculus (`M5-Harness`, `0` live trials claimed): `frameCommitmentTuple_injective_metadata`, `sealGateScheduled_rejects_anchor_metadata_or_late_commit`, `unsealScheduledResponse_admits_cannotTell_and_rejects_noticedLater`, and `der16571_proxy_disagrees_and_answer_recovery` (`2/4` ceiling for all refined-packet `pulse4` proxies vs `4/4` recovery under `withSealedAnswer4`); `AB-PHYS-09` scheduled-slot completeness `postselectionFree_rejects_dropped_or_gap`; `AB-PHYS-13` `n ≥ 2` cleared-denominator covariance `zeroCovGate_iff_ge_two` and `pairedZeroCov_iff`; `TrialArmGate` / `dryRunTrialArmGate_iff_and_live_block` (`QP-03`, `CH-01`, `SD-04B`); all seven Wave-1 & `#524` `P1` review regressions (`R1`–`R7`, including `regression_r6_m_orb_pad_schedule_condition_cloning_rejected` and `regression_r7_empty_schedule_rows_rejected_all_three_arms`); plus `17` `Opponent` adversarial counterexample theorems. |
| [WitnessedSecondEndErasure.lean](WitnessedSecondEndErasure.lean) *(`import Init`, `import ChalmersCore`)* | `Chalmers.WitnessedSecondEndErasure` | 5 | `[]` (3), `[propext]` (1), `[propext, Quot.sound]` (1) | Computation shadow, second-end erasure, and program-grammar vs. run-charge `Terms` separation (`CS-01`, keeping mainline `OWE-51` `OPEN`): zero-axiom (`[]`) `p_equals_np_iff_second_end_erasure` inside any constructive `DeclaredCalculus` and polynomial `Pairing`; constructive (`0 Classical.choice`, `[propext]`) `fnModel_inP_and_inNP_iff_nonempty_decidablePred` under exact output-length run charge and `tpair`; constructive (`0 Classical.choice`, `[propext, Quot.sound]`) `boundedQuery_outputLength_inNP_not_inP` separating `L_diag ∈ InNP` (`1` query, output-length charge `≤ 1`) from `L_diag ∉ InP` (`queryBudget p < 2^n` stage diagonalization) under the **exact same output-length charge and `tpair`**, while `L_diag ∈ InP fnModel`; zero-axiom (`[]`) `shared_first_end_section_exists_no_swap_equivariant_section` separating Fano Target 1 (lift preservation) from Fano Target 2 (`0` `occSwap`-equivariant sections on `SharedFirstEndOcc`); and zero-axiom (`[]`) `second_end_erasure_instantiates_core_obstruction_schema` binding `Chalmers.Core.LocalGlobalObstructionSchema`. |
| [ManyShadowsUnifiedCarrier.lean](ManyShadowsUnifiedCarrier.lean) *(`import Init`, `import ChalmersCore`)* | `Chalmers.ManyShadowsUnifiedCarrier` | 16 | `[]` (6), `[propext]` (10) | Operational four-shadow unified primitive carrier (`UM-06A`, paired with `UM-06`'s Qualia stalk/acquaintance closure in `QualiaThreeWayVerdict.lean` and keeping `SD-08A/C/D`, `CH-11`, `UM-07` `OPEN_BRIDGE`): concrete simultaneous `QM` + `SR` + `GR` + `Mind` inhabitation (`pi_concrete_inhabited_and_well_typed`) and shared `LocalGlobalObstructionSchema` instantiation (`four_shadows_share_local_global_obstruction`, `obstructions_use_stripped_local_projections`) directly over `Chalmers.Core.EnactedCarrierPi` and `Chalmers.Core.PiShadowTerms`; cross-shadow non-interference (`mind_locus_write_preserves_qm_nosignaling`, `local_frame_regauging_preserves_qm_visibility_and_mind_trace`, `ghz_and_reflective_separation_coexist_on_pi`, and `disjoint_causal_swap_commutes_across_all_shadows`); surgical `N2` `Terms`-erasure non-recovery (`drop_qm_phase_collapses_to_local_ceiling`, `drop_sr_causal_collapses_proper_time_asymmetry`, `erase_gr_connection_loses_holonomy_and_readout_recovery` keeping `SD-08D` open, `drop_mind_locus_write_collapses_freshness_retention`, and `n2_no_terms_free_all_shadow_isomorphism`); and PR #517 Gap 3 closure on `EnactedCarrierPi × Bool` selective Kraus instruments (`pi_kraus_product_lift_preserves_all_branch_weights`, `pi_kraus_factors_iff_full_selective_trace_invariant`, `pi_kraus_event_factors_iff_event_invariant`, `pi_kraus_example_factors_and_leak_controls`). |
| [QualiaThreeWayVerdict.lean](QualiaThreeWayVerdict.lean) *(`import Init`, `import ChalmersCore`)* | `Chalmers.QualiaThreeWayVerdict` | 26 | `[]` (10), `[propext]` (15), `[propext, Quot.sound]` (1) | Wave-2 `M4` three-way Qualia / dark-copy verdict (`CH-12`, `UM-09`, and fourth-pillar Qualia mapping on `UM-06`, while keeping `CH-11`, `UM-07`, `SD-08A`, `SD-08C`, and `SD-08D` strictly `OPEN_BRIDGE`): Fork A public-grounding separation, `N >= 1` gradual-replacement noticing sync, four-gate characterization, and non-circular `HasForkAOnPi` regression (`fork_a_lit_extension_and_regressions`); Fork B forward non-projectability vs wrong supplied `stepU` (`wrong_supplied_stepU_breaks_stepProjectable_without_nondeterminism`), deck inversion on non-product `twistedBundle` (`AB-PHEN-17`), `StrongBlock ↔ TrivialVertical ∧ QuiddityCoupled`, carrier-bound `HasForkBOnPi` positive/negative witnesses (`fork_b_quiddity_witness_and_constant_carrier_rejection`), independent `¬ ReflectiveBivalence E` separator (`rigid_reset_bundle_satisfies_strong_block_with_product_section`), and closed invariant section restriction `Iso (sectionSubtype sec) U` vs transient stalks (`AB-PHEN-18`, `rigid_deterministic_lift_isomorphic_to_quotient_or_has_dead_states`); per-fiber `FiniteFiberBivalence` refutation (`flat_true_tidal_false_not_fiber_bivalent`); adversarial `AB-PHEN-08` equivalence; and Fork C conditional independence, unique `closedEncounterTerms` stalk closure, pairwise mutual exclusivity (`qualia_three_way_pairwise_exclusive`), strengthened three-way exhaustion (`qualia_three_way_exhaustion_and_conditional_independence_on_pi`), and `UM-06` 4th-pillar closure (`um06_four_pillar_qualia_stalk_and_local_global_obstruction`). |
| [FiniteProjection.lean](../sources/qm_path_integral_projection/lean4/FiniteProjection.lean) *(preserved `import Std`)* | `FiniteProjection` | 6 | `[]` (1), `[propext]` (5) | Relocated verbatim from `experiments/qm_path_integral_projection/lean4/FiniteProjection.lean` (`cb6c5f298`): 5-cycle `C_5` graph-state `q_{≤2}` report shape (`15` regions, `180` scalar entries), exact marginal equality with `I_32/32`, `+1` stabilizer values across all `5` sites, no-stabilizer-prediction obstruction from `q_{≤2}` (`≥ 1/2`), and constructive `Reached q` factorization iff (`future_factors_iff`). |

Custody hashes, compiler version, exit codes, and verbatim `#print axioms` lines are recorded in [unified_lean4_receipt.json](../evidence/unified_lean4_receipt.json).

## Explicit Task, Comparison Class, and Cost / Score Specifications

Every bound or mimic comparison mechanized in these modules holds relative to its declared task, comparison class, and measure:

1. **PR #444 GHZ Local Parity Bound (`weighted_convex_ghz_bound`, `weighted_convex_ghz_bound_int`, `ghz_cue_branch_parity_and_dephasing_control`)**
   - **Task:** Satisfy the four equiprobable `s`-indexed GHZ parity targets `(0,0): a ⊕ b = 0`, `(0,1): a ⊕ b ⊕ c = s`, `(1,0): a ⊕ b = 0`, and `(1,1): a ⊕ b ⊕ c = 1 ⊕ s` (sign-matched to Alice's `Z` vs `D = (Z - X)/√2`, Bob's `Z` vs `X`, and Charlie's fixed `X`, with spacelike or causally isolated local readouts pooled at a later classical interlock).
   - **Comparison class:** Non-signaling local deterministic strategies `(a0, a1, b0, b1, c) ∈ Bool⁵` and finite non-negative convex mixtures thereof (contrasted with sequential travelling-probe communication `A → B → C` on fixed/source-carried `s`, which reaches `4/4` in `strict_two_hop_probe_wins_all_four`, `s`-blind sequential probe strategies lacking `s` from the source when `s` is fair and sent strictly to the future interlock, which are bounded by `6/8 = 3/4` in `s_blind_two_hop_probe_bounded_by_three_quarters`, and unconditioned `s`-mixed states lacking `s` at the interlock, which score `(10 + √2)/16 < 3/4`).
   - **Score measure:** Weighted winning input-cell count `totalWins` against total trial weight `totalWeight = 4 * sumStrategyWeights` (`4 * totalWins ≤ 3 * totalWeight`, vs `s`-indexed ideal `η = 1` quantum numerator `(5 + √2)/8`, whereas at `η = 9/10` under bit-`0` fallback `ghz_deterministic_zero_fallback_loss_reversal_and_threshold` shows `483/800 + 1539√2/16000 < 3/4` with violation starting above `0.918195 < η_* < 0.918196`).

2. **Hidden-Cut Clock Recovery Bound (`fixed_port_mixture_three_quarters`, `hidden_cut_clock_hierarchy`, `revealed_cut_hits_unity`)**
   - **Task:** Output parity `s ⊕ q` on one trial across equiprobable cut `5` (`X` encoding on `B`) and cut `7` (`Z` encoding on `B`) for balanced cue `s` and probe `q`.
   - **Comparison class:** Cut-blind mixtures of fixed `X`/`Z` ports (`3/4`), cut-blind fixed Breidbart observable `(X + Z)/√2` on `B` (`(2 + √2)/4`), and cut-informed basis switching (`4/4`, where the clock supplies the basis label with zero mutual bias toward `s`).
   - **Score measure:** Single-trial parity success numerator over common denominator `4` in `QSqrt2` (`3 < 2 + √2 < 4`).

3. **Static Four-Packet Lookup Mimic (`static_four_packet_allows_lookup_mimic`)**
   - **Task:** Match the unique warrant-sensitive verdict function `(x, _z) ↦ x` satisfying `responsive`, `irrelevantInvariance`, and `anchor00False` on all four `(x, z) ∈ Bool × Bool` packets.
   - **Comparison class:** Static key-value association tables `List ((Bool × Bool) × Bool)` without live warrant re-evaluation.
   - **Cost measure:** Stored table entries (`4` entries match all static 4-packet evaluations).

4. **Two-Step Retained-Correction Memory Minimum (`no_bool_summary_suffices_for_reset`, `two_bit_summary_retains_reset_prep`, `retention_signature_counts_2_4_8`)**
   - **Task:** Deterministically recover both the current parity recommendation `currentRec(p, g, c) = p ⊕ g ⊕ c` and post-reset recommendations under `p := false` (and under single-coordinate resets of `p`, `g`, `c`) without fresh external queries.
   - **Comparison class:** Deterministic summary maps `Packet8 → S` paired with readout/update maps on `S`.
   - **Cost measure:** Summary state-space cardinality / bit width (`|Bool| = 2` [1 bit] fails for `(currentRec, resetPrep)`; `|Bool × Bool| = 4` [2 bits] suffices for `(currentRec, resetPrep)`; `8` states [3 bits] are required and sufficient when all three single-coordinate resets are included).

5. **Held-Out Rule-Perturbation & Secret Gate-Fault Self-Consistency Checks (`reflective_updater_separated_from_self_tag_mimics`, `command_id_copier_matches_all_108_named_perturb_transitions`, `secret_gate_fault_separates_internal_probe_from_command_copier`)**
   - **Task:** Maintain agreement between enacted packet verdicts and self-model predictions across rule regimes (`DIRECT`, `INVERTED`, `FAULT_Z`) on `Bool × Bool`, both under named perturbations (`PERTURB(target)`) and under unannounced hardware gate faults with announced command held fixed (`announcedCmd = .direct`).
   - **Comparison class:** Deterministic `9`-state (`Rule3 × Rule3`, `12`-symbol `Sym6`) Mealy tables (`108` transitions) and modular `(announcedCmd, actualGate)` audit functions (`auditTagByCommandCopy` vs two-query internal gate tester `auditTagByInternalProbe`).
   - **Cost / score measure:** Reachable state count (`9` states) and post-audit `4`-packet agreement rate across `{.direct, .inverted, .faultZ}` (`command_id_copier` matches all `108` transitions under named `PERTURB`, yet drops to `1/3` under unannounced gate faults while two-query `probeGate3` attains `3/3`).

6. **Occurrence Freshness vs. Rereading Separation (`no_token_only_counter_counts_distinct_occurrences`, `write_on_read_locus_stamp_separates_fresh_from_reread`, `intervening_boundary_gap_separates_fresh_from_reread`, `one_freshness_bit_necessary_and_sufficient_on_second_read`)**
   - **Task:** Output `1` when one occurrence `o0` (`markOf o0 = a`) is read twice (`[o0, o0]`) and `2` when two distinct occurrences `o0 ≠ o1` (`markOf o0 = markOf o1 = a`) are read once each (`[o0, o1]`).
   - **Comparison class:** (a) Arbitrary token-only state machines `(S, s0, step : S → α → S, count : S → Nat)` observing `[a, a]`; (b) locus-mutating `readAndStampStep` vs read-only `passiveReadStep` on `Occ → α × Bool`; (c) boundary-release onset detectors on `Option α`; and (d) `b`-bit second-read side encoders (`DER-209`).
   - **Cost / score measure:** Exact occurrence-count recovery (`0` token-only machines succeed; `1` locus-spent bit per addressed occurrence under write-on-read or `1` `held : Bool` onset bit with an intervening `none` gap succeeds; `1` side bit vs `0` side bits on the second read when encoder cost is external).

7. **Four-Case Matched-Movie Pad Prediction & Rung-4 Minimal Latch (`four_case_matched_movie_separates_joint_from_motor_and_frames`, `rung4_two_state_last_answer_mimic_minimal`)**
   - **Task (pad prediction):** Predict the signed colour-change direction `b ∈ Bool` on a fresh positive push across all `8` equiprobable `(h, b, d) ∈ Bool³` encounters (`padFrameSeq5 h b d`). **Comparison classes:** movement-only maps `Bool → Bool` (`4/8 = 1/2`), passive 5-frame maps `List Int → Bool` (`4/8 = 1/2`), and `jointActionFramePredictor` (`8/8 = 1`). **Score measure:** exact hits over the `8` uniform `(h, b, d)` cases.
   - **Task (Rung 4 defeating mimic):** Pass all `4` authenticated in-sample `(rho, xCal)` calibration-then-query episodes over `{id, not}` (ignoring `auth = false` noise) while failing held-out `xQuery = !xCal`. **Comparison classes:** `1`-state memoryless maps (`2/4` in-sample) vs `2`-state (`1`-bit) Mealy latches (`stepLastAnswerLatch2` scores `(4, 0)`, vs `(4, 4)` for `stepPolarityUpdater2`). **Cost measure:** state cardinality (`2` states minimal).

8. **Five-Cycle `C_5` Bell-Local Ceiling & Target A Permanent Backward Closure (`c5_bell_local_ceiling_four_vs_quantum_six`, `backward_closure_plateau_permanent_and_minimal`)**
   - **Task (`C_5` Bell):** Maximize $B = \sum_{j=0}^4 k_j - \prod_{j=0}^4 x_j$ across local `X/Z` settings on `5` spacelike sites with zero postselection. **Comparison class:** all `2^{10} = 1,024` deterministic local `X/Z` assignments and convex mixtures. **Score measure:** `B ≤ 4` (attained at `4`) vs quantum `C_5` `+1` value `5 - (-1) = 6` (`v > 2/3` under white noise; `4` local measurement contexts).
   - **Task (Target A):** Reach a permanent minimal invariant operator subspace containing `w0` under an inflationary monotone dual step `F` in ambient dimension `D`. **Comparison class:** finite-dimensional ascending subspace chains with `dim (F W) = dim W → F W = W`. **Cost measure:** strict expansion steps `r ≤ D - dim w0`.

9. **Disjoint Equivariant Split Minimum, `4 -> 2` Return-Copy Bit & Narrowed Policy Identification / Repair (`bool_pair_split_report_minimal_four_to_two`, `two_look_junction_uncurried_half_score_vs_carried_locus`, `continuing_correction_gate_separates_from_static_homeostat`, `repair_from_audit_beats_always_direct_and_audit_blind_on_varied_warrant`)**
   - **Task (`4 -> 2` split & disjoint two-look carrier):** Separate opposite poles (`LocallyDistinct`) equivariantly (`EndExchangeEquivariant exch`) across two looks without cross-look touching (`¬ Touch`), and project `Pole Bool` equivariantly onto `(Bool, not)`. **Comparison class:** finite carriers `Fin 0..3`, `Bool × Bool` (`256` maps), and `Pole Bool → Bool` (`16` maps). **Cost measure:** carrier size `|R| ≥ 4` (`0` disjoint witnesses on `|R| ≤ 3`; `2` Look-1-anchored `4 -> 2` `Bool` splitters `splitWithReturn ret` indexed by `1`-bit `ret : Bool`).
   - **Task (Two-look rim junction):** Classify `Touch` across `{pathFill, freshFill}` on fixed `("glowed", "haloed", true)`. **Comparison class:** uncarried local-reading classifiers vs `Prod.snd` reading a stipulated `1`-bit carried `Touch` input. **Score measure:** balanced pair hits (`1` of `2` = `1/2` vs `2` of `2` = `1`, while generating that bit from an independent cross-look event remains `EMPIRICAL_HYPOTHESIS` / Phase 2).
   - **Task (`UM-02` vs `DER-16412` & varying-warrant repair):** Identify unannounced active gate `rho` in `selfTag` across `{.direct, .inverted, .faultZ}` under fixed `announcedCmd = .direct`, and satisfy varying external warrant `externalWarrantVerdict targetPol x = Bool.xor targetPol x` across all `24` `(rho, targetPol, (x, z))` post-perturbation trials. **Comparison class:** gate-blind homeostats / command-ID copiers vs `2`-query `probeActiveGate` `selfAudit` on `3`-policy identification; always-`direct`, un-repaired `selfAudit` keeping `rho`, all `16` audit-blind relative repair policies, and `selfAudit -> repairFromAudit` on `24`-trial repair. **Score measure:** exact `selfTag` regime matches out of `3` (`≤ 1` vs `3`, with `selfAudit` alone leaving `rho = .faultZ` un-repaired) and exact warrant-responsive verdicts out of `24` (`12/24` always-`direct`, `12/24` un-repaired `selfAudit`, `≤ 16/24` audit-blind relative repair, `24/24` `selfAudit -> repairFromAudit`).

10. **Tagged `π`-Phase Sign-Aliasing & Connection-Erasure Non-Recovery (`tagged_pi_alias_and_orientation_boundary`, `erased_connection_loses_holonomy_and_detector_readout_recovery`)**
    - **Task (`π`-phase sign-aliasing):** Separate signed contrast `a` from `flipContrast a` under `π` phase inversion across admissible frame selections. **Comparison class:** Tagged contrast readouts `taggedSense a tag b : SignedContrast × T` under locked (`free = false`) vs. free (`free = true`) two-frame selection. **Score measure:** Zero alias collisions (`NoPiAlias a tag free`, satisfied iff `a ≠ .zero` and `(free = false ∨ tag false ≠ tag true)`).
    - **Task (Connection-erasure recovery):** Recover plaquette holonomy or detector readout `4 * p_+` across `{srBoostDiamondLoop, srLegsWithGrConnLoop}` after erasing `conn`. **Comparison class:** All functions `ErasedConnectionLoopRecord → S3` and `ErasedConnectionLoopRecord → Int` factoring through `eraseConnection`. **Score measure:** Exact two-instance recovery (`0` maps succeed since `eraseConnection` identifies both loops while `4 * p_+` differs at `4` vs `2`, keeping `SD-08D` open).

11. **Preregistered Tabletop Seal, Row-Bound `IssuedSchedule` Digest & Leakage Bounds (`der16571_proxy_disagrees_and_answer_recovery`, `Opponent.missed_click_exact_counts`, `regression_r6_m_orb_pad_schedule_condition_cloning_rejected`, `regression_r7_empty_schedule_rows_rejected_all_three_arms`)**
    - **Task (`DER-16571` proxy ceiling):** Match `sealedAnswer4 i` across all `4` trials `i : Fin 4`. **Comparison class:** all `4` predetermined maps `Fin 2 → Bool` factoring through `pulse4` vs `withSealedAnswer4`. **Score measure:** exact hits out of `4` (`2/4` for every `pulse4`-only proxy vs `4/4` under `withSealedAnswer4`).
    - **Task (`AB-PHYS-09` scheduled-slot vs double-click CHSH):** Satisfy `(outA != outB) == (x && y)` on the `8`-slot lossy schedule `Opponent.schedule`. **Comparison class:** all-issued fallback logs (`Fallback.zero`, `Fallback.fairTape`, `8` slots) vs coincidence-filtered `retainedLog` (`4` slots). **Score measure:** winning-slot fraction (`6/8 = 3/4` on full-denominator logs vs `4/4 = 1` under postselection).
    - **Task (`IssuedSchedule` row completeness & word/replay integrity):** Pass `dryRunTrialArmGate` across `M-ORB-PAD`, `C-RIM-FRESH`, and `SD-04B`. **Comparison classes:** unaltered non-empty row-verified schedules vs condition-cloned (`8×` condition `0`, `R6`), empty-row (`R7`), filtered-word, and cue-leaking yoked submissions. **Score measure:** gate acceptance (`true` on complete row-bound schedules vs `false` on all cloned, empty, tampered, and leaked schedules).

12. **Computation Second-End Erasure, Bounded-Query Diagonalization & Shared-First-End Fano Targets (`boundedQuery_outputLength_inNP_not_inP`, `shared_first_end_section_exists_no_swap_equivariant_section`)**
    - **Task (Bounded-query second-end erasure):** Decide same-length witness existence `L_diag x := ∃ y, y.length = x.length ∧ diagOracle y = true` from first end `x` alone at diagonal length `n = diagInputLen p`. **Comparison class:** All finite-AST adaptive `BoundedQueryProg` programs of static query budget `q = queryBudget p < 2^n` under exact output-length run charge `cost p w = (eval p w).length` and pairing `tpair`. **Score measure:** Exact decision agreement on `diagInput p = replicate n false` (`0` programs succeed since `q < 2^n` leaves at least one unqueried length-`n` witness, whereas supplying `(x, y)` checks `L_diag` in `1` query and output-length charge `≤ 1`, and `fnModel` decides `L_diag` under the same output-length charge; mainline `OWE-51` stays `OPEN`).
    - **Task (Shared-first-end Fano Target 2):** Select one witnessed occurrence from `SharedFirstEndOcc = {o0, o1}` given first end `()` alone while commuting with record-exchange involution `occSwap`. **Comparison class:** All deterministic sections `s : Unit → SharedFirstEndOcc`. **Score measure:** Count of `occSwap`-equivariant sections (`0` of `2`, while Fano Target 1 lift-existence holds and is preserved under `occSwap`).

13. **Unified `EnactedCarrierPi` Four-Shadow `N2` `Terms`-Erasure Non-Recovery & Selective Kraus `Π × Bool` Lift (`drop_qm_phase_collapses_to_local_ceiling`, `drop_sr_causal_collapses_proper_time_asymmetry`, `erase_gr_connection_loses_holonomy_and_readout_recovery`, `drop_mind_locus_write_collapses_freshness_retention`, `n2_no_terms_free_all_shadow_isomorphism`, `pi_kraus_factors_iff_full_selective_trace_invariant`)**
    - **Task (Shadow target recovery after `PiShadowTerms` erasure):** Recover `qmGhzQuantumNum8`, `properTimeDiff`, assigned `S_3` holonomy / `closedLoopPPlusNum4`, or `locusAStamp` / `carriedTouch` / `reflState.rho` across colliding witness pairs (`{piStarFlat, qmWitnessB}`, `{piStarFlat, srWitnessB}`, `{piStarFlat, piStarTidal}`, `{piStarFlat, mindWitnessB}`) from single-term-stripped or `bareShadowTerms` shadow views. **Comparison class:** All maps out of `QMShadowView`, `SRShadowView`, `GRShadowView`, and `MindShadowView`. **Score measure:** A map scores `1` when it recovers both targets on the pair and `0` otherwise. Every map scores `0` for its stated individual view. The SR pair uses an unchecked hold-leg duration. The GR view retains the leg durations.
    - **Task (Selective Kraus `EnactedCarrierPi × Bool` separation):** Separate `(pi, true)` from `(pi, false)` across finite multi-step `AdaptiveProtocol` outcome-trace weight distributions. **Comparison class:** `PiFactors` selective weighted kernels vs `Bool`-coupled instruments (`piLeakLocusInstrument`) under coarse outcome-only vs full `(O × EnactedCarrierPi)` observability. **Score measure:** Exact `Dist (List O)` and `eventWeight` agreement (`PiFactors K ↔ PiFullTraceInvariant K`, zero axioms `[]`).

14. **Fork A Separation, `N`-Step Gradual Replacement & Fork B Rigid Section Restriction (`separation_requires_supplied_bridge_premise`, `no_zero_step_replacement_chain`, `gradual_replacement_fading_qualia_requires_noticing_bridge_term`, `rigid_deterministic_lift_isomorphic_to_quotient_or_has_dead_states`)**
    - **Task (Dark/lit twin separation & `N`-step gradual-replacement noticing):** Separate `(pi, true)` from `(pi, false)` under `CompatibleNullLift` without circularly baking the target into public state, and synchronize noticing with endpoint-flipping replacement chains `EnactedReplacementChain N`. **Comparison class:** `ConstitutiveBridgeCandidate` with `bridgePremiseSupplied = false` (`NonCircularTerms`), step indices `N : Nat`, and public vs cross-fiber noticing maps `EnactedCarrierPi × Bool → Bool`. **Score measure:** Dark/lit separation indicator (`0` when `bridgePremiseSupplied = false`) and minimum replacement steps `N ≥ 1` (`NoticingSync ↔ CrossFiberNoticingTerm`).
    - **Task (Closed deterministic dynamics on rigid bundle lifts):** Classify closed deterministic dynamics on `IntrinsicBundleLift E U I O` with `StepProjectable`, `OutProjectable`, `TrivialVertical`, and invariant section `sec : U → E` vs off-section stalks (`finiteRigidLift : Fin 4 → Fin 2`). **Comparison class:** Invariant sections `(L, sec)` and finite deterministic projectable surjections `Fin 4 → Fin 2`. **Score measure:** Constructive subtype equivalence `Iso (sectionSubtype sec) U` and dead-state / transient-stalk count (`2, 3 → 0, 1` outside `Image(finiteSec4)`).

## Wave-1 `Join1` + Wave-2 `M3`/`M4` Scope Boundary

Wave-2 Slices `M3` (`UM-06A`, [`../docs/many_shadows_one_primitive_model.md`](../docs/many_shadows_one_primitive_model.md)) and `M4` (`CH-12`, `UM-09`, and fourth-pillar Qualia stalk/acquaintance closure on `UM-06` under external `FirstPersonEncounterTerms`, [`../docs/qualia_three_way_verdict.md`](../docs/qualia_three_way_verdict.md); see [`../docs/monograph_completion_plan.md`](../docs/monograph_completion_plan.md)) inherit and preserve: (1) from `M1b` (`#523`), 3-policy fault identification + `24`-trial varying-warrant `repairFromAudit`, `4->2` split minimality, `1/2` two-look ceiling (`Prod.snd` reading a stipulated `Touch` bit), and `U × Bool` trace invariance (open-ended adaptation & independent cross-look event recording stay open); (2) from `M2` (`#522`), closed-loop holonomy separation under an assigned `S_3` connection and calibrated recombination phase, connection-erasure non-recovery, the Carroll `95/512` vs `0` radial boost-connection rectangle benchmark, and 3-hinge Bianchi uniqueness modulo `im B^T` (geometry-derived two-arm transport `SD-08D` & `3+1D` continuum `SD-08C` stay open); (3) from `M5-Harness` (`#521`), synthetic row-bound `IssuedSchedule` custody & regressions `R1`–`R7` (independently anchored live schedule issuance & live trials stay open); and (4) from `M4`, strict `OPEN_BRIDGE` preservation on `CH-11`, `UM-07`, and `SD-08A` (metaphysical choice among Forks A, B, and C remains unforced).

## Preserved Reunion Lean 4 Modules

The relocated Reunion package under [../sources/gerunds_reunion_astra/lean4/](../sources/gerunds_reunion_astra/lean4/README.md) remains byte-preserved at its archived custody digests:

- [EncounterSchedule.lean](../sources/gerunds_reunion_astra/lean4/EncounterSchedule.lean) — Case M timing comparisons, opposing commitment windows, and camera gate bounds.
- [EncounterPayoff.lean](../sources/gerunds_reunion_astra/lean4/EncounterPayoff.lean) — Win-count to Bell-score bridge, local repair bounds, marginals, reversal, and controls.
- [LivingDecision.lean](../sources/gerunds_reunion_astra/lean4/LivingDecision.lean) — Cue-dependent policy branches, credence thresholds, discarded-input bounds, and schedule certificates.
- [T01Verified.lean](../sources/gerunds_reunion_astra/lean4/T01Verified.lean), [T03Verified.lean](../sources/gerunds_reunion_astra/lean4/T03Verified.lean), [T06Verified.lean](../sources/gerunds_reunion_astra/lean4/T06Verified.lean) — Maintained T01/T03/T06 formal inputs with `#print axioms` census declarations.
- [T01Verbatim.lean](../sources/gerunds_reunion_astra/lean4/T01Verbatim.lean), [T03Verbatim.lean](../sources/gerunds_reunion_astra/lean4/T03Verbatim.lean), [T06Verbatim.lean](../sources/gerunds_reunion_astra/lean4/T06Verbatim.lean) — Unmodified historical control snapshots.

## Artifact Claim Summary

1. **What it supports:** Within the declared finite models and algebraic rings, Lean `4.33.0` checks **`292` public theorems** across thirteen modules (`286` across twelve `import Init` / `import ChalmersCore` modules: `5 + 19 + 39 + 29 + 43 + 30 + 21 + 16 + 37 + 5 + 16 + 26` in `{propext, Quot.sound}` with `0` `Classical.choice`, plus `6` in byte-preserved [`FiniteProjection.lean`](../sources/qm_path_integral_projection/lean4/FiniteProjection.lean); combined totals: `159 []`, `100 [propext]`, `33 [propext, Quot.sound]` / `[Quot.sound]`): shared [`ChalmersCore.lean`](ChalmersCore.lean) (`5` theorems: `LocalGlobalObstructionSchema`, `mRefl` `108`-transition census, `EnactedCarrierPi` cross-shadow commutation + connection-erasure non-recovery, and shared `M4` Qualia/bridge `Terms`), the Wave 2C–9 pullback, GHZ/Bell, reflective-revision, `C_5` projection, enacted-process (`43` theorems), and Proposition 2 dark-copy (`30` theorems) kernels, plus `121` Wave-10 / Wave-2 theorems across [`ContinuingCorrectionJunction.lean`](ContinuingCorrectionJunction.lean) (`21` theorems), [`ClosedInterferometerRegge.lean`](ClosedInterferometerRegge.lean) (`16` theorems, including `erased_connection_loses_holonomy_and_detector_readout_recovery` in `[propext]`), [`PreregisteredTabletopSeal.lean`](PreregisteredTabletopSeal.lean) (`37` theorems, including row-bound `computeIssuedScheduleDigest` and regressions `R1`–`R7`), [`WitnessedSecondEndErasure.lean`](WitnessedSecondEndErasure.lean) (`5` theorems, `CS-01`), [`ManyShadowsUnifiedCarrier.lean`](ManyShadowsUnifiedCarrier.lean) (`16` theorems: `6 []`, `10 [propext]`, `UM-06A`), and [`QualiaThreeWayVerdict.lean`](QualiaThreeWayVerdict.lean) (`26` theorems: `10 []`, `15 [propext]`, `1 [propext, Quot.sound]`, `CH-12`, `UM-09`, and `UM-06` 4th-pillar Qualia stalk closure).
2. **What it does not support:** These finite checks do not derive quantum amplitudes, geometry-derived two-arm timelike transport or independent detector-phase calibration (`SD-08D`), 3+1D continuum QFT/GR dynamics (`OWE-10706` / `SD-08C`), bare physical scale constants (`OWE-10704`), standard clocked Turing-machine `P` vs. `NP` (`OWE-51`), open-ended autonomous warrant adaptation beyond the 3-policy family, independent cross-look `Touch` generation, independently anchored live schedule issuance, performed human psychophysics (`0` live trials executed), or metaphysical selection among Fork A, Fork B, and Fork C (`UM-07`, `CH-11`, `SD-08A` stay `OPEN_BRIDGE`, and `UM-06` holds strictly on declared external `FirstPersonEncounterTerms` / `LocalGlobalObstructionSchema`), do not collapse QM, GR, self-revision, and qualia into a single isomorphism, and do not license `StrictMirroring` or `PresenceBridge` across metaphysically possible worlds without an independent bridge.
3. **The narrowest defensible claim:** Each theorem holds conditionally on its explicit Lean 4 structure fields and finite carrier definitions using core foundations with zero `Classical.choice` and zero `sorryAx` (`import Init` / `import ChalmersCore` for all twelve authored modules; `import Std` for preserved `FiniteProjection.lean`), with axioms strictly within `{propext, Quot.sound}` and shared core declarations verified token-identical by `check_core_definitional_parity()`.
4. **The next test needed:** Cross-check every mechanized constant, parity sign, and countermodel against the exact Python verifiers (`unified_ghz_bell_probe.py`, `self_awareness_revision_audit.py`, `sustained_difference_calculus.py`, `prop2_dark_copy_audit.py`, `continuing_correction_audit.py`, `closed_interferometer_regge_audit.py`, `preregistered_tabletop_harness.py`, `witnessed_second_end_audit.py`, `many_shadows_unified_carrier.py`, `qualia_three_way_verdict_audit.py`, `test_review_524_preflight.py`, and `sources/qm_path_integral_projection/code/tests/test_finite_projection.py`) via `check_unified_package.py --verify-history`.

```
