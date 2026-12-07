import GenesisAtlas.Ch01_GroundAndDiff
import GenesisAtlas.Ch02_FibersAndU1
import GenesisAtlas.Ch03_SnMssnCapacity
import GenesisAtlas.Ch04_HorizonAndEndogenous
import GenesisAtlas.Ch05_ObstructionAndGluing
import GenesisAtlas.Ch06_SignedBell
import GenesisAtlas.Ch07_AuthTriadOpenTerms
import GenesisAtlas.Ch08_WdpInterface

/-!
Omega Codex Cosmos Atlas — Complete Axiom Footprint Audit (Ch01–Ch08)

Imports all eight chapter modules constructively and audits every public theorem with
#print axioms. Checked under both leanprover/lean4:v4.33.0 and leanprover/lean4:v4.35.0
with -DwarningAsError=true. Zero Classical.choice, zero sorryAx, zero custom axioms.
-/

-- GenesisAtlas.Ch01 (33 public theorems)
#print axioms GenesisAtlas.Ch01.missing_ne_emptyWord
#print axioms GenesisAtlas.Ch01.literalMark_ne_emptyWord
#print axioms GenesisAtlas.Ch01.bare_literal_no_carrier_element
#print axioms GenesisAtlas.Ch01.noSameness_ne_local
#print axioms GenesisAtlas.Ch01.unadmitted_input_comparable
#print axioms GenesisAtlas.Ch01.singleton_nonzero_self
#print axioms GenesisAtlas.Ch01.sameness_does_not_entail_eq
#print axioms GenesisAtlas.Ch01.distinct_results_can_count_as_nothing
#print axioms GenesisAtlas.Ch01.empty_offer_yields_neither
#print axioms GenesisAtlas.Ch01.alternatives_change_verdict
#print axioms GenesisAtlas.Ch01.nothingness_pairwise_of_symm_trans
#print axioms GenesisAtlas.Ch01.nothingness_iff_no_somethingness_of_stable
#print axioms GenesisAtlas.Ch01.ind3_refl
#print axioms GenesisAtlas.Ch01.ind3_symm
#print axioms GenesisAtlas.Ch01.ind3_not_trans
#print axioms GenesisAtlas.Ch01.non_transitive_blocks_quotient
#print axioms GenesisAtlas.Ch01.nearCm_refl
#print axioms GenesisAtlas.Ch01.nearCm_symm
#print axioms GenesisAtlas.Ch01.nearCm_not_trans
#print axioms GenesisAtlas.Ch01.nearCm_blocks_label_quotient
#print axioms GenesisAtlas.Ch01.horizontal_sameness_independent_of_target
#print axioms GenesisAtlas.Ch01.fixed_input_zero_can_separate_alternatives
#print axioms GenesisAtlas.Ch01.missed_right_switch
#print axioms GenesisAtlas.Ch01.irrefl_witness_ne
#print axioms GenesisAtlas.Ch01.selfdiff_consistent
#print axioms GenesisAtlas.Ch01.symm_selfdiff_consistent
#print axioms GenesisAtlas.Ch01.meta_diff_without_assertion
#print axioms GenesisAtlas.Ch01.factors_through_point_iff
#print axioms GenesisAtlas.Ch01.no_witness_on_subsingleton
#print axioms GenesisAtlas.Ch01.D2_aut_rigid
#print axioms GenesisAtlas.Ch01.S2_aut_swap
#print axioms GenesisAtlas.Ch01.D2_unique_morphism
#print axioms GenesisAtlas.Ch01.local_refusal_without_global_irrefl

-- GenesisAtlas.Ch02 (35 public theorems)
#print axioms GenesisAtlas.Ch02.factors_implies_fiber_constant
#print axioms GenesisAtlas.Ch02.no_decoder_of_collision
#print axioms GenesisAtlas.Ch02.history_factor_unique
#print axioms GenesisAtlas.Ch02.factor_not_unique_off_image
#print axioms GenesisAtlas.Ch02.findRepPair_complete
#print axioms GenesisAtlas.Ch02.evalFromRep_some
#print axioms GenesisAtlas.Ch02.finite_fiber_constant_factors
#print axioms GenesisAtlas.Ch02.first_lost
#print axioms GenesisAtlas.Ch02.doubled_descends
#print axioms GenesisAtlas.Ch02.retraction_injective_on_cycles
#print axioms GenesisAtlas.Ch02.retraction_preserves_nonzero_homology
#print axioms GenesisAtlas.Ch02.attachment_kills_cycle_keeping_names
#print axioms GenesisAtlas.Ch02.zero_is_nonzero_homology_on_open_loop
#print axioms GenesisAtlas.Ch02.no_insts_no_separation
#print axioms GenesisAtlas.Ch02.applyDelta_single
#print axioms GenesisAtlas.Ch02.applyDelta_pair
#print axioms GenesisAtlas.Ch02.cost1_insufficient_R2L
#print axioms GenesisAtlas.Ch02.validResponse_R2L
#print axioms GenesisAtlas.Ch02.deltaMarkedAlpha_valid
#print axioms GenesisAtlas.Ch02.deltaMarkedOmega_valid
#print axioms GenesisAtlas.Ch02.deltaBL_valid
#print axioms GenesisAtlas.Ch02.deltaBD_valid
#print axioms GenesisAtlas.Ch02.mu2_unary_unique_R2L
#print axioms GenesisAtlas.Ch02.markedAlpha_markedOmega_datum_swap_iso
#print axioms GenesisAtlas.Ch02.reversed_order_fails
#print axioms GenesisAtlas.Ch02.uniform_rule_erases_separation
#print axioms GenesisAtlas.Ch02.exchange_delta_cost_3_2
#print axioms GenesisAtlas.Ch02.liveWired_answered
#print axioms GenesisAtlas.Ch02.warrants_answered_iff
#print axioms GenesisAtlas.Ch02.list_warrants_answered_iff_dec
#print axioms GenesisAtlas.Ch02.defeat_tapped_motor
#print axioms GenesisAtlas.Ch02.defeat_public_cue
#print axioms GenesisAtlas.Ch02.defeat_earlier_replay
#print axioms GenesisAtlas.Ch02.defeat_disjoint_pair
#print axioms GenesisAtlas.Ch02.orbit_coverage_does_not_entail_answered

-- GenesisAtlas.Ch03 (51 public theorems)
#print axioms GenesisAtlas.Ch03.removeAll_nil
#print axioms GenesisAtlas.Ch03.removeAll_cons
#print axioms GenesisAtlas.Ch03.nodup_subset_length
#print axioms GenesisAtlas.Ch03.removeAll_nodup
#print axioms GenesisAtlas.Ch03.removeAll_length
#print axioms GenesisAtlas.Ch03.demand_accounting
#print axioms GenesisAtlas.Ch03.supplied_tag_separates
#print axioms GenesisAtlas.Ch03.old_image_injective
#print axioms GenesisAtlas.Ch03.off_image_not_implied
#print axioms GenesisAtlas.Ch03.observation_not_implied
#print axioms GenesisAtlas.Ch03.repair_not_implied
#print axioms GenesisAtlas.Ch03.refusal_token_round_trip_changes_input
#print axioms GenesisAtlas.Ch03.refusal_token_not_recovered
#print axioms GenesisAtlas.Ch03.carrier_card_table_disagrees_with_higher
#print axioms GenesisAtlas.Ch03.answer_transport_free_bits
#print axioms GenesisAtlas.Ch03.indecomposable_singleton
#print axioms GenesisAtlas.Ch03.not_indecomposable_long
#print axioms GenesisAtlas.Ch03.indecomposable_iff
#print axioms GenesisAtlas.Ch03.iso_preserves_indecomp
#print axioms GenesisAtlas.Ch03.iso_letters
#print axioms GenesisAtlas.Ch03.fin_pigeonhole
#print axioms GenesisAtlas.Ch03.unequal_fin_monoids_not_iso
#print axioms GenesisAtlas.Ch03.swapFin2_involutive
#print axioms GenesisAtlas.Ch03.fin26_not_inj_into_fin2
#print axioms GenesisAtlas.Ch03.postnikov_preserves_pi0_refutes_sn_tower
#print axioms GenesisAtlas.Ch03.table_ne_base_stage_zero
#print axioms GenesisAtlas.Ch03.mss2_ne_s2_base
#print axioms GenesisAtlas.Ch03.no_alphabet_matches_stages_one_two
#print axioms GenesisAtlas.Ch03.sn_import_does_not_derive_apart
#print axioms GenesisAtlas.Ch03.not_eliminable_of_obstruction
#print axioms GenesisAtlas.Ch03.LawfulLift.sectionLaw
#print axioms GenesisAtlas.Ch03.LawfulLift.embed_inj
#print axioms GenesisAtlas.Ch03.LawfulLift.retract_off_image_none
#print axioms GenesisAtlas.Ch03.LawfulLift.preservesPrior
#print axioms GenesisAtlas.Ch03.no_zeroCost_lift_unit_to_bool
#print axioms GenesisAtlas.Ch03.oracle_sum_cheat_blocked_by_zeroCost_surj
#print axioms GenesisAtlas.Ch03.rule1_elimination_nonvacuous
#print axioms GenesisAtlas.Ch03.repCompat_blocks_obstruction_resolution
#print axioms GenesisAtlas.Ch03.resolves_blocks_constant_report_on_bool
#print axioms GenesisAtlas.Ch03.zero_glyph_stage_resolves_bool_identity
#print axioms GenesisAtlas.Ch03.eliminate_not_minimalLift
#print axioms GenesisAtlas.Ch03.stuck_not_resolvable
#print axioms GenesisAtlas.Ch03.minimalLift_rules_out_zero_cost
#print axioms GenesisAtlas.Ch03.minimalLift_cost_unique
#print axioms GenesisAtlas.Ch03.blind_tower_never_resolves
#print axioms GenesisAtlas.Ch03.bounded_capacity_forces_obstruction
#print axioms GenesisAtlas.Ch03.capacity_lower_bound_of_resolves
#print axioms GenesisAtlas.Ch03.cantor_no_surjection
#print axioms GenesisAtlas.Ch03.pow2_ge_succ
#print axioms GenesisAtlas.Ch03.backlog_never_zero
#print axioms GenesisAtlas.Ch03.frugal_delta

-- GenesisAtlas.Ch04 (17 public theorems)
#print axioms GenesisAtlas.Ch04.no_static_next_predictor
#print axioms GenesisAtlas.Ch04.no_static_next_need_decoder
#print axioms GenesisAtlas.Ch04.sameReportTree_blinds_strategy
#print axioms GenesisAtlas.Ch04.sameReportTree_iff_obsTrajectory
#print axioms GenesisAtlas.Ch04.strict_horizon_separation
#print axioms GenesisAtlas.Ch04.no_adaptive_strategy_recovers_both_complementary_bits
#print axioms GenesisAtlas.Ch04.compSys_resolves_single_bit_at_horizon_one
#print axioms GenesisAtlas.Ch04.disturb_erases
#print axioms GenesisAtlas.Ch04.disturb_pairwise_detectable
#print axioms GenesisAtlas.Ch04.disturb_strategy_collision
#print axioms GenesisAtlas.Ch04.disturb_no_xor_recovery
#print axioms GenesisAtlas.Ch04.present_arrangement_blind_to_A
#print axioms GenesisAtlas.Ch04.endogenous_self_improvement_unlocks_A
#print axioms GenesisAtlas.Ch04.structural_limit_B_survives_all_self_improvement
#print axioms GenesisAtlas.Ch04.echoRep_inv
#print axioms GenesisAtlas.Ch04.mirror_pooling_cannot_recover_handedness
#print axioms GenesisAtlas.Ch04.mirror_transverse_channel_resolves

-- GenesisAtlas.Ch05 (36 public theorems)
#print axioms GenesisAtlas.Ch05.triangle_local_edges_valid_but_no_global_2coloring
#print axioms GenesisAtlas.Ch05.coherent_r12_inj
#print axioms GenesisAtlas.Ch05.coherent_r21_inj
#print axioms GenesisAtlas.Ch05.one_way_round_trip_not_coherent
#print axioms GenesisAtlas.Ch05.sharedCore_fst_inj
#print axioms GenesisAtlas.Ch05.sharedCore_snd_inj
#print axioms GenesisAtlas.Ch05.partial_coherent_non_total_example
#print axioms GenesisAtlas.Ch05.r12_inj_with_r21_collapse_not_coherent
#print axioms GenesisAtlas.Ch05.common_carrier_requires_partial_matching
#print axioms GenesisAtlas.Ch05.coherent_implies_partial_matching
#print axioms GenesisAtlas.Ch05.asymmetric_collapse_fails_partial_matching
#print axioms GenesisAtlas.Ch05.even_parity_code_injective_on_first_two
#print axioms GenesisAtlas.Ch05.path_cochain_determined_by_diff_and_offset
#print axioms GenesisAtlas.Ch05.validViewTag_iff_proper_coloring
#print axioms GenesisAtlas.Ch05.view_conflict_self_loop_blocks_all_tags
#print axioms GenesisAtlas.Ch05.sender_view_k2_needs_three_tags
#print axioms GenesisAtlas.Ch05.joint_adequate_while_each_observer_obstructed
#print axioms GenesisAtlas.Ch05.pairwise_coherent_triple_monodromy_fails
#print axioms GenesisAtlas.Ch05.triple_monodromy_forces_collapse
#print axioms GenesisAtlas.Ch05.triple_monodromy_no_inhabited_carrier
#print axioms GenesisAtlas.Ch05.empty_carrier_vacuously_commutes
#print axioms GenesisAtlas.Ch05.tokenPath_names
#print axioms GenesisAtlas.Ch05.faithful_iff_noDrift
#print axioms GenesisAtlas.Ch05.tracking_closes
#print axioms GenesisAtlas.Ch05.subBundle_lifts_path
#print axioms GenesisAtlas.Ch05.cover_refinement_preserves_drift
#print axioms GenesisAtlas.Ch05.twisted_no_faithful_carrier
#print axioms GenesisAtlas.Ch05.twisted_refinement_no_faithful_carrier
#print axioms GenesisAtlas.Ch05.flatBundle_has_faithful_carrier
#print axioms GenesisAtlas.Ch05.cycle3_coboundary_even
#print axioms GenesisAtlas.Ch05.cycle3_all_true_not_coboundary
#print axioms GenesisAtlas.Ch05.path_every_1cochain_is_coboundary
#print axioms GenesisAtlas.Ch05.cycle3_coboundary_iff_even
#print axioms GenesisAtlas.Ch05.cycle3_single_defect_not_coboundary
#print axioms GenesisAtlas.Ch05.int_cycle3_coboundary_sum_zero
#print axioms GenesisAtlas.Ch05.int_cycle3_222_not_coboundary

-- GenesisAtlas.Ch06 (15 public theorems)
#print axioms GenesisAtlas.Ch06.chshTerm_pm_two
#print axioms GenesisAtlas.Ch06.finite_chsh_bound
#print axioms GenesisAtlas.Ch06.sumWeighted_chshTerm_decomp
#print axioms GenesisAtlas.Ch06.pr_box_no_global_distribution
#print axioms GenesisAtlas.Ch06.pr_box_locally_consistent
#print axioms GenesisAtlas.Ch06.int_pos_sub_neg
#print axioms GenesisAtlas.Ch06.sumInt_eq_pos_sub_neg
#print axioms GenesisAtlas.Ch06.sumSignedWeighted_eq_pos_sub_neg
#print axioms GenesisAtlas.Ch06.sumSignedWeighted_chshTerm_decomp
#print axioms GenesisAtlas.Ch06.pr_box_signed_negative_mass_lower_bound
#print axioms GenesisAtlas.Ch06.pr_box_signed_negative_mass_tight
#print axioms GenesisAtlas.Ch06.chsh_14_5_gt_classical
#print axioms GenesisAtlas.Ch06.chsh_14_5_lt_tsirelson_sq
#print axioms GenesisAtlas.Ch06.five_14_5_tuples_share_score
#print axioms GenesisAtlas.Ch06.five_14_5_tuples_pairwise_distinct

-- GenesisAtlas.Ch07 (46 public theorems)
#print axioms GenesisAtlas.Ch07.total_authorization_requires_adequacy
#print axioms GenesisAtlas.Ch07.split_fiber_blocks_total_authorization
#print axioms GenesisAtlas.Ch07.self_receipt_splits_validity
#print axioms GenesisAtlas.Ch07.self_receipt_blocks_authorization
#print axioms GenesisAtlas.Ch07.complete_receipt_decides_toy_contract
#print axioms GenesisAtlas.Ch07.acceptance_bit_true_iff
#print axioms GenesisAtlas.Ch07.acceptance_bit_decides_of_sound_complete
#print axioms GenesisAtlas.Ch07.no_total_decider_blocks_sound_complete_authorization
#print axioms GenesisAtlas.Ch07.closed_two_sided_terminalization_is_acceptance_complete
#print axioms GenesisAtlas.Ch07.no_total_decider_blocks_closed_two_sided_terminalization
#print axioms GenesisAtlas.Ch07.finite_closed_terminalizer_remains_possible
#print axioms GenesisAtlas.Ch07.padTree_runs
#print axioms GenesisAtlas.Ch07.unroll_runs
#print axioms GenesisAtlas.Ch07.drive_bisim
#print axioms GenesisAtlas.Ch07.same_under_bisim
#print axioms GenesisAtlas.Ch07.no_call_collision
#print axioms GenesisAtlas.Ch07.disturb_schedule_no_xor
#print axioms GenesisAtlas.Ch07.agent_sealed_bisim
#print axioms GenesisAtlas.Ch07.agent_no_grant
#print axioms GenesisAtlas.Ch07.agent_requires_call
#print axioms GenesisAtlas.Ch07.agent_requires_memory
#print axioms GenesisAtlas.Ch07.decodeBool_encode
#print axioms GenesisAtlas.Ch07.idleSched_mem
#print axioms GenesisAtlas.Ch07.agent_access_wins
#print axioms GenesisAtlas.Ch07.agent_exact_boundary
#print axioms GenesisAtlas.Ch07.agent_replay_no_grant
#print axioms GenesisAtlas.Ch07.runOpen_zero
#print axioms GenesisAtlas.Ch07.runOpen_succ
#print axioms GenesisAtlas.Ch07.same_decision_of_agree
#print axioms GenesisAtlas.Ch07.agree_all_depths
#print axioms GenesisAtlas.Ch07.answer_unique
#print axioms GenesisAtlas.Ch07.persistent_inability
#print axioms GenesisAtlas.Ch07.no_finite_certificate_of_open_alternatives
#print axioms GenesisAtlas.Ch07.witness_sealed_blind
#print axioms GenesisAtlas.Ch07.witness_same_prefix
#print axioms GenesisAtlas.Ch07.witness_retrieve
#print axioms GenesisAtlas.Ch07.witness_eventually_reads
#print axioms GenesisAtlas.Ch07.witness_cannot_certify_exhaustion
#print axioms GenesisAtlas.Ch07.inspect_silent
#print axioms GenesisAtlas.Ch07.inspect_live
#print axioms GenesisAtlas.Ch07.witness_exhaustion_by_D_iff
#print axioms GenesisAtlas.Ch07.accomplish_target_without_knowing_prestate
#print axioms GenesisAtlas.Ch07.know_without_certify_gap
#print axioms GenesisAtlas.Ch07.certify_succeeds_with_anchored_witness
#print axioms GenesisAtlas.Ch07.action_coupled_self_certification_blocked
#print axioms GenesisAtlas.Ch07.inert_self_certification_succeeds

-- GenesisAtlas.Ch08 (22 public theorems)
#print axioms GenesisAtlas.Ch08.related_refl
#print axioms GenesisAtlas.Ch08.related_symm
#print axioms GenesisAtlas.Ch08.related_trans
#print axioms GenesisAtlas.Ch08.related_mono
#print axioms GenesisAtlas.Ch08.word_kernel_agreement
#print axioms GenesisAtlas.Ch08.factored_report_preserves_related
#print axioms GenesisAtlas.Ch08.unfactored_report_splits_r0
#print axioms GenesisAtlas.Ch08.same_presentation_same_output
#print axioms GenesisAtlas.Ch08.four_step_authority_refusal_chain
#print axioms GenesisAtlas.Ch08.gen_wdp_73_arena_count
#print axioms GenesisAtlas.Ch08.thickened_affine_decide0_sound
#print axioms GenesisAtlas.Ch08.thickened_affine_decide1_sound
#print axioms GenesisAtlas.Ch08.thickened_affine_boundary_abstains
#print axioms GenesisAtlas.Ch08.thickened_affine_far_exterior_decided
#print axioms GenesisAtlas.Ch08.thickened_affine_dyadic_covering_bound
#print axioms GenesisAtlas.Ch08.receipt_verification_independent_of_jurisdiction
#print axioms GenesisAtlas.Ch08.irrefl_cut_iff_observer_separates
#print axioms GenesisAtlas.Ch08.antisym_excess_loop_zero
#print axioms GenesisAtlas.Ch08.antisym_excess_skew
#print axioms GenesisAtlas.Ch08.antisym_excess_raising_is_coboundary
#print axioms GenesisAtlas.Ch08.carrier_identification_breaks_same23_loop
#print axioms GenesisAtlas.Ch08.all_frontier_items_remain_open
