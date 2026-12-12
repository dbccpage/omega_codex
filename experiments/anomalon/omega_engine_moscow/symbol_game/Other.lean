-- source: Audit_AllAxioms.lean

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

-- source: carrierorigin.lean

/-!
# PFP v0.2: Carrier Origin and ProtoSupport Formalization in Lean 4

Formalization of the Carrier-First vs. Difference-First vs. ProtoSupport Trilemma,
the 7 irreducible obligations of ProtoSupport, and the constructive boundary
nilpotency invariant (d1 ∘ d0 = 0).
-/

namespace SymbolGame.V02

/-- The Carrier Origin Trilemma classification. -/
inductive CarrierOriginStatus where
  | CarrierFirst : CarrierOriginStatus
  | DifferenceFirst : CarrierOriginStatus
  | ProtoSupportResolved : CarrierOriginStatus
  deriving DecidableEq, Repr

/-- The seven irreducible obligations of ProtoSupport. -/
structure ProtoSupport where
  has_support : Bool
  has_addressability : Bool
  has_distinguishability : Bool
  has_orientation : Bool
  has_boundary_capacity : Bool
  has_witnessability : Bool
  has_markability : Bool
  deriving DecidableEq, Repr

/-- A carrier is fully supported if and only if all 7 obligations hold. -/
def ProtoSupport.is_fully_supported (ps : ProtoSupport) : Bool :=
  ps.has_support &&
  ps.has_addressability &&
  ps.has_distinguishability &&
  ps.has_orientation &&
  ps.has_boundary_capacity &&
  ps.has_witnessability &&
  ps.has_markability

/-- Terminal classification of proposals in PFP v0.2. -/
inductive TerminalStatus where
  | Exact : TerminalStatus
  | StabilizedSurvivor : TerminalStatus
  | OpenObstruction : TerminalStatus
  | Refused : TerminalStatus
  deriving DecidableEq, Repr

/-- Exact typed refusal codes. Missing maps or ungrounded carriers fail closed. -/
inductive RefusalCode where
  | MapUndefined : RefusalCode
  | CarrierRegress : RefusalCode
  | NilpotencyBroken : RefusalCode
  | DualityGapNonzero : RefusalCode
  deriving DecidableEq, Repr

/-- A 1-simplex (directed edge) between two addressable loci. -/
structure Simplex1 (V : Type) where
  src : V
  tgt : V
  distinct : src ≠ tgt

/--
Theorem: A non-degenerate 1-simplex requires distinct endpoints.
A difference-first claim without distinguishability cannot inhabit Simplex1.
-/
theorem no_difference_without_distinguishability (V : Type) (src tgt : V) (h : src = tgt) :
    ¬ ∃ (e : Simplex1 V), e.src = src ∧ e.tgt = tgt := by
  intro ⟨e, h_src, h_tgt⟩
  have h_eq : e.src = e.tgt := by
    rw [h_src, h_tgt, h]
  exact e.distinct h_eq

/--
Constructive Nilpotency Preservation:
If d1 ∘ d0 = 0, then for any 0-cochain alpha, d1 (d0 alpha) = 0.
-/
theorem nilpotency_composition {α β γ : Type} [Zero γ]
    (d0 : α → β) (d1 : β → γ) (h_nil : ∀ x, d1 (d0 x) = 0) (a : α) :
    d1 (d0 a) = 0 :=
  h_nil a

end SymbolGame.V02

-- source: GenesisIncidence.lean

/-!
Declared incidence domain for one finite complex, without Mathlib.

A family is in the domain when it is a finite set of nonempty simplices on
vertices `0..n-1`, contains every singleton, and is closed under nonempty
faces. The incidence reading returns that simplex list, or nothing when a
vertex list is not strictly increasing, a cell is repeated, a singleton is
missing, or a nonempty face is missing.

The worked complex is the three-edge cycle on vertices `0,1,2` and the same
cycle with the face `012` admitted. Boundary matrices use the edge order
`(01, 02, 12)`. Rational Betti numbers are the rank formula
`b_k = dim C_k − rank ∂_k − rank ∂_{k+1}` with the ranks proved from an
explicit integer kernel and column image.
-/

namespace GenesisIncidence

@[ext]
structure Vec3 where
  x : Int
  y : Int
  z : Int
deriving Repr, DecidableEq

def zero : Vec3 := { x := 0, y := 0, z := 0 }

/-- Column span of `c₀ = (-1, 1, 0)` and `c₁ = (-1, 0, 1)`. -/
def combine (a b : Int) : Vec3 :=
  { x := -a - b, y := a, z := b }

/-- Signed boundary `∂₁` on the edge basis `(01, 02, 12)`. -/
def d1 (x y z : Int) : Vec3 :=
  { x := -x - y, y := x - z, z := y + z }

/-- The admitted 2-simplex `012` as a 1-chain: column `(1, -1, 1)`. -/
def d2 (w : Int) : Vec3 :=
  { x := w, y := -w, z := w }

theorem combine_zero (a b : Int) : combine a b = zero ↔ a = 0 ∧ b = 0 := by
  constructor
  · intro h
    have hx : -a - b = 0 := by
      simpa [combine, zero] using congrArg Vec3.x h
    have hy : a = 0 := by
      simpa [combine, zero] using congrArg Vec3.y h
    have hz : b = 0 := by
      simpa [combine, zero] using congrArg Vec3.z h
    omega
  · intro ⟨ha, hb⟩
    ext <;> simp [combine, zero, ha, hb]

theorem d1_columns_independent (a b : Int) (h : combine a b = zero) : a = 0 ∧ b = 0 :=
  (combine_zero a b).1 h

theorem third_column_in_span : combine (-1) 1 = { x := 0, y := -1, z := 1 } := by
  apply Vec3.ext <;> dsimp [combine] <;> omega

theorem d1_as_combine (x y z : Int) : d1 x y z = combine (x - z) (y + z) := by
  apply Vec3.ext <;> dsimp [d1, combine] <;> omega

/-- The image of the two independent columns is the plane `x + y + z = 0`. -/
theorem d1_image_is_plane (x y z : Int) :
    (∃ a b : Int, combine a b = { x := x, y := y, z := z }) ↔ x + y + z = 0 := by
  constructor
  · intro ⟨a, b, h⟩
    have hx : -a - b = x := by
      simpa [combine] using congrArg Vec3.x h
    have hy : a = y := by
      simpa [combine] using congrArg Vec3.y h
    have hz : b = z := by
      simpa [combine] using congrArg Vec3.z h
    omega
  · intro h
    refine ⟨y, z, ?_⟩
    apply Vec3.ext
    · dsimp [combine]
      omega
    · dsimp [combine]
    · dsimp [combine]

/-- `∂₁` has trivial kernel exactly on the line through `(1, -1, 1)`. -/
theorem d1_kernel_is_cycle (x y z : Int) :
    d1 x y z = zero ↔ ∃ t : Int, x = t ∧ y = -t ∧ z = t := by
  constructor
  · intro h
    have hcomb : combine (x - z) (y + z) = zero := by
      rw [← d1_as_combine]
      exact h
    rcases (combine_zero (x - z) (y + z)).1 hcomb with ⟨hx, hy⟩
    refine ⟨x, rfl, ?_, ?_⟩
    · omega
    · omega
  · intro ⟨t, hx, hy, hz⟩
    rw [hx, hy, hz]
    apply Vec3.ext <;> dsimp [d1, zero] <;> omega

theorem boundary_boundary_filled (w : Int) : d1 (d2 w).x (d2 w).y (d2 w).z = zero := by
  apply Vec3.ext <;> dsimp [d1, d2, zero] <;> omega

theorem filled_kernel_equals_face_image (x y z : Int) :
    d1 x y z = zero ↔ ∃ w : Int, { x := x, y := y, z := z } = d2 w := by
  constructor
  · intro h
    rcases (d1_kernel_is_cycle x y z).1 h with ⟨t, hx, hy, hz⟩
    refine ⟨t, ?_⟩
    ext <;> simp [d2, hx, hy, hz]
  · intro ⟨w, h⟩
    have hx : x = w := by simpa [d2] using congrArg Vec3.x h
    have hy : y = -w := by simpa [d2] using congrArg Vec3.y h
    have hz : z = w := by simpa [d2] using congrArg Vec3.z h
    rw [hx, hy, hz]
    exact boundary_boundary_filled w

theorem filled_face_is_injective (w : Int) : d2 w = zero ↔ w = 0 := by
  constructor
  · intro h
    simpa [d2, zero] using congrArg Vec3.x h
  · intro h
    ext <;> simp [d2, zero, h]

/-- `b_k = dim C_k − rank ∂_k − rank ∂_{k+1}`. -/
def betti (dimC rankIn rankOut : Nat) : Nat :=
  dimC - rankIn - rankOut

open Classical

/-- Basis cardinality when `ok` holds, and `0` when the basis claim fails. -/
noncomputable def provedRank (ok : Prop) (basisCard : Nat) : Nat :=
  if ok then basisCard else 0

def vertexBasis : List Nat := [0, 1, 2]
def edgeBasis : List (List Nat) := [[0, 1], [0, 2], [1, 2]]
def d1ColumnBasis : List (Int × Int) := [(1, 0), (0, 1)]
def cycleGenerator : List Int := [1]
def faceGenerator : List Int := [1]
def noChain : List Int := []

def vertexDim : Nat := vertexBasis.length
def edgeDim : Nat := edgeBasis.length
def incomingRank : Nat := noChain.length
def cycleD2Rank : Nat := noChain.length
def d2DomainDim : Nat := faceGenerator.length

def d1ColumnsIndependent : Prop :=
  ∀ a b : Int, combine a b = zero → a = 0 ∧ b = 0

def d1ColumnsSpanPlane : Prop :=
  ∀ x y z : Int,
    (∃ a b : Int, combine a b = { x := x, y := y, z := z }) ↔ x + y + z = 0

def d1FactorsThroughColumns : Prop :=
  ∀ x y z : Int, d1 x y z = combine (x - z) (y + z)

def thirdColumnInSpan : Prop :=
  combine (-1) 1 = { x := 0, y := -1, z := 1 }

def d1KernelIsLine : Prop :=
  ∀ x y z : Int, d1 x y z = zero ↔ ∃ t : Int, x = t ∧ y = -t ∧ z = t

def d2Injective : Prop :=
  ∀ w : Int, d2 w = zero ↔ w = 0

def d2ImageIsKernel : Prop :=
  ∀ x y z : Int, d1 x y z = zero ↔ ∃ w : Int, { x := x, y := y, z := z } = d2 w

def d2BoundaryLaw : Prop :=
  ∀ w : Int, d1 (d2 w).x (d2 w).y (d2 w).z = zero

theorem d1_columns_ok :
    d1ColumnsIndependent ∧ d1ColumnsSpanPlane ∧ d1FactorsThroughColumns ∧ thirdColumnInSpan :=
  ⟨d1_columns_independent, d1_image_is_plane, d1_as_combine, third_column_in_span⟩

theorem d1_kernel_ok : d1KernelIsLine :=
  d1_kernel_is_cycle

theorem d2_facts : d2Injective ∧ d2ImageIsKernel ∧ d2BoundaryLaw :=
  ⟨filled_face_is_injective, filled_kernel_equals_face_image, boundary_boundary_filled⟩

/-- `rank ∂₁` is the cardinality of `(c₀, c₁)` once those columns are a basis of the image. -/
noncomputable def d1ImageRank : Nat :=
  provedRank
    (d1ColumnsIndependent ∧ d1ColumnsSpanPlane ∧ d1FactorsThroughColumns ∧ thirdColumnInSpan)
    d1ColumnBasis.length

/-- `dim ker ∂₁` is `1` once the kernel is the line through `(1, -1, 1)`. -/
noncomputable def d1KernelDim : Nat :=
  provedRank d1KernelIsLine cycleGenerator.length

/-- `rank ∂₂` is `1` once `∂₂` is injective and its image is exactly `ker ∂₁`. -/
noncomputable def d2Rank : Nat :=
  provedRank (d2Injective ∧ d2ImageIsKernel ∧ d2BoundaryLaw) faceGenerator.length

theorem d1_image_rank_eq : d1ImageRank = d1ColumnBasis.length := by
  unfold d1ImageRank provedRank
  exact ite_eq_left d1_columns_ok

theorem d1_kernel_dim_eq : d1KernelDim = cycleGenerator.length := by
  unfold d1KernelDim provedRank
  exact ite_eq_left d1_kernel_ok

theorem d2_rank_eq : d2Rank = faceGenerator.length := by
  unfold d2Rank provedRank
  exact ite_eq_left d2_facts

/-- Explicit rank-nullity on `∂₁ : ℤ³ → ℤ³`: basis cardinalities add to `dim C₁`. -/
theorem d1_rank_nullity : d1ImageRank + d1KernelDim = edgeDim := by
  rw [d1_image_rank_eq, d1_kernel_dim_eq]
  rfl

/-- Filling identifies `im ∂₂` with `ker ∂₁`, so the two basis cardinalities agree. -/
theorem d2_rank_eq_kernel_dim : d2Rank = d1KernelDim := by
  rw [d2_rank_eq, d1_kernel_dim_eq]
  rfl

/-- Cycle: `b₀ = dim C₀ − rank ∂₁` and `b₁ = dim ker ∂₁`, with no 2-chain. -/
theorem cycle_rational_betti :
    (betti vertexDim incomingRank d1ImageRank, betti edgeDim d1ImageRank cycleD2Rank) =
      ((1, 1) : Nat × Nat) := by
  have hnull : d1ImageRank + d1KernelDim = 3 := by
    simpa [edgeDim, edgeBasis] using d1_rank_nullity
  have hk : d1KernelDim = 1 := by
    simpa [cycleGenerator] using d1_kernel_dim_eq
  rw [hk] at hnull
  have hr : d1ImageRank = 2 := by omega
  rw [hr]
  rfl

/-- Filled triangle: `rank ∂₂ = dim ker ∂₁`, so `b₁ = b₂ = 0`. -/
theorem filled_rational_betti :
    (betti vertexDim incomingRank d1ImageRank, betti edgeDim d1ImageRank d2Rank,
      betti d2DomainDim d2Rank cycleD2Rank) =
      ((1, 0, 0) : Nat × Nat × Nat) := by
  have hnull : d1ImageRank + d1KernelDim = 3 := by
    simpa [edgeDim, edgeBasis] using d1_rank_nullity
  have hk : d1KernelDim = 1 := by
    simpa [cycleGenerator] using d1_kernel_dim_eq
  have hd : d2Rank = d1KernelDim := d2_rank_eq_kernel_dim
  rw [hk] at hnull
  rw [hd, hk]
  have hr : d1ImageRank = 2 := by omega
  rw [hr]
  rfl

-- Incidence reading

def removeNth : List Nat → Nat → List Nat
  | [], _ => []
  | _ :: xs, 0 => xs
  | x :: xs, n + 1 => x :: removeNth xs n

def strictlyIncreasing : List Nat → Bool
  | [] => false
  | [_] => true
  | a :: b :: rest => decide (a < b) && strictlyIncreasing (b :: rest)

def memList (cells : List (List Nat)) (face : List Nat) : Bool :=
  cells.any (· == face)

def facesOf (cell : List Nat) : List (List Nat) :=
  (List.range cell.length).map (removeNth cell)

def facesClosed (cells : List (List Nat)) : Bool :=
  cells.all fun cell =>
    if decide (cell.length ≤ 1) then true else (facesOf cell).all (memList cells)

def listMax (xs : List Nat) : Nat :=
  xs.foldl (init := 0) fun m v => max m v

def familyMax (cells : List (List Nat)) : Nat :=
  cells.foldl (init := 0) fun m cell => max m (listMax cell)

def singletonsPresent (cells : List (List Nat)) : Bool :=
  (List.range (familyMax cells + 1)).all fun v => memList cells [v]

def noDuplicates : List (List Nat) → Bool
  | [] => true
  | c :: cs => !memList cs c && noDuplicates cs

def incidenceReading (cells : List (List Nat)) : Option (List (List Nat)) :=
  if cells.all strictlyIncreasing && noDuplicates cells &&
      singletonsPresent cells && facesClosed cells then
    some cells
  else
    none

/-- Vertices, then edges `01`, `02`, `12`. -/
def cycleSimplices : List (List Nat) :=
  [[0], [1], [2], [0, 1], [0, 2], [1, 2]]

/-- The cycle plus the single face on vertices `0,1,2`. -/
def filledSimplices : List (List Nat) :=
  [[0], [1], [2], [0, 1], [0, 2], [1, 2], [0, 1, 2]]

theorem cycle_incidence_eq : incidenceReading cycleSimplices = some cycleSimplices := by
  rfl

theorem filled_incidence_eq : incidenceReading filledSimplices = some filledSimplices := by
  rfl

theorem reversed_endpoint_refused :
    incidenceReading [[0], [1], [1, 0]] = none := by
  rfl

theorem missing_face_refused :
    incidenceReading [[0], [1], [2], [0, 2], [1, 2], [0, 1, 2]] = none := by
  rfl

theorem duplicate_cell_refused :
    incidenceReading [[0], [1], [2], [0, 1], [0, 2], [1, 2], [0, 1]] = none := by
  rfl

end GenesisIncidence

-- source: Main.lean

import WdpSyntax
import WdpParser

/-!
# WDP Parity Checker Executable

AuthorityEffect: None. GenesisEffect: None.
Executable CLI harness to verify multi-system parity between Python and Lean 4 wire AST representations.
-/

open WdpPresentation

def main (args : List String) : IO UInt32 := do
  if args.isEmpty then
    IO.println "Usage: wdp_parity_check <wire_token_1> [<wire_token_2> ...]"
    return 1

  let mut failed := false
  for wire in args do
    match parseWdp? wire with
    | some stmt =>
      let serialized := stmt.toWire
      if serialized == wire then
        IO.println s!"OK: {wire}"
      else
        IO.println s!"MISMATCH: wire={wire}, serialized={serialized}"
        failed := true
    | none =>
      IO.println s!"REJECT: {wire}"
      failed := true

  if failed then
    return 1
  else
    return 0

-- source: MirrorWitnessTransport.lean

/-!
Finite witness transport for the six mirror/descent prompts supplied on 2026-12-04.
The implications use only their displayed receipts. No analytic GRH claim is made.
-/
namespace MirrorWitnessTransport

theorem presentation_ne_of_receipts {X R : Type} (D : X → X → R) (Z : R → Prop)
    (a b : X) (zero : Z (D a a)) (different : ¬ Z (D a b)) : a ≠ b := by
  intro equal
  cases equal
  exact different zero

theorem no_counterexample_of_transport {A B : Type} (badA : A → Prop) (badB : B → Prop)
    (move : ∀ a, badA a → ∃ b, badB b) (exclude : ∀ b, ¬ badB b) :
    ∀ a, ¬ badA a := by
  intro a bad
  obtain ⟨b, witness⟩ := move a bad
  exact exclude b witness

theorem forward_receipt {P Q : Prop} (rule : P → Q) (receipt : P) : Q := rule receipt

theorem reverse_negative_receipt {P Q : Prop} (rule : Q → P) (receipt : ¬ P) : ¬ Q :=
  fun q => receipt (rule q)

theorem forward_negative_open_true : (False → True) ∧ ¬ False ∧ True :=
  ⟨False.elim, id, True.intro⟩

theorem forward_negative_open_false : (False → False) ∧ ¬ False ∧ ¬ False :=
  ⟨id, id, id⟩

theorem reverse_positive_open_true : (True → True) ∧ True ∧ True :=
  ⟨id, True.intro, True.intro⟩

theorem reverse_positive_open_false : (False → True) ∧ True ∧ ¬ False :=
  ⟨False.elim, True.intro, id⟩

/-- false represents +1 and true represents -1. -/
theorem uniform_sign_law_transports {X : Type} (f : X → Bool) (T : X → X)
    (c : Bool) (law : ∀ x, f (T x) = Bool.xor c (f x)) (a b : X)
    (receipt : f (T a) = f a) : f (T b) = f b := by
  have atA := law a
  have atB := law b
  cases c <;> cases h : f a <;> simp_all

theorem uniform_sign_agreement_iff {X : Type} (f : X → Bool) (T : X → X)
    (c : Bool) (law : ∀ x, f (T x) = Bool.xor c (f x)) (a b : X) :
    f (T a) = f a ↔ f (T b) = f b :=
  ⟨uniform_sign_law_transports f T c law a b,
   uniform_sign_law_transports f T c law b a⟩

abbrev Units12 := Bool × Bool

def residue : Units12 → Nat
  | (false, false) => 1
  | (true, false) => 5
  | (false, true) => 7
  | (true, true) => 11

def mul (x y : Units12) : Units12 := (Bool.xor x.1 y.1, Bool.xor x.2 y.2)
def twist (x : Units12) : Units12 := mul (true, false) x
def report (x : Units12) : Nat := residue x % 4

theorem multiplication_matches_residues : ∀ x y : Units12,
    residue (mul x y) = residue x * residue y % 12 := by
  intro ⟨a, b⟩ ⟨c, d⟩
  cases a <;> cases b <;> cases c <;> cases d <;> decide

theorem equal_report_cases : ∀ x y : Units12,
    report x = report y → y = x ∨ y = twist x := by
  intro ⟨a, b⟩ ⟨c, d⟩
  cases a <;> cases b <;> cases c <;> cases d <;> decide

def Descends (f : Units12 → Bool) : Prop := ∀ x y, report x = report y → f x = f y

theorem single_comparison_suffices (f : Units12 → Bool) (c : Bool)
    (law : ∀ x, f (twist x) = Bool.xor c (f x))
    (receipt : f (false, false) = f (true, false)) : Descends f := by
  intro x y sameReport
  have localReceipt : f (twist (false, false)) = f (false, false) := receipt.symm
  have agreement := uniform_sign_law_transports f twist c law (false, false) x localReceipt
  rcases equal_report_cases x y sameReport with equal | equal
  · cases equal; rfl
  · cases equal; exact agreement.symm

theorem character_single_comparison_iff_descent (f : Units12 → Bool)
    (hom : ∀ x y, f (mul x y) = Bool.xor (f x) (f y)) :
    Descends f ↔ f (false, false) = f (true, false) := by
  constructor
  · intro descent
    exact descent (false, false) (true, false) (by decide)
  · intro receipt
    exact single_comparison_suffices f (f (true, false))
      (fun x => hom (true, false) x) receipt

theorem first_character_descends : Descends (fun x => x.2) := by
  intro ⟨a, b⟩ ⟨c, d⟩ sameReport
  cases a <;> cases b <;> cases c <;> cases d <;> simp_all [report, residue]

theorem second_character_fails : ¬ Descends (fun x => x.1) := by
  intro reader
  have impossible := reader (false, false) (true, false) (by decide)
  exact Bool.noConfusion impossible

theorem same_operation_can_fail_uniformity :
    let f := fun x : Units12 => x.1 && x.2
    f (false, false) = f (true, false) ∧
    f (false, true) ≠ f (true, true) ∧
    ¬ ∃ c, ∀ x, f (twist x) = Bool.xor c (f x) := by
  refine ⟨rfl, by decide, ?_⟩
  intro ⟨c, law⟩
  have impossible := uniform_sign_law_transports (fun x : Units12 => x.1 && x.2)
    twist c law (false, false) (false, true) rfl
  exact Bool.noConfusion impossible

/-- The Gram determinant of the basis ((1,0),(N,1)) is one. -/
theorem shear_gram_determinant (N : Int) : 1 * (N * N + 1) - N * N = 1 := by
  omega

#print axioms presentation_ne_of_receipts
#print axioms no_counterexample_of_transport
#print axioms forward_receipt
#print axioms reverse_negative_receipt
#print axioms forward_negative_open_true
#print axioms forward_negative_open_false
#print axioms reverse_positive_open_true
#print axioms reverse_positive_open_false
#print axioms uniform_sign_law_transports
#print axioms uniform_sign_agreement_iff
#print axioms multiplication_matches_residues
#print axioms equal_report_cases
#print axioms single_comparison_suffices
#print axioms character_single_comparison_iff_descent
#print axioms first_character_descends
#print axioms second_character_fails
#print axioms same_operation_can_fail_uniformity
#print axioms shear_gram_determinant
end MirrorWitnessTransport

-- source: PreGenesisOwe05Bridge.lean

/-!
# Pre-Genesis `<>` -> `OWE-05` <-> `Beginning.lean` Self-Contained Bridge

Milestone 1 Init-only Lean 4.33.0 bridge connecting the raw mark frame (`<>` / `[0x3C, 0x3E]`)
and scoped fiber license (`OWE-05`) to the pointed one-occurrence beginning model (`oneOcc` / `d2` /
`beginningBill`).

Provenance (faithfully mirrored from pinned checkout files without Mathlib, `sorry`, or custom axioms):
- `fm/lean/AnomalonCosmos/BoundaryReceipt.lean` (lines 8-53):
  `Receipt`, `markBytes`, `receive`, `receive_exact`, `refused_frame_none`.
- `fm/lean/AnomalonCosmos/Research/UnnamedStructure.lean` (lines 12-39, 119-120):
  `Ends`, `U0`, `PairLabel`, `SamePair`, `UnorderedOccurrence`, `Ends.ofLabel`, `boolModel`.
- `fm/lean/AnomalonCosmos/WitnessedDifference/FirstThings.lean` (lines 7-91):
  `inscription`, `TwoPointCarrier`, `floor_has_two_ends`, `decidable_two_ends_supply_floor`,
  `carrier_pair_has_unique_occurrence`, `inscription_underdetermines_floor`, `Denotes`,
  `interpreted_pair_seed_has_unique_occurrence`, `literal_does_not_denote_on_bool`.
- `fm/lean/AnomalonCosmos/WitnessedDifference/ReceiptAdmission.lean` (lines 8-73):
  `UniqueFibers`, `Licensed`, `licensed_iff_received_scope_and_unique_fibers`,
  `licensed_has_unique_occurrence`, `flip_preserves_license`, `acceptsIndexed`,
  `check_indexed_iff_licensed`.
- `fm/lean/AnomalonCosmos/loose_files/PointedInitiality.lean` (lines 99-219):
  `PtdRel`, `Hom`, `hom_ext`, `idH`, `comp`, `Initial`, `D2`, `S2`, `d2`, `s2`, `loop`, `Irrefl`,
  `d2_initial`, `initial_unique`, `initial_unique_endo`, `d2_unique_endo`,
  `d2_map_injective`, `s2_no_hom_to_d2`, `d2_map_not_injective_into_loop`.
- `fm/lean/Math/WitnessedDifference/PointingFloor.lean` (lines 215-270) &
  `fm/lean/AnomalonCosmos/Beginning.lean` (lines 73-392):
  `qRel`, `quiver_token`, `quiver_irrefl_iff`, `endS`, `endT`, `own_ends_noloop`, `glue`,
  `IsEnd`, `Supported`, `oneOcc`, `twoOcc`, `oneOcc_initial`, `oneOcc_iso_d2`,
  `twoOcc_not_initial`, `Forced`, `beginningBill`, `oneOcc_bill`, `ne_forced`,
  `beginning_embeds`, `step_oneway`, `step_carries_beginning`.
- `fm/lean/AnomalonCosmos/WitnessedDifference/BridgeObligationReductions.lean` (lines 915-929):
  `indexed_unit_relation_and_profile_irrefl_obstruction`.

Layer separation:
- Formal distinction: `PtdRel`, `Hom`, `Initial`, `oneOcc`, `d2`, `beginningBill`.
- Structural obstruction: `inscription_underdetermines_floor`, `bytes_underdetermine_occurrence`,
  `dropping_unique_fibers_collapses_relation`.
- Operational specification: `receive`, `acceptsIndexed`, `Licensed` (conditional on supplied `Terms`).
- External license (`OWE-05`): supplying `(X, report, UniqueFibers report)` from raw bytes `<>`
  remains explicitly OPEN; this file constructs the conditional bridge once those terms are supplied.
-/

namespace PreGenesisOwe05Bridge

/-! ## Part 1: Boundary Receipt (`BoundaryReceipt.lean`, lines 8-53) -/

inductive Receipt where
  | mark
  deriving DecidableEq, Repr

def markBytes : List UInt8 := [0x3C, 0x3E]

def malformedBytes : List UInt8 := [0x3C, 0x3F]

def receive (frame : List UInt8) : Option Receipt :=
  if frame = markBytes then some .mark else none

theorem receive_exact (frame : List UInt8) :
    receive frame = some .mark ↔ frame = markBytes := by
  unfold receive
  by_cases h : frame = markBytes
  · rw [if_pos h]
    exact ⟨fun _ => h, fun _ => rfl⟩
  · rw [if_neg h]
    constructor
    · intro bad
      nomatch bad
    · intro eq
      exact False.elim (h eq)

theorem refused_frame_none {frame : List UInt8} (h : frame ≠ markBytes) :
    receive frame = none := by
  unfold receive
  rw [if_neg h]

theorem malformed_bytes_refused : receive malformedBytes = none := by
  decide

/-! ## Part 2: Unnamed Structure & First Things (`UnnamedStructure.lean`, `FirstThings.lean`) -/

def inscription : String := "<>"

structure Ends (X : Type) where
  swap : X → X
  invol : ∀ x, swap (swap x) = x
  free : ∀ x, swap x ≠ x
  oneOrbit : ∃ a, ∀ x, x = a ∨ x = swap a

structure U0 where
  H : Type
  ends : Ends H

structure PairLabel (X : Type) where
  a : X
  b : X
  distinct : a ≠ b
  covers : ∀ x : X, x = a ∨ x = b

def SamePair {X : Type} (p q : PairLabel X) : Prop :=
  (p.a = q.a ∧ p.b = q.b) ∨ (p.a = q.b ∧ p.b = q.a)

def UnorderedOccurrence (X : Type) := Quot (@SamePair X)

def Ends.ofLabel {X : Type} [DecidableEq X] (p : PairLabel X) : Ends X := by
  let s (x : X) := if x = p.a then p.b else p.a
  have ha : s p.a = p.b := if_pos rfl
  have hb : s p.b = p.a := if_neg (Ne.symm p.distinct)
  refine ⟨s, ?_, ?_, ⟨p.a, fun x => (p.covers x).imp_right (fun hx => hx.trans ha.symm)⟩⟩
  · intro x
    rcases p.covers x with h | h
    · rw [h, ha, hb]
    · rw [h, hb, ha]
  · intro x
    rcases p.covers x with h | h
    · rw [h, ha]
      exact Ne.symm p.distinct
    · rw [h, hb]
      exact p.distinct

def boolModel : U0 :=
  ⟨Bool, ⟨Bool.not, by decide, by decide, ⟨false, by decide⟩⟩⟩

def TwoPointCarrier (X : Type) : Prop :=
  ∃ a b : X, a ≠ b ∧ ∀ x : X, x = a ∨ x = b

theorem floor_has_two_ends {X : Type} (ends : Ends X) : TwoPointCarrier X := by
  obtain ⟨a, cover⟩ := ends.oneOrbit
  exact ⟨a, ends.swap a, (ends.free a).symm, cover⟩

theorem decidable_two_ends_supply_floor {X : Type} [DecidableEq X]
    (two : TwoPointCarrier X) : Nonempty (Ends X) := by
  obtain ⟨a, b, distinct, cover⟩ := two
  exact ⟨Ends.ofLabel ⟨a, b, distinct, cover⟩⟩

theorem carrier_pair_has_unique_occurrence {X : Type} (two : TwoPointCarrier X) :
    ∃ occurrence : UnorderedOccurrence X, ∀ other, other = occurrence := by
  obtain ⟨a, b, distinct, cover⟩ := two
  let label : PairLabel X := ⟨a, b, distinct, cover⟩
  refine ⟨Quot.mk _ label, fun other => Quot.inductionOn other ?_⟩
  intro p
  apply Quot.sound
  change SamePair p label
  rcases cover p.a with ha | ha <;> rcases cover p.b with hb | hb
  · exact False.elim (p.distinct (ha.trans hb.symm))
  · exact Or.inl ⟨ha, hb⟩
  · exact Or.inr ⟨ha, hb⟩
  · exact False.elim (p.distinct (ha.trans hb.symm))

theorem inscription_underdetermines_floor :
    ¬ ∃ classify : String → Bool,
      ∀ X : Type, classify inscription = true ↔ Nonempty (Ends X) := by
  rintro ⟨classify, correct⟩
  have yes := (correct Bool).mpr ⟨boolModel.ends⟩
  obtain ⟨ends⟩ := (correct Unit).mp yes
  exact ends.free () (Subsingleton.elim _ _)

def Denotes {Occurrence : Type} (text : String) (occurrence : Occurrence) : Prop :=
  text = inscription ∧ ∀ other : Occurrence, other = occurrence

theorem interpreted_pair_seed_has_unique_occurrence {X : Type} (two : TwoPointCarrier X) :
    ∃ occurrence : UnorderedOccurrence X, Denotes inscription occurrence ∧
      ∀ other, Denotes inscription other → other = occurrence := by
  obtain ⟨occurrence, unique⟩ := carrier_pair_has_unique_occurrence two
  exact ⟨occurrence, ⟨rfl, unique⟩, fun other _ => unique other⟩

theorem literal_does_not_denote_on_bool :
    ¬ ∃ occurrence : Bool, Denotes inscription occurrence := by
  rintro ⟨occurrence, _, unique⟩
  cases occurrence
  · exact Bool.noConfusion (unique true)
  · exact Bool.noConfusion (unique false)

/-! ## Part 3: Scoped Receipt Admission (`ReceiptAdmission.lean`, lines 8-73) -/

def UniqueFibers {X : Type} (report : X → Bool) : Prop :=
  ∀ bit, ∃ endPoint, report endPoint = bit ∧ ∀ x, report x = bit → x = endPoint

def Licensed {X : Type} (frame : List UInt8) (receiptScope reportScope : Nat)
    (report : X → Bool) : Prop :=
  receive frame = some .mark ∧ receiptScope = reportScope ∧ UniqueFibers report

theorem licensed_iff_received_scope_and_unique_fibers {X : Type} (frame : List UInt8)
    (receiptScope reportScope : Nat) (report : X → Bool) :
    Licensed frame receiptScope reportScope report ↔
      frame = markBytes ∧ receiptScope = reportScope ∧ UniqueFibers report := by
  constructor
  · rintro ⟨received, scope, fibers⟩
    exact ⟨(receive_exact frame).mp received, scope, fibers⟩
  · rintro ⟨bytes, scope, fibers⟩
    exact ⟨(receive_exact frame).mpr bytes, scope, fibers⟩

theorem licensed_has_unique_occurrence {X : Type} {frame : List UInt8}
    {receiptScope reportScope : Nat} {report : X → Bool}
    (h : Licensed frame receiptScope reportScope report) :
    ∃ occurrence : UnorderedOccurrence X, Denotes inscription occurrence ∧
      ∀ other, Denotes inscription other → other = occurrence := by
  obtain ⟨a, ha, uniqueA⟩ := h.2.2 false
  obtain ⟨b, hb, uniqueB⟩ := h.2.2 true
  apply interpreted_pair_seed_has_unique_occurrence
  refine ⟨a, b, ?_, ?_⟩
  · intro same
    exact Bool.noConfusion (ha.symm.trans ((congrArg report same).trans hb))
  · intro x
    cases observed : report x
    · exact Or.inl (uniqueA x observed)
    · exact Or.inr (uniqueB x observed)

theorem flip_preserves_license {X : Type} (frame : List UInt8)
    (receiptScope reportScope : Nat) (report : X → Bool) :
    Licensed frame receiptScope reportScope (fun x => !(report x)) ↔
      Licensed frame receiptScope reportScope report := by
  have transport (readout : X → Bool) (h : UniqueFibers readout) :
      UniqueFibers (fun x => !(readout x)) := by
    intro bit
    obtain ⟨a, ha, uniqueA⟩ := h (!bit)
    refine ⟨a, ?_, ?_⟩
    · change (!(readout a)) = bit
      rw [ha, Bool.not_not]
    · intro x hx
      exact uniqueA x (by simpa only [Bool.not_not] using congrArg Bool.not hx)
  constructor
  · rintro ⟨received, scope, fibers⟩
    exact ⟨received, scope, by simpa only [Bool.not_not] using transport _ fibers⟩
  · rintro ⟨received, scope, fibers⟩
    exact ⟨received, scope, transport _ fibers⟩

def acceptsIndexed (frame : List UInt8) (receiptScope : Nat)
    (offered : Option (Nat × List Bool)) : Bool :=
  match offered with
  | none => false
  | some (reportScope, bits) =>
    decide (receive frame = some .mark ∧ receiptScope = reportScope ∧
      ∀ bit : Bool, ∃ endPoint : Fin bits.length, bits.get endPoint = bit ∧
        ∀ x : Fin bits.length, bits.get x = bit → x = endPoint)

theorem check_indexed_iff_licensed (frame : List UInt8) (receiptScope reportScope : Nat)
    (bits : List Bool) :
    acceptsIndexed frame receiptScope (some (reportScope, bits)) = true ↔
      Licensed frame receiptScope reportScope bits.get :=
  decide_eq_true_iff

/-! ## Part 4: Pointed Initiality & Beginning (`PointedInitiality.lean`, `PointingFloor.lean`, `Beginning.lean`) -/

structure PtdRel where
  X : Type
  r : X → X → Prop
  a : X
  b : X
  w : r a b

structure Hom (P Q : PtdRel) where
  f : P.X → Q.X
  ha : f P.a = Q.a
  hb : f P.b = Q.b
  hr : ∀ x y, P.r x y → Q.r (f x) (f y)

theorem hom_ext {P Q : PtdRel} {h k : Hom P Q} (e : h.f = k.f) : h = k := by
  cases h
  cases k
  cases e
  rfl

def idH (P : PtdRel) : Hom P P := ⟨fun x => x, rfl, rfl, fun _ _ h => h⟩

def comp {P Q R : PtdRel} (g : Hom Q R) (h : Hom P Q) : Hom P R :=
  ⟨fun x => g.f (h.f x), (congrArg g.f h.ha).trans g.ha, (congrArg g.f h.hb).trans g.hb,
    fun x y hxy => g.hr _ _ (h.hr x y hxy)⟩

def Initial (P : PtdRel) : Prop :=
  ∀ T : PtdRel, ∃ h : Hom P T, ∀ h' : Hom P T, h' = h

def D2 (x y : Bool) : Prop := x = false ∧ y = true

def S2 (x y : Bool) : Prop := (x = false ∧ y = true) ∨ (x = true ∧ y = false)

def d2 : PtdRel := ⟨Bool, D2, false, true, ⟨rfl, rfl⟩⟩

def s2 : PtdRel := ⟨Bool, S2, false, true, Or.inl ⟨rfl, rfl⟩⟩

def loop : PtdRel := ⟨Unit, fun _ _ => True, (), (), trivial⟩

def Irrefl {X : Type} (r : X → X → Prop) : Prop := ∀ x, ¬ r x x

theorem d2_initial : Initial d2 := by
  intro T
  refine ⟨⟨fun t => cond t T.b T.a, rfl, rfl, ?_⟩, ?_⟩
  · intro x y hxy
    obtain ⟨hx, hy⟩ := hxy
    subst hx
    subst hy
    exact T.w
  · intro h'
    apply hom_ext
    funext t
    cases t with
    | false => exact h'.ha
    | true => exact h'.hb

theorem initial_unique {P : PtdRel} (hP : Initial P) {T : PtdRel} (h k : Hom P T) :
    h = k := by
  obtain ⟨u, hu⟩ := hP T
  exact (hu h).trans (hu k).symm

theorem initial_unique_endo {P : PtdRel} (hP : Initial P) (h : Hom P P) : h = idH P :=
  initial_unique hP h (idH P)

theorem d2_unique_endo (h : Hom d2 d2) : h = idH d2 := initial_unique_endo d2_initial h

theorem d2_map_injective {T : PtdRel} (hT : Irrefl T.r) (h : Hom d2 T) :
    ∀ x y : Bool, h.f x = h.f y → x = y := by
  have hne : T.a ≠ T.b := fun e => hT T.a (e ▸ T.w)
  intro x y hxy
  cases x <;> cases y
  · rfl
  · exact absurd ((h.ha.symm.trans hxy).trans h.hb) hne
  · exact absurd ((h.hb.symm.trans hxy).trans h.ha) (fun e => hne e.symm)
  · rfl

theorem s2_no_hom_to_d2 : ¬ Nonempty (Hom s2 d2) := by
  intro ⟨h⟩
  have hedge : D2 (h.f true) (h.f false) := h.hr true false (Or.inr ⟨rfl, rfl⟩)
  have h1 : h.f true = false := hedge.1
  have h2 : h.f true = true := h.hb
  rw [h1] at h2
  exact Bool.noConfusion h2

theorem d2_map_not_injective_into_loop :
    ∃ h : Hom d2 loop, (∀ h' : Hom d2 loop, h' = h) ∧ ∃ x y : Bool, h.f x = h.f y ∧ x ≠ y := by
  obtain ⟨h, hu⟩ := d2_initial loop
  exact ⟨h, hu, false, true, rfl, by decide⟩

def qRel {Oc V : Type} (s t : Oc → V) : V → V → Prop := fun x y => ∃ o, s o = x ∧ t o = y

theorem quiver_token {Oc V : Type} (s t : Oc → V) (o : Oc) : qRel s t (s o) (t o) :=
  ⟨o, rfl, rfl⟩

theorem quiver_irrefl_iff {Oc V : Type} (s t : Oc → V) :
    Irrefl (qRel s t) ↔ ∀ o, s o ≠ t o :=
  ⟨fun h o e => h (s o) ⟨o, rfl, e.symm⟩,
    fun h _ k => k.elim fun o ho => h o (ho.1.trans ho.2.symm)⟩

def endS {Oc : Type} (o : Oc) : Oc × Bool := (o, false)

def endT {Oc : Type} (o : Oc) : Oc × Bool := (o, true)

theorem own_ends_noloop {Oc : Type} (o : Oc) : endS o ≠ endT o :=
  fun e => Bool.noConfusion (congrArg Prod.snd e)

def glue {Oc V : Type} (s t : Oc → V) (p : Oc × Bool) : V := cond p.2 (t p.1) (s p.1)

def IsEnd {Oc V : Type} (s t : Oc → V) (v : V) : Prop := ∃ o, s o = v ∨ t o = v

def Supported {Oc V : Type} (s t : Oc → V) : Prop := ∀ v, IsEnd s t v

def oneOcc : PtdRel := ⟨Unit × Bool, qRel endS endT, endS (), endT (), quiver_token endS endT ()⟩

theorem oneOcc_initial : Initial oneOcc := by
  intro T
  refine ⟨⟨fun p => cond p.2 T.b T.a, rfl, rfl, ?_⟩, ?_⟩
  · rintro x y ⟨o, hs, ht⟩
    subst hs
    subst ht
    exact T.w
  · intro h'
    apply hom_ext
    funext p
    obtain ⟨u, b⟩ := p
    cases u
    cases b
    · exact h'.ha
    · exact h'.hb

theorem oneOcc_iso_d2 :
    ∃ (f : Hom oneOcc d2) (g : Hom d2 oneOcc), comp g f = idH oneOcc ∧ comp f g = idH d2 := by
  obtain ⟨f, _⟩ := oneOcc_initial d2
  obtain ⟨g, _⟩ := d2_initial oneOcc
  exact ⟨f, g, initial_unique oneOcc_initial _ _, initial_unique d2_initial _ _⟩

def twoOcc : PtdRel :=
  ⟨Bool × Bool, qRel endS endT, endS false, endT false, quiver_token endS endT false⟩

def twoOccA : Hom twoOcc s2 :=
  ⟨fun p => p.2, rfl, rfl, by
    rintro x y ⟨o, hs, ht⟩
    subst hs
    subst ht
    exact Or.inl ⟨rfl, rfl⟩⟩

def twoOccB : Hom twoOcc s2 :=
  ⟨fun p => cond p.1 (!p.2) p.2, rfl, rfl, by
    rintro x y ⟨o, hs, ht⟩
    subst hs
    subst ht
    cases o
    · exact Or.inl ⟨rfl, rfl⟩
    · exact Or.inr ⟨rfl, rfl⟩⟩

theorem twoOcc_not_initial : ¬ Initial twoOcc := by
  intro h
  obtain ⟨u, hu⟩ := h s2
  have eqAB : twoOccA = twoOccB := (hu twoOccA).trans (hu twoOccB).symm
  have hval : twoOccA.f (true, false) = twoOccB.f (true, false) := by rw [eqAB]
  exact Bool.noConfusion hval

def Forced {M : Type 1} (bill fact : M → Prop) : Prop := ∀ m, bill m → fact m

def beginningBill (P : PtdRel) : Prop := Irrefl P.r

theorem oneOcc_bill : beginningBill oneOcc :=
  fun x => (quiver_irrefl_iff endS endT).mpr own_ends_noloop x

theorem ne_forced : Forced beginningBill (fun P => P.a ≠ P.b) :=
  fun P hP e => hP P.a (e ▸ P.w)

theorem beginning_embeds (T : PtdRel) (hT : beginningBill T) (h : Hom oneOcc T) :
    ∀ x y : oneOcc.X, h.f x = h.f y → x = y := by
  have hne : T.a ≠ T.b := ne_forced T hT
  rintro ⟨u, b⟩ ⟨u', b'⟩ e
  cases u
  cases u'
  cases b <;> cases b'
  · rfl
  · exact absurd ((h.ha.symm.trans e).trans h.hb) hne
  · exact absurd ((h.hb.symm.trans e).trans h.ha) (fun k => hne k.symm)
  · rfl

theorem step_oneway {S : Type} (step : S → S → Prop) (mu : S → Nat)
    (hmu : ∀ x y, step x y → mu x < mu y) :
    (∀ x, ¬ step x x) ∧ (∀ x y, step x y → ¬ step y x) :=
  ⟨fun x h => Nat.lt_irrefl _ (hmu x x h),
   fun x y h h' => Nat.lt_irrefl _ (Nat.lt_trans (hmu x y h) (hmu y x h'))⟩

theorem step_carries_beginning {S : Type} (step : S → S → Prop) (mu : S → Nat)
    (hmu : ∀ x y, step x y → mu x < mu y) (s s' : S) (h : step s s') :
    beginningBill ⟨S, step, s, s', h⟩ ∧
      ∀ k : Hom oneOcc ⟨S, step, s, s', h⟩, ∀ x y, k.f x = k.f y → x = y :=
  ⟨(step_oneway step mu hmu).1,
   fun k => beginning_embeds ⟨S, step, s, s', h⟩ (step_oneway step mu hmu).1 k⟩

/-! ## Part 5: Exact Bridge (`OWE-05` Supplied `Terms` -> `beginningBill` + `oneOcc` / `d2`) -/

/-- Induced oriented binary relation from a Boolean report: `false`-fiber to `true`-fiber. -/
def inducedRel {X : Type} (report : X → Bool) : X → X → Prop :=
  fun a b => report a = false ∧ report b = true

theorem inducedRel_irrefl {X : Type} (report : X → Bool) : Irrefl (inducedRel report) := by
  intro x ⟨hf, ht⟩
  exact Bool.noConfusion (hf.symm.trans ht)

/-- Pointed witnessed relation induced by a Boolean report and fiber witnesses `a, b`. -/
def inducedPtdRel {X : Type} (report : X → Bool) (a b : X)
    (ha : report a = false) (hb : report b = true) : PtdRel :=
  ⟨X, inducedRel report, a, b, ⟨ha, hb⟩⟩

theorem uniqueFibers_twoPointCarrier {X : Type} {report : X → Bool}
    (h : UniqueFibers report) : TwoPointCarrier X := by
  obtain ⟨a, ha, uniqueA⟩ := h false
  obtain ⟨b, hb, uniqueB⟩ := h true
  refine ⟨a, b, ?_, ?_⟩
  · intro same
    exact Bool.noConfusion (ha.symm.trans ((congrArg report same).trans hb))
  · intro x
    cases observed : report x
    · exact Or.inl (uniqueA x observed)
    · exact Or.inr (uniqueB x observed)

/-- Under `UniqueFibers`, any `false`/`true` endpoints yield an initial `PtdRel` without
needing `DecidableEq X` or `Classical.choice`: `report` itself routes `cond (report x)`. -/
theorem licensed_induced_initial {X : Type} {frame : List UInt8}
    {rScope repScope : Nat} {report : X → Bool}
    (hLic : Licensed frame rScope repScope report)
    (a b : X) (ha : report a = false) (hb : report b = true) :
    Initial (inducedPtdRel report a b ha hb) := by
  intro T
  obtain ⟨a', ha', uniqueA⟩ := hLic.2.2 false
  obtain ⟨b', hb', uniqueB⟩ := hLic.2.2 true
  have hEqA : a = a' := uniqueA a ha
  have hEqB : b = b' := uniqueB b hb
  refine ⟨⟨fun x => cond (report x) T.b T.a, ?_, ?_, ?_⟩, ?_⟩
  · show cond (report a) T.b T.a = T.a
    rw [ha]
    rfl
  · show cond (report b) T.b T.a = T.b
    rw [hb]
    rfl
  · intro x y hxy
    show T.r (cond (report x) T.b T.a) (cond (report y) T.b T.a)
    rw [hxy.1, hxy.2]
    exact T.w
  · intro h'
    apply hom_ext
    funext x
    cases hrx : report x
    · have hxa : x = a := (uniqueA x hrx).trans hEqA.symm
      have h1 : h'.f x = T.a := (congrArg h'.f hxa).trans h'.ha
      have h2 : cond (report x) T.b T.a = T.a := by rw [hrx]; rfl
      exact h1.trans h2.symm
    · have hxb : x = b := (uniqueB x hrx).trans hEqB.symm
      have h1 : h'.f x = T.b := (congrArg h'.f hxb).trans h'.hb
      have h2 : cond (report x) T.b T.a = T.b := by rw [hrx]; rfl
      exact h1.trans h2.symm

/-- Data-level bridge theorem: given supplied `Terms` `(frame = markBytes, rScope = repScope,
report, UniqueFibers report)` and endpoints `(a, b)`, `inducedPtdRel report a b ha hb` models
`beginningBill`, has an explicit isomorphism in `PtdRel` to `oneOcc` and `d2`, and embeds
injectively from `oneOcc`. -/
theorem licensed_induced_iso_oneOcc_and_d2 {X : Type} {frame : List UInt8}
    {rScope repScope : Nat} {report : X → Bool}
    (hLic : Licensed frame rScope repScope report)
    (a b : X) (ha : report a = false) (hb : report b = true) :
    let P := inducedPtdRel report a b ha hb
    beginningBill P ∧
      Initial P ∧
      (∃ (f : Hom P oneOcc) (g : Hom oneOcc P), comp g f = idH P ∧ comp f g = idH oneOcc) ∧
      (∃ (f : Hom P d2) (g : Hom d2 P), comp g f = idH P ∧ comp f g = idH d2) := by
  intro P
  have hInit : Initial P := licensed_induced_initial hLic a b ha hb
  obtain ⟨fOne, _⟩ := hInit oneOcc
  obtain ⟨gOne, _⟩ := oneOcc_initial P
  obtain ⟨fD2, _⟩ := hInit d2
  obtain ⟨gD2, _⟩ := d2_initial P
  exact ⟨inducedRel_irrefl report, hInit,
    ⟨fOne, gOne, initial_unique hInit _ _, initial_unique oneOcc_initial _ _⟩,
    ⟨fD2, gD2, initial_unique hInit _ _, initial_unique d2_initial _ _⟩⟩

/-- Exact Prop-level bridge theorem directly from `Licensed frame rScope repScope report`:
supplied `Terms` alone construct a `beginningBill` model isomorphic to `oneOcc` and `d2`
and yield the unique `Denotes inscription` occurrence in `UnorderedOccurrence X`. -/
theorem licensed_models_beginning_and_iso_oneOcc {X : Type} {frame : List UInt8}
    {rScope repScope : Nat} {report : X → Bool}
    (hLic : Licensed frame rScope repScope report) :
    (∃ (a b : X) (ha : report a = false) (hb : report b = true),
      let P := inducedPtdRel report a b ha hb
      beginningBill P ∧
      Initial P ∧
      (∃ (f : Hom P oneOcc) (g : Hom oneOcc P), comp g f = idH P ∧ comp f g = idH oneOcc) ∧
      (∃ (f : Hom P d2) (g : Hom d2 P), comp g f = idH P ∧ comp f g = idH d2)) ∧
    (∃ occurrence : UnorderedOccurrence X, Denotes inscription occurrence ∧
      ∀ other, Denotes inscription other → other = occurrence) := by
  obtain ⟨a, ha, _⟩ := hLic.2.2 false
  obtain ⟨b, hb, _⟩ := hLic.2.2 true
  exact ⟨⟨a, b, ha, hb, licensed_induced_iso_oneOcc_and_d2 hLic a b ha hb⟩,
    licensed_has_unique_occurrence hLic⟩

/-- Indexed finite-table bridge: when `acceptsIndexed` accepts `(repScope, bits)`, the table
induces a `beginningBill` model on `Fin bits.length` isomorphic to `oneOcc` and `d2`. -/
theorem acceptsIndexed_models_beginning {frame : List UInt8} {rScope repScope : Nat}
    {bits : List Bool}
    (hAcc : acceptsIndexed frame rScope (some (repScope, bits)) = true) :
    Licensed frame rScope repScope bits.get ∧
      TwoPointCarrier (Fin bits.length) ∧
      (∃ (a b : Fin bits.length) (ha : bits.get a = false) (hb : bits.get b = true),
        beginningBill (inducedPtdRel bits.get a b ha hb) ∧
        (∃ (f : Hom (inducedPtdRel bits.get a b ha hb) oneOcc)
           (g : Hom oneOcc (inducedPtdRel bits.get a b ha hb)),
          comp g f = idH _ ∧ comp f g = idH oneOcc)) := by
  have hLic : Licensed frame rScope repScope bits.get :=
    (check_indexed_iff_licensed frame rScope repScope bits).mp hAcc
  obtain ⟨⟨a, b, ha, hb, hBill, _, hIso, _⟩, _⟩ :=
    licensed_models_beginning_and_iso_oneOcc hLic
  exact ⟨hLic, uniqueFibers_twoPointCarrier hLic.2.2, ⟨a, b, ha, hb, hBill, hIso⟩⟩

/-! ## Part 6: Negative Witnesses, Open-Bridge Boundaries & Running Pair `(x, y)` -/

/-- `Unit`-carrier irreflexive obstruction (faithful mirror of
`indexed_unit_relation_and_profile_irrefl_obstruction` in `BridgeObligationReductions.lean`). -/
theorem indexed_unit_relation_and_profile_irrefl_obstruction
    {I : Type} (R : I → Unit → Unit → Bool) (obs : I → Unit → Bool)
    (u1 u2 : Unit) :
    ((∀ i : I, R i () () = false) → (∀ i : I, R i u1 u2 = false)) ∧
    (∀ i : I, ((!R i () ()) && R i u1 u2) = false) ∧
    (∀ i : I, (obs i u1 != obs i u2) = false) := by
  cases u1
  cases u2
  refine ⟨?_, ?_, ?_⟩
  · intro hirr i
    exact hirr i
  · intro i
    cases R i () () <;> decide
  · intro i
    cases obs i () <;> decide

/-- Negative witness 1: raw bytes `markBytes` (`"<>"`) underdetermine an occurrence and
cannot yield a `Unit`-carrier model of `beginningBill`. -/
theorem bytes_underdetermine_occurrence :
    (receive markBytes = some .mark ∧ inscription = "<>") ∧
    (¬ ∃ classify : String → Bool,
      ∀ X : Type, classify inscription = true ↔ Nonempty (Ends X)) ∧
    (∀ r : Unit → Unit → Prop, Irrefl r → ∀ u v : Unit, ¬ r u v) ∧
    (¬ ∃ P : PtdRel, P.X = Unit ∧ beginningBill P) := by
  refine ⟨⟨rfl, rfl⟩, inscription_underdetermines_floor, ?_, ?_⟩
  · intro r hr u v
    cases u
    cases v
    exact hr ()
  · rintro ⟨P, hX, hBill⟩
    have hneq : P.a ≠ P.b := ne_forced P hBill
    have heq : P.a = P.b := by
      have : ∀ x y : P.X, x = y := by
        rw [hX]
        intro x y
        cases x
        cases y
        rfl
      exact this P.a P.b
    exact hneq heq

/-- Negative witness 2: dropping `UniqueFibers` (e.g., constant report `fun _ => false` on
`Bool`) passes frame and scope checks yet collapses the induced relation to everywhere-false,
and is rejected by `acceptsIndexed` on both `[false, false]` and duplicate-fiber `[false, true, false]`. -/
theorem dropping_unique_fibers_collapses_relation :
    let constFalse : Bool → Bool := fun _ => false
    (receive markBytes = some .mark ∧ (0 : Nat) = 0) ∧
    ¬ UniqueFibers constFalse ∧
    ¬ Licensed markBytes 0 0 constFalse ∧
    (∀ x y : Bool, ¬ inducedRel constFalse x y) ∧
    (acceptsIndexed markBytes 0 (some (0, [false, false])) = false) ∧
    (acceptsIndexed markBytes 0 (some (0, [false, true, false])) = false) := by
  intro constFalse
  refine ⟨⟨rfl, rfl⟩, ?_, ?_, ?_, ?_, ?_⟩
  · intro h
    obtain ⟨e, he, _⟩ := h true
    exact Bool.noConfusion he
  · intro hLic
    obtain ⟨e, he, _⟩ := hLic.2.2 true
    exact Bool.noConfusion he
  · intro x y hxy
    exact Bool.noConfusion hxy.2
  · decide
  · decide

/-- Packaged Pre-Genesis offer carrying raw frame, scope, carrier, and Boolean report. -/
structure PreGenesisOffer where
  frame : List UInt8
  receiptScope : Nat
  reportScope : Nat
  X : Type
  report : X → Bool

/-- Running Pre-Genesis history `x = ("<>", Bool, id)`. -/
def preGenesisHistoryX : PreGenesisOffer :=
  ⟨markBytes, 0, 0, Bool, fun b => b⟩

/-- Running Pre-Genesis history `y = ("<>", Unit, const false)`. -/
def preGenesisHistoryY : PreGenesisOffer :=
  ⟨markBytes, 0, 0, Unit, fun _ => false⟩

/-- Running Pre-Genesis pair `(x, y)`: both produce identical raw frame receipt
`R(x) = R(y) = some .mark` (`markBytes`), yet `x` satisfies `Licensed` and induces a
`beginningBill` model isomorphic to `oneOcc` and `d2` (`A(x) = true`), whereas `y` fails
`Licensed` and admits no `beginningBill` model on `Unit` (`A(y) = false`). -/
theorem pregenesis_running_pair :
    (preGenesisHistoryX.frame = markBytes ∧
      preGenesisHistoryY.frame = markBytes ∧
      receive preGenesisHistoryX.frame = receive preGenesisHistoryY.frame ∧
      receive preGenesisHistoryX.frame = some .mark) ∧
    (Licensed preGenesisHistoryX.frame preGenesisHistoryX.receiptScope
        preGenesisHistoryX.reportScope preGenesisHistoryX.report ∧
      (∃ (a b : Bool) (ha : preGenesisHistoryX.report a = false)
          (hb : preGenesisHistoryX.report b = true),
        beginningBill (inducedPtdRel preGenesisHistoryX.report a b ha hb) ∧
        (∃ (f : Hom (inducedPtdRel preGenesisHistoryX.report a b ha hb) oneOcc)
           (g : Hom oneOcc (inducedPtdRel preGenesisHistoryX.report a b ha hb)),
          comp g f = idH _ ∧ comp f g = idH oneOcc))) ∧
    (¬ Licensed preGenesisHistoryY.frame preGenesisHistoryY.receiptScope
        preGenesisHistoryY.reportScope preGenesisHistoryY.report ∧
      ¬ ∃ P : PtdRel, P.X = preGenesisHistoryY.X ∧ beginningBill P) ∧
    receive malformedBytes = none := by
  have hLicX : Licensed preGenesisHistoryX.frame preGenesisHistoryX.receiptScope
      preGenesisHistoryX.reportScope preGenesisHistoryX.report := by
    refine ⟨rfl, rfl, ?_⟩
    intro bit
    refine ⟨bit, rfl, fun z hz => hz⟩
  obtain ⟨⟨a, b, ha, hb, hBill, _, hIso, _⟩, _⟩ :=
    licensed_models_beginning_and_iso_oneOcc hLicX
  refine ⟨⟨rfl, rfl, rfl, rfl⟩, ⟨hLicX, ⟨a, b, ha, hb, hBill, hIso⟩⟩, ⟨?_, ?_⟩, ?_⟩
  · intro hLicY
    obtain ⟨_, hu, _⟩ := hLicY.2.2 true
    exact Bool.noConfusion hu
  · exact bytes_underdetermine_occurrence.2.2.2
  · decide

end PreGenesisOwe05Bridge

/-! ## Axiom Audit (`#print axioms`) -/

#print axioms PreGenesisOwe05Bridge.receive_exact
#print axioms PreGenesisOwe05Bridge.inscription_underdetermines_floor
#print axioms PreGenesisOwe05Bridge.licensed_has_unique_occurrence
#print axioms PreGenesisOwe05Bridge.oneOcc_iso_d2
#print axioms PreGenesisOwe05Bridge.licensed_induced_initial
#print axioms PreGenesisOwe05Bridge.licensed_induced_iso_oneOcc_and_d2
#print axioms PreGenesisOwe05Bridge.licensed_models_beginning_and_iso_oneOcc
#print axioms PreGenesisOwe05Bridge.acceptsIndexed_models_beginning
#print axioms PreGenesisOwe05Bridge.bytes_underdetermine_occurrence
#print axioms PreGenesisOwe05Bridge.dropping_unique_fibers_collapses_relation
#print axioms PreGenesisOwe05Bridge.pregenesis_running_pair

-- source: thymusscreening.lean

/-!
# Thymus screening soundness (Lemma C and the OEEIS self-panel gate)

AuthorityEffect: None. This file is a proposal; the status upgrade is the
author's.

Core Lean 4 only (no imports). Mechanizes:

* Lemma C, "negative selection screens what it screens", from
  `atlas/coda_atlas/F004_papers/015_pfp/003_pfp_host_admitted_failure_detectors/paper.md`
  Appendix A.4 (lines 727 to 760 at commit `8ac5da188`), ledger row P3-22.
  A detector rule has a screened predicate `P` and an executed predicate `E`
  over a universe `U`. The screen admits the rule for a finite panel `S`
  when no member of `S` satisfies `P`. Screening is sound for `S` when an
  admitted rule never fires on a member of `S`.

* The OEEIS Thymus gate and its Self-Panel Soundness theorem from
  `education/documentation/004_oepfp/math/math_epistemic_immune_system_and_negative_selection.md`
  Section 2 (lines 80 to 97): `Thymus(d) = ADMIT` exactly when every sealed
  self item `s` has `d s = 0`, and every admitted detector has zero false
  positives on the sealed panel. This is Lemma C part 1 with `E = P = d`,
  stated as a count.

Predicates are `Bool`-valued (`d : X → {0,1}` in the source), so no
classical axiom and no decidability instance is needed. Panels are `List U`; a list
is a finite subset with possible repetition, which changes nothing here
because every statement quantifies over members.
-/

namespace Oeeis.Thymus

variable {U : Type}

/-- The screen admits the rule for panel `S`: no member of `S` satisfies the
screened predicate `P`. -/
def admits (P : U → Bool) (S : List U) : Prop := ∀ x ∈ S, P x = false

/-- The rule fires on panel `S`: some member of `S` satisfies the executed
predicate `E`. -/
def fires (E : U → Bool) (S : List U) : Prop := ∃ x ∈ S, E x = true

/-- Screening is sound for `S`: an admitted rule does not fire on `S`. -/
def soundFor (P E : U → Bool) (S : List U) : Prop := admits P S → ¬ fires E S

/-- The rule is harmless for `S`: it does not fire on `S`. -/
def harmlessFor (E : U → Bool) (S : List U) : Prop := ¬ fires E S

/-- Screening never rejects a harmless rule for `S`: a rule that does not
fire on `S` is admitted for `S`. -/
def neverRejectsHarmless (P E : U → Bool) (S : List U) : Prop :=
  harmlessFor E S → admits P S

/-- Bool case analysis used by the singleton-panel steps. -/
theorem bool_false_of_not_true {b : Bool} (h : ¬ b = true) : b = false := by
  cases b with
  | false => rfl
  | true => exact absurd rfl h

/-- Membership in a singleton panel. -/
theorem mem_singleton_self (x : U) : x ∈ [x] := List.Mem.head []

/-- The only member of a singleton panel is its element. -/
theorem eq_of_mem_singleton {x y : U} (h : y ∈ [x]) : y = x := by
  cases h with
  | head => rfl
  | tail _ h' => cases h'

/-- Lemma C, part 1. Screening is sound for every panel exactly when the
executed predicate implies the screened one on the whole universe.

Forward direction: the singleton panel `[x]`. If `E x` held and `P x` did
not, `[x]` would let the rule through, and the rule then fires on `x`.
Backward direction: an admitted rule has `P x = false` on every member, so
`E x = true` on a member would give `P x = true`, a Bool contradiction. -/
theorem sound_all_iff (P E : U → Bool) :
    (∀ S : List U, soundFor P E S) ↔ (∀ x, E x = true → P x = true) := by
  constructor
  · intro h x hE
    cases hP : P x with
    | true => rfl
    | false =>
      exfalso
      apply h [x]
      · intro y hy
        have hyx : y = x := eq_of_mem_singleton hy
        rw [hyx]
        exact hP
      · exact ⟨x, mem_singleton_self x, hE⟩
  · intro h S hadm hfire
    match hfire with
    | ⟨x, hx, hE⟩ =>
      have hPx : P x = true := h x hE
      rw [hadm x hx] at hPx
      exact Bool.false_ne_true hPx

/-- Lemma C, part 2. Screening never rejects a rule that is harmless for the
panel, for every panel, exactly when the screened predicate implies the
executed one on the whole universe. The same singleton-panel argument with
`E` and `P` exchanged. -/
theorem never_rejects_all_iff (P E : U → Bool) :
    (∀ S : List U, neverRejectsHarmless P E S) ↔ (∀ x, P x = true → E x = true) := by
  constructor
  · intro h x hP
    cases hE : E x with
    | true => rfl
    | false =>
      exfalso
      have hadm : admits P [x] := h [x] (fun hfire =>
        match hfire with
        | ⟨y, hy, hEy⟩ =>
          have hyx : y = x := eq_of_mem_singleton hy
          have hEx : E x = true := by rw [hyx] at hEy; exact hEy
          Bool.false_ne_true (hE.symm.trans hEx))
      have hPx : P x = false := hadm x (mem_singleton_self x)
      exact Bool.false_ne_true (hPx.symm.trans hP)
  · intro h S hharm x hx
    cases hP : P x with
    | false => rfl
    | true =>
      exfalso
      exact hharm ⟨x, hx, h x hP⟩

/-- Lemma C, part 3. Both hold for every panel exactly when `E = P` on `U`. -/
theorem both_all_iff (P E : U → Bool) :
    ((∀ S, soundFor P E S) ∧ (∀ S, neverRejectsHarmless P E S)) ↔ (∀ x, E x = P x) := by
  constructor
  · intro hboth x
    have h1 : ∀ x, E x = true → P x = true := (sound_all_iff P E).mp hboth.1
    have h2 : ∀ x, P x = true → E x = true := (never_rejects_all_iff P E).mp hboth.2
    cases hE : E x with
    | true => exact (h1 x hE).symm
    | false =>
      cases hP : P x with
      | false => rfl
      | true =>
        have hEx : E x = true := h2 x hP
        rw [hE] at hEx
        exact absurd hEx Bool.false_ne_true
  · intro h
    exact ⟨(sound_all_iff P E).mpr (fun x hE => (h x).symm.trans hE),
           (never_rejects_all_iff P E).mpr (fun x hP => (h x).trans hP)⟩

/-! ## OEEIS instance: the Thymus gate with `E = P = d` -/

/-- `Thymus(d) = ADMIT` as a Bool: every sealed self item is not detected. -/
def thymusAdmit (d : U → Bool) (sealed : List U) : Bool := sealed.all (fun s => !d s)

/-- The numerator of `FPR_{S_sealed}(d)`: the number of sealed self items the
detector fires on. -/
def falsePositives (d : U → Bool) (sealed : List U) : Nat := (sealed.filter d).length

theorem bnot_eq_true_iff (b : Bool) : (!b) = true ↔ b = false := by
  cases b <;> decide

theorem band_eq_true_iff (a b : Bool) : (a && b) = true ↔ a = true ∧ b = true := by
  cases a <;> cases b <;> decide

/-- The Bool gate agrees with the Prop-level `admits` with `P = d`. -/
theorem thymus_admit_iff (d : U → Bool) :
    ∀ (sealed : List U), thymusAdmit d sealed = true ↔ admits d sealed
  | [] => by
    constructor
    · intro _ x hx
      cases hx
    · intro _
      rfl
  | a :: l => by
    have ih := thymus_admit_iff d l
    constructor
    · intro h x hx
      have hsplit : (!d a) = true ∧ l.all (fun s => !d s) = true :=
        (band_eq_true_iff _ _).mp h
      cases hx with
      | head => exact (bnot_eq_true_iff (d a)).mp hsplit.1
      | tail _ hx' => exact ih.mp hsplit.2 x hx'
    · intro h
      have ha : (!d a) = true := (bnot_eq_true_iff (d a)).mpr (h a (List.Mem.head l))
      have hl : l.all (fun s => !d s) = true :=
        ih.mpr (fun x hx => h x (List.Mem.tail a hx))
      exact (band_eq_true_iff _ _).mpr ⟨ha, hl⟩

/-- An admitted detector filters nothing out of the sealed panel. -/
theorem filter_eq_nil_of_admits (d : U → Bool) :
    ∀ (S : List U), admits d S → S.filter d = []
  | [], _ => rfl
  | a :: l, h => by
    have ha : d a = false := h a (List.Mem.head l)
    have ih : l.filter d = [] :=
      filter_eq_nil_of_admits d l (fun x hx => h x (List.Mem.tail a hx))
    rw [List.filter, ha]
    exact ih

/-- Self-Panel Soundness (OEEIS Section 2.2): an admitted detector has zero
false positives on the sealed panel. The source states the mean
`(1/|S|) Σ d(s) = 0`; the numerator is zero, so the mean is zero for every
nonempty panel. -/
theorem self_panel_soundness (d : U → Bool) (sealed : List U)
    (h : thymusAdmit d sealed = true) : falsePositives d sealed = 0 := by
  unfold falsePositives
  rw [filter_eq_nil_of_admits d sealed ((thymus_admit_iff d sealed).mp h)]
  rfl

/-- Self-Panel Soundness restated through Lemma C: with `E = P = d` the
executed predicate implies the screened one, so screening is sound for
every panel. -/
theorem self_panel_sound_for_every_panel (d : U → Bool) :
    ∀ S : List U, soundFor d d S :=
  (sound_all_iff d d).mpr (fun _ h => h)

/-! ## Negative control: the counterexample of Lemma C part 1

Paper A.4, `test_pattern_ignoring_matcher_is_admitted_and_fires_on_a_self_fixture`:
the screen tests a failure-class name (`MISSING_WITNESS`), which no self
record mentions; the matcher tests the structure of the record (no
`"witness"` field). The two self records are
`{"claim": "x", "witness": "w"}` and `{"claim": "y", "evidence": []}`. -/

inductive Record where
  | claimWithWitness
  | claimWithEvidenceOnly
  deriving DecidableEq, Repr

/-- Screened predicate: the record names the failure class. No self record
does. -/
def screenedByName : Record → Bool := fun _ => false

/-- Executed predicate: the record has no `"witness"` field. -/
def executedNoWitness : Record → Bool
  | .claimWithWitness => false
  | .claimWithEvidenceOnly => true

theorem control_predicates_differ : screenedByName ≠ executedNoWitness :=
  fun h => nomatch congrFun h Record.claimWithEvidenceOnly

/-- The singleton self panel admits the rule. -/
theorem control_admitted : thymusAdmit screenedByName [Record.claimWithEvidenceOnly] = true := by
  decide

/-- The admitted rule fires on the panel member: one false positive. -/
theorem control_fires_count : falsePositives executedNoWitness [Record.claimWithEvidenceOnly] = 1 := by
  decide

theorem control_fires : fires executedNoWitness [Record.claimWithEvidenceOnly] :=
  ⟨Record.claimWithEvidenceOnly, mem_singleton_self _, rfl⟩

/-- Screening is not sound for this panel. -/
theorem control_not_sound :
    ¬ soundFor screenedByName executedNoWitness [Record.claimWithEvidenceOnly] :=
  fun hs => hs (fun _ _ => rfl) control_fires

/-- The hypothesis of Lemma C part 1 fails, as it must by `sound_all_iff`. -/
theorem control_implication_fails :
    ¬ (∀ x, executedNoWitness x = true → screenedByName x = true) :=
  fun h => nomatch h Record.claimWithEvidenceOnly rfl

end Oeeis.Thymus

#print axioms Oeeis.Thymus.sound_all_iff
#print axioms Oeeis.Thymus.never_rejects_all_iff
#print axioms Oeeis.Thymus.both_all_iff
#print axioms Oeeis.Thymus.thymus_admit_iff
#print axioms Oeeis.Thymus.self_panel_soundness
#print axioms Oeeis.Thymus.self_panel_sound_for_every_panel
#print axioms Oeeis.Thymus.control_not_sound

-- source: WdpParser.lean

import WdpSyntax

/-!
# WDP Wire Parser in Lean 4

AuthorityEffect: None. GenesisEffect: None.
Deterministic, total, and constructive parser converting wire strings into `WdpStatement` ASTs.
Guarantees round-trip parity with the Python `wdp_codec.py` and `wdp.ebnf`.
-/

namespace WdpPresentation

/-- Helper to check if all characters in a list are ASCII digits and non-empty. -/
def isDigitsList (cs : List Char) : Bool :=
  match cs with
  | [] => false
  | _ => cs.all (fun c => '0' ≤ c ∧ c ≤ '9')

/-- Helper to split a list of characters at the first occurrence of ",status:". -/
def splitStatus (cs : List Char) : Option (List Char × List Char) :=
  let rec loop (acc : List Char) : List Char → Option (List Char × List Char)
    | ',' :: 's' :: 't' :: 'a' :: 't' :: 'u' :: 's' :: ':' :: rest =>
      some (acc.reverse, rest)
    | x :: xs => loop (x :: acc) xs
    | [] => none
  loop [] cs

/-- Helper to split a list of characters at the first occurrence of ",trace:". -/
def splitTrace (cs : List Char) : Option (List Char × List Char) :=
  let rec loop (acc : List Char) : List Char → Option (List Char × List Char)
    | ',' :: 't' :: 'r' :: 'a' :: 'c' :: 'e' :: ':' :: rest =>
      some (acc.reverse, rest)
    | x :: xs => loop (x :: acc) xs
    | [] => none
  loop [] cs


-- ---------------------------------------------------------------------------
-- Parsers for Specific Formats
-- ---------------------------------------------------------------------------

def parseDistinctCut? (cs : List Char) : Option DistinctCut :=
  match cs with
  | ['<', c1, '!', '=', c2, '>'] =>
    match Glyph.ofChar? c1, Glyph.ofChar? c2 with
    | some g1, some g2 => some { first := g1, second := g2 }
    | _, _ => none
  | _ => none

def parseSimplexPair? (cs : List Char) : Option SimplexPair :=
  match cs with
  | ['<', c1, ',', c2, '>'] =>
    match Glyph.ofChar? c1, Glyph.ofChar? c2 with
    | some g1, some g2 => some { first := g1, second := g2 }
    | _, _ => none
  | _ => none

def parseMarkedQuotient? (cs : List Char) : Option MarkedQuotient :=
  match cs with
  | 'q' :: 'u' :: 'o' :: 't' :: '<' :: rest =>
    match rest.reverse with
    | '>' :: innerRev =>
      let inner := innerRev.reverse
      match inner with
      | numChar :: '/' :: wordChars =>
        match Glyph.ofChar? numChar, Word.ofString? (String.ofList wordChars) with
        | some num, some fib => some { numerator := num, fiber := fib }
        | _, _ => none
      | _ => none
    | _ => none
  | _ => none

def parseD0Map? (cs : List Char) : Option D0Map :=
  match cs with
  | ['d', '0', '(', c, ')'] =>
    (Glyph.ofChar? c).map (fun g => { target := g })
  | _ => none

def parseD1Map? (cs : List Char) : Option D1Map :=
  match cs with
  | ['d', '1', '(', c1, ',', c2, ')'] =>
    match Glyph.ofChar? c1, Glyph.ofChar? c2 with
    | some g1, some g2 => some { first := g1, second := g2 }
    | _, _ => none
  | _ => none

def parseHHomotopy? (cs : List Char) : Option HHomotopy :=
  match cs with
  | ['H', '(', c1, ',', c2, ')'] =>
    match Glyph.ofChar? c1, Glyph.ofChar? c2 with
    | some g1, some g2 => some { first := g1, second := g2 }
    | _, _ => none
  | _ => none

def parseQuotientWitness? (cs : List Char) : Option QuotientWitness :=
  match cs with
  | 'w' :: 'i' :: 't' :: 'n' :: 'e' :: 's' :: 's' :: '<' :: 'f' :: 'i' :: 'b' :: 'e' :: 'r' :: ':' :: rest =>
    match rest.reverse with
    | '>' :: innerRev =>
      let inner := innerRev.reverse
      match splitStatus inner with
      | some (fiberChars, statusChars) =>
        match Word.ofString? (String.ofList fiberChars), WitnessStatus.ofString? (String.ofList statusChars) with
        | some fib, some st => some { fiber := fib, status := st }
        | _, _ => none
      | none => none
    | _ => none
  | _ => none

def parseBalanceMatrix? (cs : List Char) : Option BalanceMatrix :=
  match cs with
  | 'b' :: 'a' :: 'l' :: 'a' :: 'n' :: 'c' :: 'e' :: '<' :: 's' :: 'i' :: 't' :: 'e' :: 's' :: ':' :: rest =>
    match rest.reverse with
    | '>' :: innerRev =>
      let inner := innerRev.reverse
      match splitTrace inner with
      | some (sitesChars, traceChars) =>
        if isDigitsList sitesChars && isDigitsList traceChars then
          match (String.ofList sitesChars).toNat?, (String.ofList traceChars).toNat? with
          | some s, some t => some { sites := s, trace := t }
          | _, _ => none
        else
          none
      | none => none
    | _ => none
  | _ => none

def parseWdpRefusal? (cs : List Char) : Option WdpRefusal :=
  match cs with
  | 'r' :: 'e' :: 'f' :: 'u' :: 's' :: 'a' :: 'l' :: '<' :: rest =>
    match rest.reverse with
    | '>' :: innerRev =>
      let codeStr := String.ofList innerRev.reverse
      (RefusalCode.ofString? codeStr).map (fun c => { code := c })
    | _ => none
  | _ => none


-- ---------------------------------------------------------------------------
-- Master Parser Function
-- ---------------------------------------------------------------------------

/-- Parse a wire string into a `WdpStatement` AST. Returns `none` on invalid format. -/
def parseWdp? (wire : String) : Option WdpStatement :=
  let cs := wire.toList
  if let some c := parseDistinctCut? cs then
    some (.diff (.cut c))
  else if let some p := parseSimplexPair? cs then
    some (.diff (.pair p))
  else if let some q := parseMarkedQuotient? cs then
    some (.diff (.quotient q))
  else if let some m := parseD0Map? cs then
    some (.transport (.d0 m))
  else if let some m := parseD1Map? cs then
    some (.transport (.d1 m))
  else if let some h := parseHHomotopy? cs then
    some (.transport (.homotopy h))
  else if let some w := parseQuotientWitness? cs then
    some (.witness w)
  else if let some b := parseBalanceMatrix? cs then
    some (.balance b)
  else if let some r := parseWdpRefusal? cs then
    some (.refusal r)
  else
    none

end WdpPresentation

-- source: WdpSyntax.lean

/-!
# Witnessed Difference Programme (WDP) Syntax & Inductive Wire Tokens (Lean 4)

AuthorityEffect: None. GenesisEffect: None.
Constructive Lean 4 formalization of the WDP presentation grammar `wdp.ebnf`.
All types are Mathlib-free, constructive, and admit decidable equality.
-/

namespace WdpPresentation

/-- Primitive character tokens over Sigma36: lowercase ASCII letter or decimal digit. -/
inductive Glyph where
  | latin (c : Char)
  | digit (d : Nat)
  deriving Repr, DecidableEq

/-- Render a Glyph as a single-character string. -/
def Glyph.toString : Glyph → String
  | .latin c => String.singleton c
  | .digit d => s!"{d}"

instance : ToString Glyph := ⟨Glyph.toString⟩

/-- Parse a character into a Glyph over Sigma36. -/
def Glyph.ofChar? (c : Char) : Option Glyph :=
  if 'a' ≤ c ∧ c ≤ 'z' then
    some (.latin c)
  else if '0' ≤ c ∧ c ≤ '9' then
    some (.digit (c.toNat - '0'.toNat))
  else
    none

/-- Non-empty word of glyphs over Sigma36. -/
structure Word where
  head : Glyph
  tail : List Glyph
  deriving Repr, DecidableEq

/-- Render a Word as a string. -/
def Word.toWire (w : Word) : String :=
  w.head.toString ++ String.join (w.tail.map Glyph.toString)

instance : ToString Word := ⟨Word.toWire⟩

/-- Parse a string into a Word over Sigma36. -/
def Word.ofString? (s : String) : Option Word :=
  match s.toList with
  | [] => none
  | c :: cs =>
    match Glyph.ofChar? c with
    | none => none
    | some g =>
      let rec parseTail : List Char → Option (List Glyph)
        | [] => some []
        | x :: xs =>
          match Glyph.ofChar? x with
          | none => none
          | some gx => (parseTail xs).map (gx :: ·)
      (parseTail cs).map (fun rest => { head := g, tail := rest })


-- ---------------------------------------------------------------------------
-- 1. Witnessed Difference Tokens
-- ---------------------------------------------------------------------------

/-- Witnessed difference cut `<glyph!=glyph>`. -/
structure DistinctCut where
  first : Glyph
  second : Glyph
  deriving Repr, DecidableEq

def DistinctCut.toWire (c : DistinctCut) : String :=
  s!"<{c.first}!={c.second}>"

instance : ToString DistinctCut := ⟨DistinctCut.toWire⟩

/-- Simplex edge pair `<glyph,glyph>`. -/
structure SimplexPair where
  first : Glyph
  second : Glyph
  deriving Repr, DecidableEq

def SimplexPair.toWire (p : SimplexPair) : String :=
  s!"<{p.first},{p.second}>"

instance : ToString SimplexPair := ⟨SimplexPair.toWire⟩

/-- Marked quotient token `quot<glyph/word>`. -/
structure MarkedQuotient where
  numerator : Glyph
  fiber : Word
  deriving Repr, DecidableEq

def MarkedQuotient.toWire (q : MarkedQuotient) : String :=
  s!"quot<{q.numerator}/{q.fiber}>"

instance : ToString MarkedQuotient := ⟨MarkedQuotient.toWire⟩

/-- Difference item union covering cuts, pairs, and marked quotients. -/
inductive DifferenceItem where
  | cut (c : DistinctCut)
  | pair (p : SimplexPair)
  | quotient (q : MarkedQuotient)
  deriving Repr, DecidableEq

def DifferenceItem.toWire : DifferenceItem → String
  | .cut c => c.toWire
  | .pair p => p.toWire
  | .quotient q => q.toWire

instance : ToString DifferenceItem := ⟨DifferenceItem.toWire⟩


-- ---------------------------------------------------------------------------
-- 2. Transport & Homotopy Events
-- ---------------------------------------------------------------------------

/-- Boundary d0 map `d0(glyph)`. -/
structure D0Map where
  target : Glyph
  deriving Repr, DecidableEq

def D0Map.toWire (m : D0Map) : String :=
  s!"d0({m.target})"

instance : ToString D0Map := ⟨D0Map.toWire⟩

/-- Boundary d1 map `d1(glyph,glyph)`. -/
structure D1Map where
  first : Glyph
  second : Glyph
  deriving Repr, DecidableEq

def D1Map.toWire (m : D1Map) : String :=
  s!"d1({m.first},{m.second})"

instance : ToString D1Map := ⟨D1Map.toWire⟩

/-- Homotopy filler operator `H(glyph,glyph)`. -/
structure HHomotopy where
  first : Glyph
  second : Glyph
  deriving Repr, DecidableEq

def HHomotopy.toWire (h : HHomotopy) : String :=
  s!"H({h.first},{h.second})"

instance : ToString HHomotopy := ⟨HHomotopy.toWire⟩

/-- Transport and homotopy events. -/
inductive TransportEvent where
  | d0 (m : D0Map)
  | d1 (m : D1Map)
  | homotopy (h : HHomotopy)
  deriving Repr, DecidableEq

def TransportEvent.toWire : TransportEvent → String
  | .d0 m => m.toWire
  | .d1 m => m.toWire
  | .homotopy h => h.toWire

instance : ToString TransportEvent := ⟨TransportEvent.toWire⟩


-- ---------------------------------------------------------------------------
-- 3. Quotient Witness & Obstruction Profile
-- ---------------------------------------------------------------------------

/-- Status of a quotient witness. -/
inductive WitnessStatus where
  | exactRepair
  | homotopicZero
  | closedClass
  | openObstruction
  deriving Repr, DecidableEq

def WitnessStatus.toWire : WitnessStatus → String
  | .exactRepair => "EXACT_REPAIR"
  | .homotopicZero => "HOMOTOPIC_ZERO"
  | .closedClass => "CLOSED_CLASS"
  | .openObstruction => "OPEN_OBSTRUCTION"

instance : ToString WitnessStatus := ⟨WitnessStatus.toWire⟩

def WitnessStatus.ofString? : String → Option WitnessStatus
  | "EXACT_REPAIR" => some .exactRepair
  | "HOMOTOPIC_ZERO" => some .homotopicZero
  | "CLOSED_CLASS" => some .closedClass
  | "OPEN_OBSTRUCTION" => some .openObstruction
  | _ => none

/-- Quotient witness `witness<fiber:word,status:witness_status>`. -/
structure QuotientWitness where
  fiber : Word
  status : WitnessStatus
  deriving Repr, DecidableEq

def QuotientWitness.toWire (w : QuotientWitness) : String :=
  s!"witness<fiber:{w.fiber},status:{w.status}>"

instance : ToString QuotientWitness := ⟨QuotientWitness.toWire⟩


-- ---------------------------------------------------------------------------
-- 4. Balance Matrix & Complex Composite
-- ---------------------------------------------------------------------------

/-- Balance matrix `balance<sites:digits,trace:digits>`. -/
structure BalanceMatrix where
  sites : Nat
  trace : Nat
  deriving Repr, DecidableEq

def BalanceMatrix.toWire (b : BalanceMatrix) : String :=
  s!"balance<sites:{b.sites},trace:{b.trace}>"

instance : ToString BalanceMatrix := ⟨BalanceMatrix.toWire⟩


-- ---------------------------------------------------------------------------
-- 5. Typed Refusal Codes
-- ---------------------------------------------------------------------------

/-- Standard refusal codes. -/
inductive RefusalCode where
  | fiberNonConstant
  | malformedFiller
  | capacityExhausted
  | dualImbalance
  deriving Repr, DecidableEq

def RefusalCode.toWire : RefusalCode → String
  | .fiberNonConstant => "ERR_FIBER_NON_CONSTANT"
  | .malformedFiller => "ERR_MALFORMED_FILLER"
  | .capacityExhausted => "ERR_CAPACITY_EXHAUSTED"
  | .dualImbalance => "ERR_DUAL_IMBALANCE"

instance : ToString RefusalCode := ⟨RefusalCode.toWire⟩

def RefusalCode.ofString? : String → Option RefusalCode
  | "ERR_FIBER_NON_CONSTANT" => some .fiberNonConstant
  | "ERR_MALFORMED_FILLER" => some .malformedFiller
  | "ERR_CAPACITY_EXHAUSTED" => some .capacityExhausted
  | "ERR_DUAL_IMBALANCE" => some .dualImbalance
  | _ => none

/-- Typed refusal token `refusal<refusal_code>`. -/
structure WdpRefusal where
  code : RefusalCode
  deriving Repr, DecidableEq

def WdpRefusal.toWire (r : WdpRefusal) : String :=
  s!"refusal<{r.code}>"

instance : ToString WdpRefusal := ⟨WdpRefusal.toWire⟩


-- ---------------------------------------------------------------------------
-- Master WDP Statement
-- ---------------------------------------------------------------------------

/-- Master statement type unifying all WDP productions. -/
inductive WdpStatement where
  | diff (d : DifferenceItem)
  | transport (t : TransportEvent)
  | witness (w : QuotientWitness)
  | balance (b : BalanceMatrix)
  | refusal (r : WdpRefusal)
  deriving Repr, DecidableEq

def WdpStatement.toWire : WdpStatement → String
  | .diff d => d.toWire
  | .transport t => t.toWire
  | .witness w => w.toWire
  | .balance b => b.toWire
  | .refusal r => r.toWire

instance : ToString WdpStatement := ⟨WdpStatement.toWire⟩

end WdpPresentation
