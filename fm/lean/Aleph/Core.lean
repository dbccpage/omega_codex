import Aleph.PhysicsAscent
import Aleph.Core.«2.3.DefectCoupling»
import Aleph.Core.«1.0.Core»
import Aleph.Core.«1.1.Aleph»
import Aleph.Core.«1.2.AlephIR»
import Aleph.Core.«1.4.Consolidation»
import Aleph.Core.«1.5.FaithfulNormalization»
import Aleph.Core.«3.0.RepairBoundaries»
import Aleph.Core.«3.1.NormalFormCountermodels»
import Aleph.Core.«3.2.RegressionControls»
import Aleph.IrLedgerCore
import Aleph.IrLedgerCounterexamples
import Aleph.Core.«0.2.FoundationalEquivalences»
import Aleph.Core.«0.3.TwoRulesObstructionAlgebra»
import Aleph.Core.«0.4.RepairMinimality»
import Aleph.Core.«0.5.LiftForgetUnderdetermination»
import Aleph.Core.«0.6.CutLawsAndResiduals»
import Aleph.Core.«0.7.OperadAndLocalBounds»
import Aleph.Core.«0.8.ExecutableObstructionSearch»
import Aleph.Core.«0.9.HostBoundaryControls»
import Aleph.Core.«0.10.AlignmentObstruction»

set_option autoImplicit false

/-! ============================================================================
    AXIOM AUDIT & EXECUTABLE RECEIPT
============================================================================ -/

#print axioms AlephCore.Fence.exposure_at_least
#print axioms AlephCore.Fence.nothing_follows
#print axioms AlephCore.Kernel.O_blocks_factors
#print axioms AlephCore.Kernel.joint_least
#print axioms AlephCore.Kernel.realized_fiber_decode_iff
#print axioms AlephCore.Kernel.every_binary_demand_factors_iff_injective
#print axioms AlephCore.Kernel.total_factorization
#print axioms AlephCore.Kernel.free_or_paid
#print axioms AlephCore.Dual.Words.allModels
#print axioms AlephCore.Dual.LU_not_injective
#print axioms AlephCore.Dual.Cycle.ir1_does_not_determine_ir2
#print axioms AlephCore.Dual.Cycle.anchor_unique
#print axioms Aleph.Dynamics.mergeFeasible
#print axioms Aleph.Dynamics.collapseCriterion
#print axioms Aleph.Algebra.saturation
#print axioms Aleph.Algebra.repair
#print axioms Aleph.Chains.baseDichotomy
#print axioms Aleph.Chains.commonKernel
#print axioms Aleph.Capacity.fin_pigeonhole
#print axioms Aleph.Capacity.counting_forces_minimal_lift
#print axioms Aleph.Erasure.lawful
#print axioms Aleph.Erasure.trimSafe
#print axioms Aleph.Erasure.Run.trace
#print axioms Aleph.Erasure.Run.requiredGrowth
#print axioms Aleph.Finite.cosmosChecks_pass
#print axioms AlephCore.IR.ir1_strictly_weaker_than_ir2
#print axioms AlephCore.IR.probe_obstruction_blocks_merge
#print axioms AlephCore.IR.future_congruence_preserves_demands

#print axioms AlephCore.IR.SymbolGame.refusal_blocks_merge
#print axioms AlephCore.IR.SymbolGame.refusal_blocks_decoder
#print axioms AlephCore.IR.SymbolGame.PartialSection.refuses_iff

-- Remaining source theorems and additional consolidation results.
#print axioms AlephCore.Kernel.sharing
#print axioms AlephCore.Kernel.ek_collapse
#print axioms Aleph.Algebra.wire
#print axioms Aleph.Algebra.splitWire
#print axioms Aleph.Algebra.equalityGadget
#print axioms Aleph.Algebra.zeroGadget
#print axioms Aleph.Algebra.signedCycle
#print axioms Aleph.Algebra.productLoss
#print axioms Aleph.Algebra.doubleBasis
#print axioms Aleph.Algebra.orStar
#print axioms Aleph.Algebra.noEquivariant
#print axioms Aleph.Algebra.tagFlip
#print axioms AlephCore.Kernel.joint
#print axioms AlephCore.Kernel.realized
#print axioms AlephCore.Kernel.binary_retains_iff_injective
#print axioms Aleph.Dynamics.largest
#print axioms Aleph.Dynamics.stableFuture
#print axioms Aleph.Dynamics.criterion
#print axioms Aleph.Dynamics.adjoin
#print axioms Aleph.Chains.trans
#print axioms Aleph.Chains.least
#print axioms Aleph.Chains.antisymm
#print axioms Aleph.Chains.monotone
#print axioms Aleph.Chains.broken
#print axioms Aleph.Chains.pair
#print axioms Aleph.Chains.forced
#print axioms Aleph.Chains.oldBound
#print axioms Aleph.Chains.row
#print axioms Aleph.Chains.obstruction
#print axioms Aleph.Chains.unitObstruction
#print axioms Aleph.Chains.noThree
#print axioms Aleph.Chains.rightMember
#print axioms Aleph.Chains.widthMember
#print axioms Aleph.Chains.normal
#print axioms Aleph.Chains.baseObstruction
#print axioms Aleph.Algebra.capOne
#print axioms Aleph.Algebra.substitute
#print axioms Aleph.Algebra.exactTarget
#print axioms Aleph.Algebra.capAdd
#print axioms Aleph.Algebra.capLeft
#print axioms Aleph.Algebra.capMul
#print axioms Aleph.Algebra.forward
#print axioms Aleph.Algebra.backward
#print axioms Aleph.Algebra.hitTransfer
#print axioms Aleph.Algebra.unionCriterion
#print axioms Aleph.Algebra.invisible
#print axioms Aleph.Algebra.emptyFailure
#print axioms Aleph.Algebra.parity
#print axioms Aleph.Algebra.noUnitVector
#print axioms Aleph.Algebra.transport
#print axioms Aleph.Algebra.unionLeaf
#print axioms Aleph.Algebra.unionMeet
#print axioms Aleph.Algebra.constantOffset
#print axioms Aleph.Algebra.necessary
#print axioms Aleph.Algebra.realizeMeet
#print axioms Aleph.Algebra.numeral
#print axioms AlephCore.Dual.Words.inject
#print axioms AlephCore.Dual.Words.invert
#print axioms AlephCore.Dual.Words.loss
#print axioms AlephCore.Dual.Words.infiniteOrbit
#print axioms AlephCore.Dual.Words.sound
#print axioms AlephCore.Dual.Words.freeEval
#print axioms AlephCore.Dual.Words.noCoarsest
#print axioms AlephCore.Dual.Words.unary
#print axioms AlephCore.Dual.Words.noPair
#print axioms AlephCore.Kernel.twoReports
#print axioms AlephCore.Kernel.receiptLimit
#print axioms Aleph.Algebra.finiteUse
#print axioms Aleph.Algebra.jointPool
#print axioms Aleph.Algebra.avoid
#print axioms Aleph.Algebra.orCompletion
#print axioms Aleph.Chains.badEK
#print axioms Aleph.Chains.badLaw
#print axioms Aleph.Finite.flipFixture
#print axioms AlephCore.IR.ComponentBoundary.parentAgrees
#print axioms AlephCore.IR.ComponentBoundary.displayAgrees
#print axioms AlephCore.IR.ComponentBoundary.distinctions
#print axioms AlephCore.IR.ComponentBoundary.parentStable
#print axioms Aleph.Models.threeAnswers
#print axioms Aleph.Models.binaryLoss
#print axioms Aleph.Models.rayCover
#print axioms Aleph.Models.noInvariantMap
#print axioms Aleph.Models.modFourObstruction
#print axioms Aleph.Models.certificateGap

-- DifferentialAudit principals (PR #1509 final integration).
#print axioms AlephCore.FaithfulNormalization.mergeable_greatest
#print axioms AlephCore.FaithfulNormalization.exists_coarsestWitness
#print axioms AlephCore.FaithfulNormalization.mergeable_hetFamily
#print axioms AlephCore.FaithfulNormalization.extractSep_minimal
#print axioms AlephCore.FaithfulNormalization.countdown_three_quantities
#print axioms AlephCore.FaithfulNormalization.admitted_id_iff_paid
#print axioms AlephCore.DifferentialAudit.unrestricted_reach_iff
#print axioms AlephCore.DifferentialAudit.weakest_restriction
#print axioms AlephCore.DifferentialAudit.refusedReach_carries_apart
#print axioms AlephCore.DifferentialAudit.receipt_never_authority
#print axioms AlephCore.DifferentialAudit.kernel_retains_no_obstruction
#print axioms AlephCore.DifferentialAudit.no_largest
#print axioms AlephCore.DifferentialAudit.no_natural_representative
#print axioms AlephCore.DifferentialAudit.sep_no_common_upper_bound
#print axioms AlephCore.DifferentialAudit.maximal_vs_greatest_contract
#print axioms AlephCore.DifferentialAudit.verifyRREF_sound
#print axioms AlephCore.FaithfulNormalization.futureReport_greatest_five
#print axioms AlephCore.FaithfulNormalization.empty_alphabet_futureReport_eq_iff
#print axioms AlephCore.FaithfulNormalization.all_disabled_futureReport_eq_iff
#print axioms AlephCore.FaithfulNormalization.constant_obs_all_disabled_mergeable
#print axioms AlephCore.FaithfulNormalization.zero_costs_wordCost
#print axioms AlephCore.DifferentialAudit.spanW_rowEquivalent
#print axioms AlephCore.DifferentialAudit.rref_uniqueness_of_obligation
#print axioms AlephCore.DifferentialAudit.rref_sep_uniqueness

-- IR Ledger & Counterexamples (2026-12-19, review.md integration).
-- Prefix correction 2026-12-26: these theorems are owned by `fm/lean/Aleph`
-- under the `One.*` namespaces (`One.IrLedger.*`, `One.IrLedgerCounterexamples`,
-- `One.PhysicsAscent`); the `AlephCore.*` prefixes previously used here named
-- no constants and failed the build at base. See `CLAIMS_AUDIT.md` item CA-08.
#print axioms One.IrLedger.Foundation.local_records_do_not_determine_incidence
#print axioms One.IrLedger.Foundation.gluing_represents_finite_chain
#print axioms One.IrLedger.Foundation.orientation_forget_obstruction
#print axioms One.IrLedger.Foundation.forget_orientation_equal
#print axioms One.IrLedger.Foundation.contraction_terminates_of_measure
#print axioms One.IrLedger.Foundation.newman_confluent
#print axioms One.IrLedger.Foundation.unique_normal_form_of_confluent
#print axioms One.IrLedger.Exhaustion.isMin_minkowski
#print axioms One.IrLedger.Exhaustion.isMax_minkowski
#print axioms One.IrLedger.Exhaustion.minkowski_assoc
#print axioms One.IrLedger.Exhaustion.Istar_add_closed
#print axioms One.IrLedger.Exhaustion.Istar_indecomposable
#print axioms One.IrLedger.Exhaustion.extremal_monoid_not_finitely_generated
#print axioms One.IrLedger.Comparison.global_section_implies_closed_walk_survival
#print axioms One.IrLedger.Comparison.bijective_holonomy_fixed_point_equiv
#print axioms One.IrLedger.Comparison.spanning_tree_unique_descent
#print axioms One.IrLedger.Comparison.natural_join_assoc
#print axioms One.IrLedger.Comparison.W_concat
#print axioms One.IrLedger.Comparison.naive_does_not_enforce_binding_equality
#print axioms One.IrLedger.Comparison.endpoint_projection_exact_iff
#print axioms One.IrLedger.Comparison.endpoint_projection_shared_overlap_exact_iff
#print axioms One.IrLedger.IR.equivD_equivalence
#print axioms One.IrLedger.IR.equivD_congr
#print axioms One.IrLedger.IR.equivD_maximal
#print axioms One.IrLedger.IR.equivD_union
#print axioms One.IrLedger.IR.quotient_sound
#print axioms One.IrLedger.IR.unsound_iff_obstruction
#print axioms One.IrLedger.IR.sound_surjective_factorization
#print axioms One.IrLedger.IR.profile_complete_invariant
#print axioms One.IrLedger.IR.subset_sat
#print axioms One.IrLedger.IR.profile_sat
#print axioms One.IrLedger.IR.sat_idem
#print axioms One.IrLedger.IR.sat_unique_maximal
#print axioms One.IrLedger.IR.equivL_unrestricted
#print axioms One.IrLedger.IR.full_recovery_iff
#print axioms One.IrLedger.IR.lift_exists_iff_receipt_sufficient
#print axioms One.IrLedger.IR.obstruction_does_not_imply_repair
#print axioms One.IrLedger.IR.receipt_coarsening_can_destroy_lift
#print axioms One.IrLedger.IR.lift_requires_larger_carrier
#print axioms One.IrLedger.IR.pigeonhole
#print axioms One.IrLedger.IR.no_fixed_finite_receipt_budget
#print axioms One.IrLedger.IR.internal_reducedness_not_external_adequacy
#print axioms One.IrLedger.IR.receipt_equiv_characterizes_sufficiency
#print axioms One.IrLedgerCounterexamples.c01_local_records_not_composition
#print axioms One.IrLedgerCounterexamples.c03_orientation_obstruction
#print axioms One.IrLedgerCounterexamples.c04_boolean_blocking_quotient
#print axioms One.IrLedgerCounterexamples.c05_single_role_reversing_gluing_irreducible
#print axioms One.IrLedgerCounterexamples.c07_non_unique_exhaustion_depth
#print axioms One.IrLedgerCounterexamples.c08_zero_one_not_in_Istar
#print axioms One.IrLedgerCounterexamples.c09_four_vertex_tree_no_global_section
#print axioms One.IrLedgerCounterexamples.c10_k4_three_color_closed_walk_no_global
#print axioms One.IrLedgerCounterexamples.c11_ambiguous_transport_globally_realizable
#print axioms One.IrLedgerCounterexamples.c15_incomplete_observable_region
#print axioms One.IrLedgerCounterexamples.c16_non_unique_minimal_generators
#print axioms One.IrLedgerCounterexamples.c17_same_receipt_noniso_refinements
#print axioms One.IrLedgerCounterexamples.p4_three_history_clock_spin_underdetermination

-- DefectCoupling & PhysicsAscent coverage (2026-12-25 consolidation).
#print axioms AlephCore.DefectCoupling.controls
#print axioms AlephCore.DefectCoupling.order_control
#print axioms AlephCore.DefectCoupling.audit
#print axioms One.PhysicsAscent.canDecodeAll_iff_sound
#print axioms One.PhysicsAscent.O_blocks_factors
#print axioms One.PhysicsAscent.factors_iff_fiberConstant
#print axioms One.PhysicsAscent.exact_iff_period_zero
#print axioms One.PhysicsAscent.no_common_clock
#print axioms One.PhysicsAscent.summaryClosed_iter

-- Consolidated Foundational Modules (0.2–0.10; renamed from 000–030 on 2026-12-26).
#print axioms AlephCore.FoundationalEquivalences.one_O_iff_aleph_O
#print axioms AlephCore.FoundationalEquivalences.one_factors_iff_aleph_factors
#print axioms AlephCore.FoundationalEquivalences.one_joint_eq_aleph_joint
#print axioms AlephCore.FoundationalEquivalences.fiberConstant_iff_authAdequate
#print axioms AlephCore.FoundationalEquivalences.auth_factorsThrough_implies_one_factors
#print axioms AlephCore.FoundationalEquivalences.observer_zeroKernel_left_inv
#print axioms AlephCore.FoundationalEquivalences.observer_zeroKernel_right_inv
#print axioms AlephCore.FoundationalEquivalences.observer_zeroRel_iff_kernel_zeroRel
#print axioms AlephCore.FoundationalEquivalences.decoder_preserves_fibers
#print axioms AlephCore.FoundationalEquivalences.finite_collapsed_no_decoder
#print axioms AlephCore.FoundationalEquivalences.dynamics_future_iff_thetaFam
#print axioms AlephCore.FoundationalEquivalences.empty_source_fiber_constant_not_factors
#print axioms AlephCore.FoundationalEquivalences.irrefl_not_symm_witness
#print axioms AlephCore.FoundationalEquivalences.directedEdge_not_O
#print axioms AlephCore.TwoRulesObstructionAlgebra.lexAcc
#print axioms AlephCore.TwoRulesObstructionAlgebra.moveDecreases
#print axioms AlephCore.TwoRulesObstructionAlgebra.moveTerminates
#print axioms AlephCore.TwoRulesObstructionAlgebra.extension_can_destroy_protected_demand
#print axioms AlephCore.TwoRulesObstructionAlgebra.fork_terminates
#print axioms AlephCore.TwoRulesObstructionAlgebra.fork_not_confluent
#print axioms AlephCore.TwoRulesObstructionAlgebra.termination_not_progress
#print axioms AlephCore.TwoRulesObstructionAlgebra.progress_not_termination
#print axioms AlephCore.TwoRulesObstructionAlgebra.repair_order_not_confluent
#print axioms AlephCore.TwoRulesObstructionAlgebra.confluent_allows_nonminimal_step
#print axioms AlephCore.RepairMinimality.collapsed_no_decoder
#print axioms AlephCore.RepairMinimality.extended_exact
#print axioms AlephCore.RepairMinimality.extended_public_still_collapses
#print axioms AlephCore.RepairMinimality.replacement_exact
#print axioms AlephCore.RepairMinimality.demand_change_ne_obstruction_removal
#print axioms AlephCore.RepairMinimality.warrant_does_not_entail_authority
#print axioms AlephCore.RepairMinimality.no_least_repair
#print axioms AlephCore.RepairMinimality.tri_least_implies_inclusion_minimal
#print axioms AlephCore.RepairMinimality.tri_cardMin_implies_inclusion_minimal
#print axioms AlephCore.RepairMinimality.tri_inclusion_minimal_implies_locally_irreducible
#print axioms AlephCore.RepairMinimality.pq_locally_irreducible_not_card_min
#print axioms AlephCore.RepairMinimality.pqr_locally_irreducible_not_inclusion_minimal
#print axioms AlephCore.LiftForgetUnderdetermination.finite_underdetermination
#print axioms AlephCore.LiftForgetUnderdetermination.residuals_injective
#print axioms AlephCore.LiftForgetUnderdetermination.minimal_residual_repair
#print axioms AlephCore.LiftForgetUnderdetermination.raw_roundtrip
#print axioms AlephCore.LiftForgetUnderdetermination.raw_read_pub_stuck
#print axioms AlephCore.LiftForgetUnderdetermination.mSep_not_iso_mCol
#print axioms AlephCore.LiftForgetUnderdetermination.mSep_not_iso_mSwap
#print axioms AlephCore.LiftForgetUnderdetermination.mCol_not_iso_mSwap
#print axioms AlephCore.LiftForgetUnderdetermination.no_upper_safe_eq
#print axioms AlephCore.CutLawsAndResiduals.pairable_subsingleton
#print axioms AlephCore.CutLawsAndResiduals.cut_laws_independent
#print axioms AlephCore.CutLawsAndResiduals.residual_comp
#print axioms AlephCore.CutLawsAndResiduals.residual_capacity_non_multiplicative
#print axioms AlephCore.CutLawsAndResiduals.binary_breaks_unary_on_three
#print axioms AlephCore.OperadAndLocalBounds.A29_one_color_binary_operad_infinite_arities
#print axioms AlephCore.OperadAndLocalBounds.A29_no_finite_cover
#print axioms AlephCore.OperadAndLocalBounds.A30_non_iso_binary_hom_sets
#print axioms AlephCore.OperadAndLocalBounds.no_local_pr_box
#print axioms AlephCore.ExecutableObstructionSearch.findObstructionList_some_sound
#print axioms AlephCore.ExecutableObstructionSearch.findObstructionList_none_complete
#print axioms AlephCore.ExecutableObstructionSearch.bool_collapsed_exec_witness
#print axioms AlephCore.ExecutableObstructionSearch.bool_identity_exec_clear
#print axioms AlephCore.HostBoundaryControls.vacuous_premise_soundness_gap
#print axioms AlephCore.HostBoundaryControls.interpretation_underdetermination
#print axioms AlephCore.HostBoundaryControls.single_use_unit_warrant_unique
#print axioms AlephCore.HostBoundaryControls.ind_ne_id_witness
#print axioms AlephCore.HostBoundaryControls.not_ind_implies_ne_witness
#print axioms AlephCore.HostBoundaryControls.left_local
#print axioms AlephCore.HostBoundaryControls.right_local
#print axioms AlephCore.HostBoundaryControls.untagged_joint_impossible
#print axioms AlephCore.HostBoundaryControls.tagged_joint_exists
#print axioms AlephCore.HostBoundaryControls.refusal_ne_negation
#print axioms AlephCore.HostBoundaryControls.oneshot_non_assoc_witness
#print axioms AlephCore.HostBoundaryControls.oneshot_no_left_identity
#print axioms AlephCore.AlignmentObstruction.decodeAlign_toFun_inj
#print axioms AlephCore.AlignmentObstruction.encodeAlign_decodeAlign
#print axioms AlephCore.AlignmentObstruction.decodeAlign_encodeAlign
#print axioms AlephCore.AlignmentObstruction.alignment_obstruction_of_lt
#print axioms AlephCore.AlignmentObstruction.alignment_binary_obstruction
#print axioms AlephCore.AlignmentObstruction.alignment_binary_achievable
#print axioms AlephCore.AlignmentObstruction.alignment_min_bits_exact
#print axioms AlephCore.AlignmentObstruction.alignment_min_bits_table
#print axioms AlephCore.AlignmentObstruction.two_slot_symmetry_obstruction

def main : IO Unit := do
  IO.println "=== OneAleph Unified Verification (AuthorityEffect: none) ==="
  Aleph.Finite.replay
  IO.println "=== All Lean proofs elaborated; all finite replays passed. ==="
