import One.«2.3.DefectCoupling»
import One.«1.0.Core»
import One.«1.1.Aleph»
import One.«1.2.AlephIR»
import One.«1.4.Consolidation»
import One.«1.5.FaithfulNormalization»
import One.«3.0.RepairBoundaries»
import One.«3.1.NormalFormCountermodels»
import One.«3.2.RegressionControls»

set_option autoImplicit false

/-! ============================================================================
    AXIOM AUDIT & EXECUTABLE RECEIPT
============================================================================ -/

#print axioms One.Fence.exposure_at_least
#print axioms One.Fence.nothing_follows
#print axioms One.Kernel.O_blocks_factors
#print axioms One.Kernel.joint_least
#print axioms One.Kernel.realized_fiber_decode_iff
#print axioms One.Kernel.every_binary_demand_factors_iff_injective
#print axioms One.Kernel.total_factorization
#print axioms One.Kernel.free_or_paid
#print axioms One.Dual.Words.allModels
#print axioms One.Dual.LU_not_injective
#print axioms One.Dual.Cycle.ir1_does_not_determine_ir2
#print axioms One.Dual.Cycle.anchor_unique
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
#print axioms AlephIR.ir1_strictly_weaker_than_ir2
#print axioms AlephIR.probe_obstruction_blocks_merge
#print axioms AlephIR.future_congruence_preserves_demands

#print axioms AlephIR.SymbolGame.refusal_blocks_merge
#print axioms AlephIR.SymbolGame.refusal_blocks_decoder
#print axioms AlephIR.SymbolGame.PartialSection.refuses_iff

-- Remaining source theorems and additional consolidation results.
#print axioms One.Kernel.sharing
#print axioms One.Kernel.ek_collapse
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
#print axioms One.Kernel.joint
#print axioms One.Kernel.realized
#print axioms One.Kernel.binary_retains_iff_injective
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
#print axioms One.Dual.Words.inject
#print axioms One.Dual.Words.invert
#print axioms One.Dual.Words.loss
#print axioms One.Dual.Words.infiniteOrbit
#print axioms One.Dual.Words.sound
#print axioms One.Dual.Words.freeEval
#print axioms One.Dual.Words.noCoarsest
#print axioms One.Dual.Words.unary
#print axioms One.Dual.Words.noPair
#print axioms One.Kernel.twoReports
#print axioms One.Kernel.receiptLimit
#print axioms Aleph.Algebra.finiteUse
#print axioms Aleph.Algebra.jointPool
#print axioms Aleph.Algebra.avoid
#print axioms Aleph.Algebra.orCompletion
#print axioms Aleph.Chains.badEK
#print axioms Aleph.Chains.badLaw
#print axioms Aleph.Finite.flipFixture
#print axioms AlephIR.ComponentBoundary.parentAgrees
#print axioms AlephIR.ComponentBoundary.displayAgrees
#print axioms AlephIR.ComponentBoundary.distinctions
#print axioms AlephIR.ComponentBoundary.parentStable
#print axioms Aleph.Models.threeAnswers
#print axioms Aleph.Models.binaryLoss
#print axioms Aleph.Models.rayCover
#print axioms Aleph.Models.noInvariantMap
#print axioms Aleph.Models.modFourObstruction
#print axioms Aleph.Models.certificateGap

-- DifferentialAudit principals (PR #1509 final integration).
#print axioms One.FaithfulNormalization.mergeable_greatest
#print axioms One.FaithfulNormalization.exists_coarsestWitness
#print axioms One.FaithfulNormalization.mergeable_hetFamily
#print axioms One.FaithfulNormalization.extractSep_minimal
#print axioms One.FaithfulNormalization.countdown_three_quantities
#print axioms One.FaithfulNormalization.admitted_id_iff_paid
#print axioms One.DifferentialAudit.unrestricted_reach_iff
#print axioms One.DifferentialAudit.weakest_restriction
#print axioms One.DifferentialAudit.refusedReach_carries_apart
#print axioms One.DifferentialAudit.receipt_never_authority
#print axioms One.DifferentialAudit.kernel_retains_no_obstruction
#print axioms One.DifferentialAudit.no_largest
#print axioms One.DifferentialAudit.no_natural_representative
#print axioms One.DifferentialAudit.sep_no_common_upper_bound
#print axioms One.DifferentialAudit.maximal_vs_greatest_contract
#print axioms One.DifferentialAudit.verifyRREF_sound
#print axioms One.FaithfulNormalization.futureReport_greatest_five
#print axioms One.FaithfulNormalization.empty_alphabet_futureReport_eq_iff
#print axioms One.FaithfulNormalization.all_disabled_futureReport_eq_iff
#print axioms One.FaithfulNormalization.constant_obs_all_disabled_mergeable
#print axioms One.FaithfulNormalization.zero_costs_wordCost
#print axioms One.DifferentialAudit.spanW_rowEquivalent
#print axioms One.DifferentialAudit.rref_uniqueness_of_obligation
#print axioms One.DifferentialAudit.rref_sep_uniqueness

def main : IO Unit := do
  IO.println "=== OneAleph Unified Verification (AuthorityEffect: none) ==="
  Aleph.Finite.replay
  IO.println "=== All Lean proofs elaborated; all finite replays passed. ==="
