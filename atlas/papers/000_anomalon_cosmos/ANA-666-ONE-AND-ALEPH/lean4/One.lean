import One.TOEV0
import One.Core
import One.Aleph
import One.AlephIR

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

def main : IO Unit := do
  IO.println "=== OneAleph Unified Verification (AuthorityEffect: none) ==="
  Aleph.Finite.replay
  IO.println "=== All Lean proofs elaborated; all finite replays passed. ==="