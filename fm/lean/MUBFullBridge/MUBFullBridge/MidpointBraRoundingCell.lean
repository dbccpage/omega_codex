import MUBFullBridge.MatrixEvidenceCell
import MUBFullBridge.MidpointBraRounding

/-! The first deposited midpoint and its 48 exported Gaussian integers. -/
namespace MUBFullBridge.MidpointBraRounding
open MatrixEvidence

set_option maxRecDepth 20000
set_option maxHeartbeats 100000000

/-- All 96 real component rounding errors together fit in three fixed-point units. -/
theorem first_rounding_checked :
    roundCheck firstPayload.arc firstRow.mid firstPayload.a0 firstPayload.bounds.roundA = true := by
  decide +kernel

/-- Tightening the proposed Frobenius cap by one fixed-point unit rejects this bra. -/
theorem first_rounding_rejects_smaller :
    roundCheck firstPayload.arc firstRow.mid firstPayload.a0 (firstPayload.bounds.roundA-1) = false := by
  decide +kernel

/-- The exact endpoint and denominator comparison covers the whole first cell. -/
theorem first_delta_checked :
    deltaCheck firstRow.lo firstRow.mid firstRow.hi firstPayload.bounds.roundA
      firstPayload.bounds.deltaA = true := by decide +kernel

#print axioms first_delta_checked
#print axioms first_rounding_checked
#print axioms first_rounding_rejects_smaller

end MUBFullBridge.MidpointBraRounding
