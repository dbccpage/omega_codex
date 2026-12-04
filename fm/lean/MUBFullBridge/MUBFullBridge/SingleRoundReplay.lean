import MUBFullBridge.RoundChecksFromTables
import MUBFullBridge.MatrixEvidenceBinding

/-! Physical trace, measurement and Plücker coefficient comparisons on the
transported witness for the first closed East cell of component `(0,+1)`. -/
namespace MUBFullBridge.SingleRoundWitness
open MatrixEvidence

theorem first_trace_round : traceRoundCheck firstPayload = true :=
  (roundChecks_of_tables first_checked).2.1

theorem first_measurement_round : measurementRoundCheck firstPayload = true :=
  (roundChecks_of_tables first_checked).1

theorem first_quad_round : quadRoundCheck firstPayload = true :=
  (roundChecks_of_tables first_checked).2.2

#print axioms first_trace_round
#print axioms first_measurement_round
#print axioms first_quad_round
end MUBFullBridge.SingleRoundWitness
