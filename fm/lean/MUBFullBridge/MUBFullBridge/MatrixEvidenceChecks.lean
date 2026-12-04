import MUBFullBridge.WitnessStages
import MUBFullBridge.MidpointBraRounding

/-! Joint numerical terms for a fixed component, chart, row index, decoded
matrix witness and exact scalar row. Each field names a distinct comparison. -/
namespace MUBFullBridge.MatrixEvidence
open CompactCover

structure Checked (arc index : Nat) (p : Payload) (r : Row) : Prop where
  key : p.boundTo arc index r = true
  midpoint : MidpointBraRounding.roundCheck arc r.mid p.a0 p.bounds.roundA = true
  delta : MidpointBraRounding.deltaCheck r.lo r.mid r.hi p.bounds.roundA p.bounds.deltaA = true
  stageOne : WitnessStages.firstCheck p r = true
  stageTwo : WitnessStages.secondCheck p r = true
  norms : p.normChecks r = true
  measurements : p.measurementsCheck = true
  trace : p.traceCheck = true
  quadrics : p.quadCheck = true
  residual : p.residualCheck r = true

end MUBFullBridge.MatrixEvidence
