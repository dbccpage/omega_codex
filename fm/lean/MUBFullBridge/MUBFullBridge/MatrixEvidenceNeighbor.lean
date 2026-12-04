import MUBFullBridge.MatrixEvidenceRanges
import MUBFullBridge.CompactCoverData
import MUBFullBridge.MatrixEvidenceShard

/-! The second closed East interval on component `(0,+1)`. Each numerical
comparison uses its own regenerated matrices and its deposited scalar row. -/
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 100000000

namespace MUBFullBridge.MatrixEvidence.Arc0Row1
open CompactCover
private noncomputable def p : Payload :=
  matrixShardPayload% "arc-00/000000.mubws.zst" 0 0 64 1
private noncomputable def r : Row :=
  (depositedRows% 0 1 1 : List Row)[0]'(by decide +kernel)
private theorem h0 : p.boundTo 0 1 r = true := by decide +kernel
private theorem h1 : MidpointBraRounding.roundCheck 0 r.mid p.a0 p.bounds.roundA = true := by decide +kernel
private theorem h2 : MidpointBraRounding.deltaCheck r.lo r.mid r.hi p.bounds.roundA p.bounds.deltaA = true := by decide +kernel
private theorem h3 : WitnessStages.firstCheck p r = true := by decide +kernel
private theorem h4 : WitnessStages.secondCheck p r = true := by decide +kernel
private theorem h5 : p.normChecks r = true := by decide +kernel
private theorem h6 : p.measurementsCheck = true := by decide +kernel
private theorem h7 : p.traceCheck = true := by decide +kernel
private theorem h8 : p.quadCheck = true := by decide +kernel
private theorem h9 : p.residualCheck r = true := by decide +kernel

theorem checked : ∃ (p : Payload) (r : Row),
    l0PosEast.rows[1]? = some r ∧ Checked 0 1 p r :=
  ⟨p, r, rfl, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
run_cmd do
  let allowed : Array Lean.Name := #[``propext, ``Classical.choice, ``Quot.sound]
  for dependency in (← Lean.collectAxioms ``checked) do
    unless allowed.contains dependency do
      throwError "checked has an unverified dependency: {dependency}"
#print axioms checked
end MUBFullBridge.MatrixEvidence.Arc0Row1
