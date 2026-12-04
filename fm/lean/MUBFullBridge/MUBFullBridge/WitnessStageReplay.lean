import MUBFullBridge.WitnessStages
import MUBFullBridge.MatrixEvidenceCell

/-! Stage-one and stage-two replay on the actual first East cell of component
`(0,+1)`. The damaged inverse changes its first real entry by one physical unit. -/

namespace MUBFullBridge.WitnessStages
open WitnessMatrixBounds MatrixEvidence CompactCover

set_option maxRecDepth 100000
set_option maxHeartbeats 100000000

theorem first_stage_one_checked : firstCheck firstPayload firstRow = true := by decide +kernel

theorem first_stage_two_checked : secondCheck firstPayload firstRow = true := by decide +kernel

theorem first_rejects_right_inverse_damage :
    let src := firstPayload.pA
    let damaged := Dense.fromRows src.rows src.cols (src.data.modify 0 (fun row =>
      row.modify 0 (fun z => Gauss.add z ((scale : Int), 0))))
    inverseCheck scale firstPayload.bounds.rhoAP (table firstPayload.a0 4 12)
      (table damaged 12 4) = false := by decide +kernel

#print axioms first_stage_one_checked
#print axioms first_stage_two_checked
#print axioms first_rejects_right_inverse_damage

end MUBFullBridge.WitnessStages
