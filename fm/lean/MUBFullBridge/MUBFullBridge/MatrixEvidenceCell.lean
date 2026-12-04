import MUBFullBridge.CompactCoverLoader
import MUBFullBridge.MatrixEvidenceShard

/-! The first closed East cell on component `(0,+1)`, with its own regenerated
integer matrices. Numerical comparisons in the companion replay use these entries. -/
namespace MUBFullBridge.MatrixEvidence
open CompactCover
set_option maxRecDepth 20000
set_option maxHeartbeats 100000000

noncomputable def firstRow : Row := (depositedRows% 0 0 1 : List Row)[0]'(by decide +kernel)
noncomputable def firstPayload : Payload :=
  matrixShardPayload% "arc-00/000000.mubws.zst" 0 0 64 0

theorem first_key_and_shapes : firstPayload.boundTo 0 0 firstRow = true := by decide +kernel

/-- A record from the sibling chart fails even with the same dyadic endpoints. -/
theorem first_rejects_wrong_chart : firstPayload.boundTo 1 0 firstRow = false := by decide +kernel

end MUBFullBridge.MatrixEvidence
