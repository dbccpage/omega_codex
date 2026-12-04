import MUBFullBridge.CompactCoverData
import MUBFullBridge.MatrixEvidenceReplay
import MUBFullBridge.MatrixEvidenceChecks
import MUBFullBridge.MidpointBraRoundingCell
import MUBFullBridge.WitnessStageReplay

/-! The matrix replay uses the literal first source row of the deposited East arc. -/
namespace MUBFullBridge.MatrixEvidence
open CompactCover
set_option maxRecDepth 20000
set_option maxHeartbeats 100000000

theorem first_is_deposited : l0PosEast.rows[0]? = some firstRow := by rfl

theorem first_checked : Checked 0 0 firstPayload firstRow :=
  ⟨first_key_and_shapes, MidpointBraRounding.first_rounding_checked,
    MidpointBraRounding.first_delta_checked, WitnessStages.first_stage_one_checked,
    WitnessStages.first_stage_two_checked, first_gram_and_multiplier, first_measurement_rows,
    first_trace_coefficients, first_rounded_quadrics, first_cubic_residual⟩

end MUBFullBridge.MatrixEvidence
