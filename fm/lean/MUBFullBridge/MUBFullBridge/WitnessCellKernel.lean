import MUBFullBridge.WitnessStageLower
import MUBFullBridge.WitnessStageReplay
import MUBFullBridge.MidpointBraRoundingCell

/-! The first-stage corrected eight columns exist at every real parameter of the
first closed East cell. The comparison is pointwise over all eight-dimensional
input vectors. The cost is the output norm change against the decoded basis. -/

namespace MUBFullBridge.WitnessStages
open MatrixEvidence CompactCover WitnessMatrixBounds MidpointBraRounding

theorem physical_first_stage (p : Payload) (r : Row) (hv : r.valid = true)
    (hs : firstCheck p r = true)
    (hr : roundCheck p.arc r.mid p.a0 p.bounds.roundA = true)
    (hd : deltaCheck r.lo r.mid r.hi p.bounds.roundA p.bounds.deltaA = true)
    {t : ℝ} (ht : (midpoint r.lo : ℝ) ≤ t ∧ t ≤ (midpoint r.hi : ℝ)) :
    SpanningStage (physical p.arc t) (eval scale (table p.w 12 8))
      ((r.eW:ℝ)/scale) ((r.sW:ℝ)/scale) :=
  first_spanning_stage p r hv hs _ (deltaCheck_sound _ _ _ _ _ _ _ hr hd ht)

private theorem first_scalars_checked : firstRow.valid = true := by decide +kernel

/-- All four complex bra equations have an exact eight-column kernel basis
with the deposited pointwise lower stretch on the actual first closed cell. -/
theorem first_cell_bra_kernel {t : ℝ}
    (ht : (midpoint firstRow.lo : ℝ) ≤ t ∧ t ≤ (midpoint firstRow.hi : ℝ)) :
    SpanningStage (physical firstPayload.arc t) (eval scale (table firstPayload.w 12 8))
      ((firstRow.eW:ℝ)/scale) ((firstRow.sW:ℝ)/scale) :=
  physical_first_stage firstPayload firstRow first_scalars_checked first_stage_one_checked
    first_rounding_checked first_delta_checked ht

#print axioms physical_first_stage
#print axioms first_cell_bra_kernel

end MUBFullBridge.WitnessStages
