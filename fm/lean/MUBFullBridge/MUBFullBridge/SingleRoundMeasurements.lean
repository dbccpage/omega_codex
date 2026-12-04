import MUBFullBridge.SingleRoundWitness
import MUBFullBridge.MeasurementFrame
import MUBFullBridge.MeasurementFrameRounding

namespace MUBFullBridge.SingleRoundWitness
open MatrixEvidence CompactCover ExteriorPerturbation MeasurementFrameRounding MeasurementFrame
open scoped Matrix.Norms.L2Operator

def weightInt (r : Fin 20) : Nat := if r.val / 5 = 0 then 6 else 1

/-- The decoded fixed measurement frame before multiplying by the kernel minors.
The coordinate rows have weight six. Every row subtracts the six-position trace. -/
def frameNumerator : Matrix (Fin 20) (Pair 12) Gauss := fun r p =>
  let a := measurementAt r false p.val.1
  let b := measurementAt r false p.val.2
  let c := measurementAt r true p.val.1
  let d := measurementAt r true p.val.2
  Gauss.sub (Gauss.times (weightInt r) (minor a b c d))
    (Gauss.times (scale^2) (traceMask 0 p))

def hRaw (w : Dense) := matmul frameNumerator (wedgeW w)

/-- Squared residual over all 560 complex entries of the twenty-row frame
contracted with the proposed twelve-by-eight matrix of kernel coordinates. -/
def measurementRoundCheck (p : Payload) : Bool :=
  checked (scale^3) 34 (hRaw p.w) (gridH p.h20)

noncomputable section

private theorem roundedBra_decoded (r : Fin 20) (s : Bool) (j : Fin 12) :
    roundedBra r s j = atScale scale (measurementAt r s j) := by
  apply Complex.ext <;> simp [roundedBra, atScale, WitnessMatrixBounds.point,scale,S]

private theorem frame_decoded : decoded (scale^2) frameNumerator = roundedFrame := by
  ext r p
  rw [roundedFrame_apply]
  simp only [roundedBra_decoded]
  have hweight : (rowWeight r : ℂ) = (weightInt r : ℂ) := by
    change (↑(if r.val/5 = 0 then (6:ℝ) else 1):ℂ) = (↑(if r.val/5=0 then (6:Nat) else 1):ℂ)
    split_ifs <;> norm_num
  have hmask : WitnessMatrixBounds.point (traceMask 0 p) = traceEntry p := by
    rw [traceEntry_rule]
    by_cases hh : p.val.1.val < 6 ∧ p.val.2.val = p.val.1.val+6 <;>
      simp [traceMask, hh, WitnessMatrixBounds.point, Complex.ext_iff]
  rw [hweight, ← hmask]
  dsimp only [decoded, atScale, frameNumerator, minor]
  change WitnessMatrixBounds.point (Gauss.times _ (_-_) - Gauss.times _ _) / _ = _
  rw [point_sub, point_times, point_sub, point_mul, point_mul, point_times, Nat.cast_pow]
  norm_num only [scale,Nat.cast_ofNat]
  ring

theorem measurementRoundCheck_sound (p : Payload) (h : measurementRoundCheck p = true) :
    ‖roundedFrame * exteriorMatrix (decoded scale (gridW p.w)) - decoded scale (gridH p.h20)‖ ≤
      17/100000000000000 := by
  have hR := checked_operator (s := scale) (by decide) (d := scale^3) (by decide)
    (a := hRaw p.w) (b := gridH p.h20) h
  have hprod : decoded (scale*scale^3) (hRaw p.w) =
      roundedFrame * exteriorMatrix (decoded scale (gridW p.w)) := by
    unfold hRaw
    rw [show scale*scale^3=scale^2*scale^2 by ring, decoded_mul,frame_decoded,decoded_wedge]
  rw [hprod] at hR
  exact hR.trans (by norm_num [scale])

end
end MUBFullBridge.SingleRoundWitness
