import MUBFullBridge.CubicResidualSound
import MUBFullBridge.MatrixEvidenceCell

/-! One exact cubic at the first deposited midpoint detects a one-unit change
in the real part of the multiplier. The control recomputes the coefficient of z₇³, using all seventy summands of its multiplier product. -/
namespace MUBFullBridge.CubicResidualControl

open CompactCover MatrixEvidence PhysicalCubicWitness CubicResidualSound

set_option maxRecDepth 20000
set_option maxHeartbeats 100000000

/-- Increase only the real part of L[7,69] by one, at its fixed-point scale. -/
def perturb (p : Payload) : Payload :=
  { p with l := Dense.fromRows p.l.rows p.l.cols (p.l.data.modify 7 (fun row =>
    row.modify 69 (fun z => Gauss.add z (scale,0)))) }

/-- Gaussian numerator of the z₇³ coefficient at denominator S³. -/
def diagonal (p : Payload) : Gauss :=
  let t := p.t.get 0 7
  let d := Gauss.sum p.l.cols fun r => Gauss.mul (p.l.get 7 r) (p.q.get r (symPairIndex 7 7))
  Gauss.sub (Gauss.mul (Gauss.mul t t) t) (Gauss.times scale d)

private theorem diagonal_eq (p : Payload) (hi : 7 < p.l.rows) (hj : symPairIndex 7 7 < p.q.cols) :
    rawResidual p (7,7,7) = diagonal p := by
  simp only [rawResidual,residualCoeff,Dense.product,beq_self_eq_true,if_true,
    Dense.get_table _ hi hj,diagonal]
  congr 1
  ext <;> simp [Gauss.times]

/-- The positive and damaged z₇³ coefficients have exact ceiling costs 9 and
100000000000007 in units of 1/S. -/
theorem first_diagonal_costs :
    sqrtCeilAt (diagonal firstPayload).sq (scale^2) 9 = true ∧
    sqrtCeilAt (diagonal (perturb firstPayload)).sq (scale^2) 100000000000007 = true := by
  decide +kernel

/-- The damaged coefficient alone exceeds the entire row budget. -/
theorem first_rejects_multiplier_damage :
    (perturb firstPayload).residualCheck firstRow = false := by
  apply Bool.eq_false_iff.mpr
  intro h
  let c : Mon3 12 := ⟨(7,7,7),le_rfl,le_rfl⟩
  have hc := one_coeff_bound _ _ h c
  change Gauss.sq (rawResidual (perturb firstPayload) (7,7,7)) ≤ _ at hc
  rw [diagonal_eq _ (by decide +kernel) (by decide +kernel)] at hc
  have cost := (of_decide_eq_true first_diagonal_costs.2).2.2
  exact (by decide +kernel : ¬(100000000000007 = 0 ∨
      (scale^2*(100000000000007-1))^2 < (scale^2*firstRow.remE)^2)) (cost.imp_right (·.trans_le hc))

#print axioms first_diagonal_costs
#print axioms first_rejects_multiplier_damage

end MUBFullBridge.CubicResidualControl
