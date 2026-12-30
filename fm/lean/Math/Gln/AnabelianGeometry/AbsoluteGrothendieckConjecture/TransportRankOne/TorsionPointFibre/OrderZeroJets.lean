import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TransportRankOne.TorsionPointFibre.TaylorCoefficientSums
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TransportRankOne.PartStatements

namespace AbsoluteGrothendieck.TransportRankOne.TorsionPointFibre₂
open AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.SenSplittingMarkedGroup.O AbsoluteGrothendieck.GaussPointSenTheory.J AbsoluteGrothendieck.FreeProPHodgeTateWeights.B AbsoluteGrothendieck.L0
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.MultivariableSenOperator.J
  AbsoluteGrothendieck.GaussPointSenTheory.Stmt MvPowerSeries Filter Topology Matrix

noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem taylorCoeffAt_one_zero {g : ℕ} (z : Fin g → ℂ_[p]) : taylorCoeffAt z (1 : MvPowerSeries (Fin g) ℂ_[p]) 0 = 1 := by
  unfold taylorCoeffAt
  rw [tsum_eq_single 0]
  · simp
  · intro J hJ
    simp [MvPowerSeries.coeff_one, hJ]

theorem taylorCoeffAt_C_zero₃ {g : ℕ} (z : Fin g → ℂ_[p]) (a : ℂ_[p]) :
    taylorCoeffAt z (C a : MvPowerSeries (Fin g) ℂ_[p]) 0 = a := by
  have h := taylorCoeffAt_C_mul (z := z) a 1 0
  rw [mul_one, taylorCoeffAt_one_zero, mul_one] at h
  exact h

theorem jetOperator_order_zero {d e R : ℕ} (c : Fin (d + 1) → (padicRationalSpace p (d + 1 + e) →+ ℂ_[p]))
    (th : Fin (d + 1) → padicComplexPowerSeries p (d + 1 + e)) (z : Fin (d + 1 + e) → ℂ_[p])
    (T0 : Matrix (Fin R) (Fin R) (padicComplexPowerSeries p (d + 1 + e))) {r : ℝ} (hr : 0 < r) (hzr : ∀ i, ‖z i‖ ≤ r)
    (hT0 : ∀ i j, T0 i j ∈ tateAlgebraEqualRadius ℂ_[p] (d + 1 + e) r) (y : Fin R × multiIndexDegLe (d + 1 + e) 0 → ℂ_[p])
    (rr : Fin R) :
    jetOperator c th z 0 T0 y (rr, zeroMultiIndex _) = ∑ l, taylorCoeffAt z (T0 rr l) 0 * y (l, zeroMultiIndex _) := by
  have hpoly : jetPolynomial z y = fun l => C (y (l, zeroMultiIndex _)) := by
    funext l
    unfold jetPolynomial
    rw [Fintype.sum_eq_single (zeroMultiIndex _) (fun K hK => absurd (eq_zeroMultiIndex K) hK)]
    simp [shiftedMonomial, zeroMultiIndex]
  have hE : ∀ a : ℂ_[p], senDerivation₂ p d e c th (C a) = 0 := by
    intro a
    unfold senDerivation₂
    simp
  unfold jetOperator jetCoeffsAt
  rw [hpoly]
  simp only [hE, zero_add]
  show taylorCoeffAt z ((T0.mulVec fun l => C (y (l, zeroMultiIndex _))) rr) 0 = _
  rw [Matrix.mulVec, dotProduct, taylorCoeffAt_sum₂ hr hzr _ _
    (fun l => Subring.mul_mem _ (hT0 _ _) (MvPowerSeries.isRestricted_C _ _))]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [mul_comm, taylorCoeffAt_C_mul, mul_comm]

end
end AbsoluteGrothendieck.TransportRankOne.TorsionPointFibre₂
