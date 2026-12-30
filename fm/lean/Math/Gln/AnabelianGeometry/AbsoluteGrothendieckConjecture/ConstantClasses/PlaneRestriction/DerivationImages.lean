import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ConstantClasses.PlaneRestriction.Logarithm

namespace AbsoluteGrothendieck.ConstantClassPlane.Onp
open AbsoluteGrothendieck.L0 AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.GaussPointSenTheory.SenOperator AbsoluteGrothendieck.SenSplittingMarkedGroup.O AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.W71.Sn MvPowerSeries
noncomputable section

variable {p : ℕ} [Fact p.Prime] {d e : ℕ}
variable {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K] [CharZero K] [IsAlgClosed K]
variable {act : OpenInertiaAction p (d + 1 + e)} {c : Fin (d + 1) → (padicRationalSpace p (d + 1 + e) →+ ℂ_[p])}
  {up : Fin e → (padicRationalSpace p (d + 1 + e) →+ ℂ_[p])} (io : ℂ_[p] →+* K) {bb cc : Fin (d + 1 + e) → K}
  {t : Fin (d + 1) → K} {t' : Fin e → K}

theorem op_J_th (hHT : openActionHodgeTateData p d e act c up) (hb : ∀ i, bb i = ∑ j, t j * io (c j (Pi.single i 1)))
    (hc : ∀ i, cc i = ∑ l, t' l * io (up l (Pi.single i 1)))
    {th0 : Fin (d + 1) → padicComplexPowerSeries p (d + 1 + e)} {u : Fin e → padicComplexPowerSeries p (d + 1 + e)}
    (hL : isLogHodgeTateDecomposition p d e c up th0 u) (j : Fin (d + 1)) : opJ io bb cc (th0 j) = C (t j) * X 0 := by
  have hNM : ∀ k, ∑ i, io (linearFormMatrixInv c up (Fin.castAdd e j) i) * io (linearFormMatrix c up i k) =
      if Fin.castAdd e j = k then 1 else 0 := by
    intro k
    have := congrArg (fun A => io (A (Fin.castAdd e j) k)) (linearFormMatrixInv_mul_linearFormMatrix hHT)
    simp only [Matrix.mul_apply, map_sum, map_mul, Matrix.one_apply] at this
    rw [this]
    split_ifs <;> simp
  have k1 : ∑ i, io (linearFormMatrixInv c up (Fin.castAdd e j) i) * bb i = t j := by
    have : ∀ j', ∑ i, io (linearFormMatrixInv c up (Fin.castAdd e j) i) * (t j' * io (c j' (Pi.single i 1))) =
        if j = j' then t j' else 0 := by
      intro j'
      have h1 := hNM (Fin.castAdd e j')
      simp only [linearFormMatrix_left, (Fin.castAdd_injective _ _).eq_iff] at h1
      rw [Finset.sum_congr rfl fun i _ => mul_left_comm _ _ _, ← Finset.mul_sum, h1]
      split_ifs <;> simp
    simp only [hb, Finset.mul_sum]
    rw [Finset.sum_comm]
    simp [this]
  have k2 : ∑ i, io (linearFormMatrixInv c up (Fin.castAdd e j) i) * cc i = 0 := by
    simp only [hc, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun l _ => ?_
    have h1 := hNM (Fin.natAdd (d + 1) l)
    rw [if_neg (fun hh => by
      have := congrArg Fin.val hh
      simp at this
      omega)] at h1
    simp only [linearFormMatrix_right] at h1
    rw [Finset.sum_congr rfl fun i _ => mul_left_comm _ _ _, ← Finset.mul_sum, h1, mul_zero]
  rw [th_eq_logCoordinate_castAdd₂ hHT hL, invMatrixLogCoordinate, map_sum]
  simp only [map_mul, op_J_C, op_J_log, opL, mul_add, ← mul_assoc, Finset.sum_add_distrib, ← Finset.sum_mul]
  simp only [← map_mul]
  rw [← map_sum, ← map_sum, k1, k2, map_zero, zero_mul, add_zero]

theorem op_J_E (hHT : openActionHodgeTateData p d e act c up) (hb : ∀ i, bb i = ∑ j, t j * io (c j (Pi.single i 1)))
    (hc : ∀ i, cc i = ∑ l, t' l * io (up l (Pi.single i 1)))
    {th0 : Fin (d + 1) → padicComplexPowerSeries p (d + 1 + e)} {u : Fin e → padicComplexPowerSeries p (d + 1 + e)}
    (hL : isLogHodgeTateDecomposition p d e c up th0 u) (f : padicComplexPowerSeries p (d + 1 + e)) :
    opJ io bb cc (senDerivation₂ p d e c th0 f) = X 0 * pderiv (R := K) 0 (opJ io bb cc f) := by
  rw [op_J_d0, senDerivation₂, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [map_mul, map_add, map_one, map_sum, op_J_X, op_J_C, op_J_th io hHT hb hc hL]
  have hs : ∑ x, (C (io (c x (Pi.single i 1))) : MvPowerSeries (Fin 2) K) * (C (t x) * X 0) = X 0 * C (bb i) := by
    rw [hb i, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_mul]
    ring
  rw [hs]
  ring

end
end AbsoluteGrothendieck.ConstantClassPlane.Onp
