import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorWeights.EulerOperator.Twists
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussPointSenTheory.LeafPullback.ChainRule

namespace AbsoluteGrothendieck.OpenSubgroupModule.GaussPointLeaf
open AbsoluteGrothendieck.T0 MvPowerSeries
noncomputable section
variable {CC : Type} [NontriviallyNormedField CC] {m : ℕ}

theorem pderiv_ex [CharZero CC] (y : Fin (m + 1) → CC) (k : Fin (m + 1)) :
    pderiv (R := CC) k (ex y) = C (y k) * ex y := by
  classical
  ext n
  rw [coeff_pderiv, coeff_C_mul, coeff_expSeries, coeff_expSeries, Fin.prod_univ_succAbove _ k,
    Fin.prod_univ_succAbove (fun i => y i ^ n i / ((n i).factorial : CC)) k]
  simp only [Finsupp.add_apply, Finsupp.single_eq_same, Nat.factorial_succ, pow_succ,
    Finsupp.single_eq_of_ne (Fin.succAbove_ne k _), add_zero]
  push_cast
  have h1 : ((n k).factorial : CC) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have h2 : ((n k : CC) + 1) ≠ 0 := Nat.cast_add_one_ne_zero _
  field_simp

theorem eq_expSeries_of_pderiv_eq [CharZero CC] {F : PS m CC} (y : Fin (m + 1) → CC) (h0 : constantCoeff F = 1)
    (hd : ∀ k, pderiv (R := CC) k F = C (y k) * F) : F = ex y := by
  have hG : F * ex (-y) = 1 := by
    rw [← sub_eq_zero]
    refine AbsoluteGrothendieck.GaussPointSenTheory.LeafPullback₃.eq_zero_of_pderiv ?_ fun k => ?_
    · rw [map_sub, map_mul, h0, constantCoeff_expSeries₃, map_one]
      ring
    · rw [map_sub, Derivation.leibniz, pderiv_ex, hd, Derivation.map_one_eq_zero, smul_eq_mul,
        smul_eq_mul, Pi.neg_apply, map_neg]
      ring
  calc F = F * (ex (-y) * ex y) := by rw [expSeries_neg_mul_self, mul_one]
    _ = ex y := by rw [← mul_assoc, hG, one_mul]

theorem eq_of_pderiv [CharZero CC] {F G : PS m CC} (h0 : constantCoeff F = constantCoeff G)
    (hd : ∀ k, pderiv (R := CC) k F = pderiv (R := CC) k G) : F = G := by
  rw [← sub_eq_zero]
  exact AbsoluteGrothendieck.GaussPointSenTheory.LeafPullback₃.eq_zero_of_pderiv (by rw [map_sub, h0, sub_self]) fun k => by
    rw [map_sub, hd, sub_self]

theorem mvPowerSeries_pderiv_map₃ {K L : Type} [CommRing K] [CommRing L] (φ : K →+* L) {g : ℕ} (i : Fin g)
    (f : MvPowerSeries (Fin g) K) : pderiv (R := L) i (map φ f) = map φ (pderiv (R := K) i f) := by
  ext n
  simp [coeff_pderiv, coeff_map, map_mul, map_add, map_natCast]

theorem euler_eq_sum_pderiv (w : Fin (m + 1) → ℤ) (f : PS m CC) :
    WeightedEulerOperator w f = ∑ k, C (w k : CC) * X k * pderiv (R := CC) k f := by
  classical
  ext I
  rw [coeff_seriesEuler, map_sum]
  push_cast
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hX : (X k : PS m CC) = monomial (Finsupp.single k 1) 1 := rfl
  rw [show C (w k : CC) * X k * pderiv (R := CC) k f = C (w k : CC) * (X k * pderiv (R := CC) k f) by ring, coeff_C_mul, hX,
    coeff_monomial_mul]
  split_ifs with hle
  · have hk : 1 ≤ I k := by simpa using (Finsupp.single_le_iff.mp hle)
    rw [coeff_pderiv, tsub_add_cancel_of_le hle, Finsupp.tsub_apply, Finsupp.single_eq_same, Nat.cast_sub hk]
    push_cast
    ring
  · have hk : I k = 0 := by
      by_contra hne
      exact hle (Finsupp.single_le_iff.mpr (by omega))
    rw [hk]
    simp

theorem pderiv_linearForm₂ (y : Fin (m + 1) → CC) (k : Fin (m + 1)) :
    pderiv (R := CC) k (∑ i, C (y i) * X i : PS m CC) = C (y k) := by
  rw [map_sum, Finset.sum_eq_single k]
  · rw [Derivation.leibniz, pderiv_C, smul_zero, add_zero, pderiv_X_self, smul_eq_mul, mul_one]
  · intro b _ hb
    rw [Derivation.leibniz, pderiv_C, smul_zero, add_zero, pderiv_X_of_ne hb, smul_zero]
  · simp

theorem euler_exponential [CharZero CC] (w : Fin (m + 1) → ℤ) (y : Fin (m + 1) → CC) :
    WeightedEulerOperator w (ex y) = (∑ i, C ((w i : CC) * y i) * X i) * ex y := by
  rw [euler_eq_sum_pderiv, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [pderiv_ex, map_mul]
  ring

theorem eq_zero_of_expSeries_eq_one [CharZero CC] {y : Fin (m + 1) → CC} (hy : ex y = 1) : y = 0 := by
  funext k
  have := pderiv_ex y k
  rw [hy, Derivation.map_one_eq_zero, mul_one] at this
  simpa using congrArg constantCoeff this.symm

theorem twist_expSeries [CharZero CC] (γ : CC →+* CC) (u y : Fin (m + 1) → CC) :
    tw γ u (ex y) = ex fun i => u i * γ (y i) := by
  ext I
  simp only [coeff_seriesTwist, coeff_expSeries, map_prod, map_div₀, map_pow, map_natCast, ← Finset.prod_mul_distrib,
    mul_pow, mul_div_assoc]

end
end AbsoluteGrothendieck.OpenSubgroupModule.GaussPointLeaf
