import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ThickLeaves.Defs

namespace AbsoluteGrothendieck.OpenSubgroupModule.GaussPointLeaf
open AbsoluteGrothendieck.T0 MvPowerSeries
noncomputable section
variable {CC : Type} [NontriviallyNormedField CC] {m : ℕ}

theorem coeff_expSeries (y : Fin (m + 1) → CC) (I : Fin (m + 1) →₀ ℕ) :
    coeff I (ex y) = ∏ i, y i ^ I i / ((I i).factorial : CC) := rfl

theorem expSeries_zero₂ : ex (0 : Fin (m + 1) → CC) = 1 := by
  ext I
  rw [coeff_expSeries, coeff_one]
  split_ifs with hI
  · subst hI; simp
  · obtain ⟨i, hi⟩ := Finsupp.ne_iff.mp hI
    rw [Finsupp.coe_zero, Pi.zero_apply] at hi
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])

theorem constantCoeff_expSeries₃ (y : Fin (m + 1) → CC) : constantCoeff (ex y) = 1 := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_expSeries]
  simp

theorem coeff_seriesEuler (w : Fin (m + 1) → ℤ) (f : PS m CC) (I : Fin (m + 1) →₀ ℕ) :
    coeff I (WeightedEulerOperator w f) = ((∑ i, w i * (I i : ℤ) : ℤ) : CC) * coeff I f := rfl

theorem seriesEuler_add (w : Fin (m + 1) → ℤ) (f g : PS m CC) : WeightedEulerOperator w (f + g) = WeightedEulerOperator w f + WeightedEulerOperator w g := by
  ext I
  simp only [coeff_seriesEuler, map_add, mul_add]

theorem seriesEuler_zero (w : Fin (m + 1) → ℤ) : WeightedEulerOperator w (0 : PS m CC) = 0 := by
  ext I
  simp [coeff_seriesEuler]

theorem seriesEuler_neg (w : Fin (m + 1) → ℤ) (f : PS m CC) : WeightedEulerOperator w (-f) = -WeightedEulerOperator w f := by
  ext I
  simp [coeff_seriesEuler]

theorem seriesEuler_sub (w : Fin (m + 1) → ℤ) (f g : PS m CC) : WeightedEulerOperator w (f - g) = WeightedEulerOperator w f - WeightedEulerOperator w g := by
  ext I
  simp only [coeff_seriesEuler, map_sub, mul_sub]

theorem seriesEuler_smul (w : Fin (m + 1) → ℤ) (c : CC) (f : PS m CC) : WeightedEulerOperator w (c • f) = c • WeightedEulerOperator w f := by
  ext I
  simp only [coeff_seriesEuler, map_smul, smul_eq_mul]
  ring

theorem seriesEuler_C (w : Fin (m + 1) → ℤ) (c : CC) : WeightedEulerOperator w (C c : PS m CC) = 0 := by
  ext I
  rw [coeff_seriesEuler, coeff_C, map_zero]
  split_ifs with hI
  · subst hI; simp
  · simp

theorem seriesEuler_one (w : Fin (m + 1) → ℤ) : WeightedEulerOperator w (1 : PS m CC) = 0 := by
  simpa using seriesEuler_C (CC := CC) (m := m) w 1

theorem seriesEuler_mul (w : Fin (m + 1) → ℤ) (f g : PS m CC) : WeightedEulerOperator w (f * g) = WeightedEulerOperator w f * g + f * WeightedEulerOperator w g := by
  ext I
  simp only [coeff_seriesEuler, coeff_mul, map_add, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x hx => ?_
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
  rw [← hx]
  simp only [Finsupp.add_apply, Nat.cast_add, mul_add, Finset.sum_add_distrib]
  push_cast
  ring

theorem seriesEuler_C_mul (w : Fin (m + 1) → ℤ) (c : CC) (f : PS m CC) : WeightedEulerOperator w (C c * f) = C c * WeightedEulerOperator w f := by
  rw [seriesEuler_mul, seriesEuler_C, zero_mul, zero_add]

def seriesEulerDerivation (w : Fin (m + 1) → ℤ) : Derivation CC (PS m CC) (PS m CC) where
  toFun := WeightedEulerOperator w
  map_add' := seriesEuler_add w
  map_smul' := seriesEuler_smul w
  map_one_eq_zero' := seriesEuler_one w
  leibniz' f g := by
    show WeightedEulerOperator w (f * g) = f • WeightedEulerOperator w g + g • WeightedEulerOperator w f
    rw [seriesEuler_mul, smul_eq_mul, smul_eq_mul]
    ring

theorem EuD_apply (w : Fin (m + 1) → ℤ) (f : PS m CC) : seriesEulerDerivation w f = WeightedEulerOperator w f := rfl

theorem seriesEuler_sum {ι : Type} (w : Fin (m + 1) → ℤ) (s : Finset ι) (f : ι → PS m CC) :
    WeightedEulerOperator w (∑ j ∈ s, f j) = ∑ j ∈ s, WeightedEulerOperator w (f j) := map_sum (seriesEulerDerivation w) f s

theorem seriesEuler_pow_succ (w : Fin (m + 1) → ℤ) (f : PS m CC) (n : ℕ) :
    WeightedEulerOperator w (f ^ (n + 1)) = ((n + 1 : ℕ) : PS m CC) * f ^ n * WeightedEulerOperator w f := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, seriesEuler_mul, ih]
    push_cast
    ring

end
end AbsoluteGrothendieck.OpenSubgroupModule.GaussPointLeaf
