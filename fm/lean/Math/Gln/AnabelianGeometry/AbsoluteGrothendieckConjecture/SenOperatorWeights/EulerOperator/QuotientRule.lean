import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorWeights.EulerOperator.Exponentials

namespace AbsoluteGrothendieck.OpenSubgroupModule.GaussPointLeaf
open AbsoluteGrothendieck.T0 MvPowerSeries
noncomputable section
variable {CC : Type} [NontriviallyNormedField CC] {m : ℕ}

theorem toFraction_injective₂ : Function.Injective (ik : PS m CC → LeafSeriesFractionField m CC) := IsFractionRing.injective _ _

theorem toFraction_ne_zero {s : PS m CC} (hs : s ≠ 0) : (ik s : LeafSeriesFractionField m CC) ≠ 0 := by
  rwa [ne_eq, map_eq_zero_iff _ toFraction_injective₂]

theorem exists_ne_zero_mul_eq_of_fractionField (x : LeafSeriesFractionField m CC) : ∃ a s : PS m CC, s ≠ 0 ∧ x * ik s = ik a :=
  ⟨_, _, nonZeroDivisors.coe_ne_zero _, IsLocalization.sec_spec (nonZeroDivisors (PS m CC)) x⟩

theorem fractionEuler_eq_quotient_rule (w : Fin (m + 1) → ℤ) (x : LeafSeriesFractionField m CC) (a s : PS m CC) (hs : s ≠ 0) (hx : x * ik s = ik a) :
    EulerDerivationFractionField w x = (ik (WeightedEulerOperator w a) * ik s - ik a * ik (WeightedEulerOperator w s)) / ik s ^ 2 := by
  have hspec := IsLocalization.sec_spec (nonZeroDivisors (PS m CC)) x
  have hq := nonZeroDivisors.coe_ne_zero (IsLocalization.sec (nonZeroDivisors (PS m CC)) x).2
  unfold EulerDerivationFractionField
  dsimp only
  generalize IsLocalization.sec (nonZeroDivisors (PS m CC)) x = q at hspec hq ⊢
  have e1 : a * (q.2 : PS m CC) = q.1 * s := toFraction_injective₂ (by rw [map_mul, map_mul, ← hx, ← hspec]; ring)
  have e2 := congrArg (WeightedEulerOperator w) e1
  rw [seriesEuler_mul, seriesEuler_mul] at e2
  have h1 := congrArg ik e1
  have h2 := congrArg ik e2
  simp only [map_mul, map_add] at h1 h2
  rw [div_eq_div_iff (pow_ne_zero 2 (toFraction_ne_zero hq)) (pow_ne_zero 2 (toFraction_ne_zero hs))]
  linear_combination (ik s * ik (WeightedEulerOperator w (q.2 : PS m CC)) + ik (q.2 : PS m CC) * ik (WeightedEulerOperator w s)) * h1 -
    ik s * ik (q.2 : PS m CC) * h2

theorem fractionEuler_toFraction (w : Fin (m + 1) → ℤ) (f : PS m CC) : EulerDerivationFractionField w (ik f) = ik (WeightedEulerOperator w f) := by
  rw [fractionEuler_eq_quotient_rule w (ik f) f 1 one_ne_zero (by rw [map_one, mul_one]), seriesEuler_one]
  simp

theorem fractionEuler_add (w : Fin (m + 1) → ℤ) (x y : LeafSeriesFractionField m CC) : EulerDerivationFractionField w (x + y) = EulerDerivationFractionField w x + EulerDerivationFractionField w y := by
  obtain ⟨a, s, hs, hx⟩ := exists_ne_zero_mul_eq_of_fractionField x
  obtain ⟨b, t, ht, hy⟩ := exists_ne_zero_mul_eq_of_fractionField y
  have hS := toFraction_ne_zero hs
  have hT := toFraction_ne_zero ht
  rw [fractionEuler_eq_quotient_rule w x a s hs hx, fractionEuler_eq_quotient_rule w y b t ht hy,
    fractionEuler_eq_quotient_rule w (x + y) (a * t + b * s) (s * t) (mul_ne_zero hs ht)
      (by rw [map_add, map_mul, map_mul, map_mul, ← hx, ← hy]; ring)]
  simp only [seriesEuler_add, seriesEuler_mul, map_add, map_mul]
  field_simp
  ring

theorem fractionEuler_mul (w : Fin (m + 1) → ℤ) (x y : LeafSeriesFractionField m CC) : EulerDerivationFractionField w (x * y) = EulerDerivationFractionField w x * y + x * EulerDerivationFractionField w y := by
  obtain ⟨a, s, hs, hx⟩ := exists_ne_zero_mul_eq_of_fractionField x
  obtain ⟨b, t, ht, hy⟩ := exists_ne_zero_mul_eq_of_fractionField y
  have hS := toFraction_ne_zero hs
  have hT := toFraction_ne_zero ht
  have ex : x = ik a / ik s := by rw [← hx, mul_div_cancel_right₀ _ hS]
  have ey : y = ik b / ik t := by rw [← hy, mul_div_cancel_right₀ _ hT]
  rw [fractionEuler_eq_quotient_rule w x a s hs hx, fractionEuler_eq_quotient_rule w y b t ht hy,
    fractionEuler_eq_quotient_rule w (x * y) (a * b) (s * t) (mul_ne_zero hs ht)
      (by rw [map_mul, map_mul, ← hx, ← hy]; ring)]
  simp only [seriesEuler_mul, map_add, map_mul]
  rw [ex, ey]
  field_simp
  ring

theorem fractionEuler_zero (w : Fin (m + 1) → ℤ) : EulerDerivationFractionField w (0 : LeafSeriesFractionField m CC) = 0 := by
  have := fractionEuler_add w (0 : LeafSeriesFractionField m CC) 0
  rw [add_zero] at this
  linear_combination -this

theorem fractionEuler_neg (w : Fin (m + 1) → ℤ) (x : LeafSeriesFractionField m CC) : EulerDerivationFractionField w (-x) = -EulerDerivationFractionField w x := by
  have := fractionEuler_add w x (-x)
  rw [add_neg_cancel, fractionEuler_zero] at this
  linear_combination -this

theorem fractionEuler_sub (w : Fin (m + 1) → ℤ) (x y : LeafSeriesFractionField m CC) : EulerDerivationFractionField w (x - y) = EulerDerivationFractionField w x - EulerDerivationFractionField w y := by
  rw [sub_eq_add_neg, fractionEuler_add, fractionEuler_neg, ← sub_eq_add_neg]

theorem fractionEuler_sum {ι : Type} (w : Fin (m + 1) → ℤ) (s : Finset ι) (f : ι → LeafSeriesFractionField m CC) :
    EulerDerivationFractionField w (∑ j ∈ s, f j) = ∑ j ∈ s, EulerDerivationFractionField w (f j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using fractionEuler_zero w
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, fractionEuler_add, ih]

theorem fractionEuler_one (w : Fin (m + 1) → ℤ) : EulerDerivationFractionField w (1 : LeafSeriesFractionField m CC) = 0 := by
  rw [← map_one ik, fractionEuler_toFraction, seriesEuler_one, map_zero]

theorem fractionEuler_C_mul (w : Fin (m + 1) → ℤ) (c : CC) (x : LeafSeriesFractionField m CC) :
    EulerDerivationFractionField w (ik (C c) * x) = ik (C c) * EulerDerivationFractionField w x := by
  rw [fractionEuler_mul, fractionEuler_toFraction, seriesEuler_C, map_zero, zero_mul, zero_add]

theorem fractionEuler_inv (w : Fin (m + 1) → ℤ) (x : LeafSeriesFractionField m CC) : EulerDerivationFractionField w x⁻¹ = -EulerDerivationFractionField w x / x ^ 2 := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp [fractionEuler_zero]
  have := fractionEuler_mul w x x⁻¹
  rw [mul_inv_cancel₀ hx, fractionEuler_one] at this
  have hxx : x * x⁻¹ = 1 := mul_inv_cancel₀ hx
  rw [eq_div_iff (pow_ne_zero 2 hx)]
  linear_combination (-x) * this - EulerDerivationFractionField w x * hxx

theorem seriesEuler_X (w : Fin (m + 1) → ℤ) (i : Fin (m + 1)) : WeightedEulerOperator w (X i : PS m CC) = (w i : PS m CC) * X i := by
  classical
  ext I
  rw [coeff_seriesEuler, coeff_X, show ((w i : ℤ) : PS m CC) = C (w i : CC) by simp, coeff_C_mul, coeff_X]
  split_ifs with hI
  · subst hI
    simp [Finsupp.single_apply]
  · simp

theorem fractionEuler_sK (w : Fin (m + 1) → ℤ) (hw : w 0 = 1) : EulerDerivationFractionField w (sK m CC) = sK m CC := by
  rw [sK, fractionEuler_toFraction, seriesEuler_X, hw]
  simp

end
end AbsoluteGrothendieck.OpenSubgroupModule.GaussPointLeaf
