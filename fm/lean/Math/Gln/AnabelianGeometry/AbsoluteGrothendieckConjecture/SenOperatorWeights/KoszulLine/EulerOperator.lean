import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorWeights.EulerOperator.Exponentials

namespace AbsoluteGrothendieck.OpenSubgroupModule.KoszulLine
open AbsoluteGrothendieck.T0 AbsoluteGrothendieck.OpenSubgroupModule.GaussPointLeaf MvPowerSeries
noncomputable section
variable {CC : Type} [NontriviallyNormedField CC] {m : ℕ}

theorem toFractionField_injective : Function.Injective (ik : PS m CC →+* LeafSeriesFractionField m CC) :=
  IsFractionRing.injective (PS m CC) (LeafSeriesFractionField m CC)

theorem toFractionField_ne_zero {b : PS m CC} (hb : b ≠ 0) : (ik b : LeafSeriesFractionField m CC) ≠ 0 := fun h =>
  hb (toFractionField_injective (by rw [h, map_zero]))

theorem fractionEuler_div₂ (w : Fin (m + 1) → ℤ) (a b : PS m CC) (hb : b ≠ 0) :
    EulerDerivationFractionField w (ik a / ik b) = (ik (WeightedEulerOperator w a) * ik b - ik a * ik (WeightedEulerOperator w b)) / ik b ^ 2 := by
  have hs := IsLocalization.sec_spec (nonZeroDivisors (PS m CC)) (ik a / ik b : LeafSeriesFractionField m CC)
  unfold EulerDerivationFractionField
  generalize IsLocalization.sec (nonZeroDivisors (PS m CC)) (ik a / ik b : LeafSeriesFractionField m CC) = q at hs ⊢
  have hq2 : (q.2 : PS m CC) ≠ 0 := nonZeroDivisors.ne_zero q.2.2
  have hb' := toFractionField_ne_zero hb
  have hq' := toFractionField_ne_zero hq2
  have h1 : (ik a : LeafSeriesFractionField m CC) * ik (q.2 : PS m CC) = ik q.1 * ik b := by
    rw [div_mul_eq_mul_div, div_eq_iff hb'] at hs
    exact hs
  have h1p : a * (q.2 : PS m CC) = q.1 * b := toFractionField_injective (by rw [map_mul, map_mul]; exact h1)
  have h2 := congrArg (fun x => (ik (WeightedEulerOperator w x) : LeafSeriesFractionField m CC)) h1p
  simp only [seriesEuler_mul, map_add, map_mul] at h2
  rw [div_eq_div_iff (pow_ne_zero 2 hq') (pow_ne_zero 2 hb')]
  linear_combination (-(ik b * ik (q.2 : PS m CC))) * h2 +
    (ik (WeightedEulerOperator w (q.2 : PS m CC)) * ik b + ik (WeightedEulerOperator w b) * ik (q.2 : PS m CC)) * h1

theorem fractionEuler_toFractionField (w : Fin (m + 1) → ℤ) (f : PS m CC) : EulerDerivationFractionField w (ik f : LeafSeriesFractionField m CC) = ik (WeightedEulerOperator w f) := by
  have h := fractionEuler_div₂ w f 1 one_ne_zero
  rw [map_one, div_one, seriesEuler_one, map_zero] at h
  rw [h]; ring

theorem fractionEuler_zero₂ (w : Fin (m + 1) → ℤ) : EulerDerivationFractionField w (0 : LeafSeriesFractionField m CC) = 0 := by
  simpa [seriesEuler_zero] using fractionEuler_toFractionField (CC := CC) w 0

theorem fractionEuler_C₂ (w : Fin (m + 1) → ℤ) (c : CC) : EulerDerivationFractionField w (ik (C c : PS m CC) : LeafSeriesFractionField m CC) = 0 := by
  rw [fractionEuler_toFractionField, seriesEuler_C, map_zero]

theorem k1_frac (x : LeafSeriesFractionField m CC) : ∃ a b : PS m CC, b ≠ 0 ∧ x = ik a / ik b := by
  obtain ⟨a, b, hb, h⟩ := IsFractionRing.div_surjective (A := PS m CC) x
  exact ⟨a, b, nonZeroDivisors.ne_zero hb, h.symm⟩

theorem fractionEuler_add₂ (w : Fin (m + 1) → ℤ) (x y : LeafSeriesFractionField m CC) : EulerDerivationFractionField w (x + y) = EulerDerivationFractionField w x + EulerDerivationFractionField w y := by
  obtain ⟨a, b, hb, rfl⟩ := k1_frac x
  obtain ⟨c, e, he, rfl⟩ := k1_frac y
  have hb' := toFractionField_ne_zero hb; have he' := toFractionField_ne_zero he
  have hbe : b * e ≠ 0 := mul_ne_zero hb he
  have : (ik a / ik b + ik c / ik e : LeafSeriesFractionField m CC) = ik (a * e + c * b) / ik (b * e) := by
    rw [map_add, map_mul, map_mul, map_mul]; field_simp
  rw [this, fractionEuler_div₂ w _ _ hbe, fractionEuler_div₂ w _ _ hb, fractionEuler_div₂ w _ _ he]
  simp only [seriesEuler_mul, seriesEuler_add, map_add, map_mul]
  field_simp
  ring

theorem fractionEuler_mul₂ (w : Fin (m + 1) → ℤ) (x y : LeafSeriesFractionField m CC) : EulerDerivationFractionField w (x * y) = EulerDerivationFractionField w x * y + x * EulerDerivationFractionField w y := by
  obtain ⟨a, b, hb, rfl⟩ := k1_frac x
  obtain ⟨c, e, he, rfl⟩ := k1_frac y
  have hb' := toFractionField_ne_zero hb; have he' := toFractionField_ne_zero he
  have hbe : b * e ≠ 0 := mul_ne_zero hb he
  have : (ik a / ik b * (ik c / ik e) : LeafSeriesFractionField m CC) = ik (a * c) / ik (b * e) := by
    rw [map_mul, map_mul]; field_simp
  rw [this, fractionEuler_div₂ w _ _ hbe, fractionEuler_div₂ w _ _ hb, fractionEuler_div₂ w _ _ he]
  simp only [seriesEuler_mul, map_add, map_mul]
  field_simp
  ring

theorem fractionEuler_neg₂ (w : Fin (m + 1) → ℤ) (x : LeafSeriesFractionField m CC) : EulerDerivationFractionField w (-x) = -EulerDerivationFractionField w x := by
  have h := fractionEuler_add₂ w x (-x)
  rw [add_neg_cancel, fractionEuler_zero₂] at h
  linear_combination -h

theorem fractionEuler_sub₂ (w : Fin (m + 1) → ℤ) (x y : LeafSeriesFractionField m CC) : EulerDerivationFractionField w (x - y) = EulerDerivationFractionField w x - EulerDerivationFractionField w y := by
  rw [sub_eq_add_neg, fractionEuler_add₂, fractionEuler_neg₂, sub_eq_add_neg]

theorem fractionEuler_sum₂ {ι : Type} (w : Fin (m + 1) → ℤ) (s : Finset ι) (x : ι → LeafSeriesFractionField m CC) :
    EulerDerivationFractionField w (∑ j ∈ s, x j) = ∑ j ∈ s, EulerDerivationFractionField w (x j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [fractionEuler_zero₂]
  | insert j s hj ih => rw [Finset.sum_insert hj, Finset.sum_insert hj, fractionEuler_add₂, ih]

end
end AbsoluteGrothendieck.OpenSubgroupModule.KoszulLine
