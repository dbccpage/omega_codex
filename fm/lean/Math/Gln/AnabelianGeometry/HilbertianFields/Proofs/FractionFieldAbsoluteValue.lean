import Mathlib
set_option autoImplicit false

namespace HilbertianFields.HilbertianProofs.FractionFieldAbsoluteValue₂

theorem exists_absoluteValue_extension_fractionRing (R K : Type) [CommRing R] [Field K] [Algebra R K] [IsFractionRing R K] (v : AbsoluteValue R ℝ) :
    ∃ w : AbsoluteValue K ℝ, ∀ r, w (algebraMap R K r) = v r := by
  have inj := IsFractionRing.injective R K
  have := inj.isDomain (algebraMap R K)
  choose n d hd e using IsFractionRing.div_surjective (A := R) (K := K)
  have d0 (z) : d z ≠ 0 := nonZeroDivisors.ne_zero (hd z)
  have m0 {b : R} (h : b ≠ 0) : algebraMap R K b ≠ 0 := (map_ne_zero_iff _ inj).2 h
  have key (z : K) (a b : R) (b0 : b ≠ 0) (h : z = algebraMap R K a / algebraMap R K b) : v (n z) / v (d z) = v a / v b := by
    have := (e z).trans h
    rw [div_eq_div_iff (m0 (d0 z)) (m0 b0), ← map_mul, ← map_mul] at this
    rw [div_eq_div_iff (v.ne_zero (d0 z)) (v.ne_zero b0), ← v.map_mul, ← v.map_mul, inj this]
  refine ⟨⟨⟨fun z => v (n z) / v (d z), fun x y => ?_⟩, fun z => div_nonneg (v.nonneg _) (v.nonneg _), fun z => ?_, fun x y => ?_⟩,
    fun r => (key _ r 1 one_ne_zero (by simp)).trans (by simp)⟩
  · rw [key (x * y) (n x * n y) (d x * d y) (mul_ne_zero (d0 x) (d0 y)) (by rw [map_mul, map_mul, mul_div_mul_comm, e, e]),
      v.map_mul, v.map_mul, mul_div_mul_comm]
  · refine (div_eq_zero_iff.trans (or_iff_left (v.ne_zero (d0 z)))).trans (v.eq_zero.trans ⟨fun h => ?_, fun h => ?_⟩)
    · rw [← e z, h, map_zero, zero_div]
    · exact by_contra fun u => div_ne_zero (m0 u) (m0 (d0 z)) ((e z).trans h)
  · show v (n (x + y)) / v (d (x + y)) ≤ v (n x) / v (d x) + v (n y) / v (d y)
    rw [key (x + y) (n x * d y + d x * n y) (d x * d y) (mul_ne_zero (d0 x) (d0 y)) (by
      rw [map_add, map_mul, map_mul, map_mul, ← div_add_div _ _ (m0 (d0 x)) (m0 (d0 y)), e, e]),
      div_add_div _ _ (v.ne_zero (d0 x)) (v.ne_zero (d0 y)), ← v.map_mul, ← v.map_mul, ← v.map_mul]
    exact div_le_div_of_nonneg_right (v.add_le _ _) (v.nonneg _)

end HilbertianFields.HilbertianProofs.FractionFieldAbsoluteValue₂
