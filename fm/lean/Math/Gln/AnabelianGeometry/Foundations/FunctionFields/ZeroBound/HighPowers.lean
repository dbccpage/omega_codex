import Mathlib
import Gln.AnabelianGeometry.Foundations.FunctionFields.ZeroBound.Statement
import Gln.AnabelianGeometry.Foundations.FinitenessOfRationalPoints.DivisorClasses.DegreeZeroClasses

noncomputable section

namespace PadicSections
namespace H

open B

section
variable {K F : Type} [Field K] [Field F] [Algebra K F]

theorem exists_valuation_lt_valuation_pow (W : HPlace K F)
    (hW : ∃ t : F, IsUnif W t ∧ ∀ g : F, g ≠ 0 → ∃ n : ℤ, W.1.valuation g = W.1.valuation t ^ n)
    {y z : F} (hy : 1 < W.1.valuation y) (hz : 1 < W.1.valuation z) :
    ∃ N : ℕ, ∀ r : ℕ, N ≤ r → W.1.valuation y < W.1.valuation (z ^ r) := by
  obtain ⟨t, ht, hd⟩ := hW
  have ht0 : 0 < W.1.valuation t := zero_lt_iff.2 (Voc_unif_ne_zero W ht)
  have hy0 : y ≠ 0 := fun h => by rw [h, map_zero] at hy; exact not_lt.2 zero_le hy
  have hz0 : z ≠ 0 := fun h => by rw [h, map_zero] at hz; exact not_lt.2 zero_le hz
  obtain ⟨b, hb⟩ := hd y hy0
  obtain ⟨a, ha⟩ := hd z hz0
  have ha0 : a < 0 := by rwa [ha, one_lt_zpow_iff_right_of_lt_one₀ ht0 ht.1] at hz
  refine ⟨(-b).toNat + 1, fun r hr => ?_⟩
  rw [map_pow, ha, hb, ← zpow_natCast, ← zpow_mul, zpow_lt_zpow_iff_right_of_lt_one₀ ht0 ht.1]
  have h1 : (-b : ℤ) < r := by omega
  nlinarith [mul_nonneg (show (0 : ℤ) ≤ -a - 1 by omega) (show (0 : ℤ) ≤ (r : ℤ) by positivity)]

theorem eventually_one_lt_valuation_add_pow (W : HPlace K F)
    (hW : ∃ t : F, IsUnif W t ∧ ∀ g : F, g ≠ 0 → ∃ n : ℤ, W.1.valuation g = W.1.valuation t ^ n)
    {y : F} (hy : 1 < W.1.valuation y) (z : F) :
    ∀ᶠ r in Filter.atTop, 1 < W.1.valuation (y + z ^ r) := by
  by_cases hz : 1 < W.1.valuation z
  · obtain ⟨N, hN⟩ := exists_valuation_lt_valuation_pow W hW hy hz
    filter_upwards [Filter.eventually_ge_atTop N] with r hr
    have h := hN r hr
    rw [Valuation.map_add_eq_of_lt_right _ h]
    exact hy.trans h
  · push Not at hz
    refine Filter.Eventually.of_forall fun r => ?_
    have h : W.1.valuation (z ^ r) < W.1.valuation y := by
      rw [map_pow]; exact lt_of_le_of_lt (pow_le_one₀ zero_le hz) hy
    rw [Valuation.map_add_eq_of_lt_left _ h]
    exact hy

end
end H
end PadicSections
