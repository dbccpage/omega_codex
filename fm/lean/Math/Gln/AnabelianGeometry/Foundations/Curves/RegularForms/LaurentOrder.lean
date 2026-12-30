import Mathlib
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.Curves.Defs

namespace PadicSections
namespace G
open PadicSections.B PadicSections.V

variable {k E : Type} [Field k] [Field E] [Algebra k E]

theorem laurent_X_pow_eq_single (n : ℕ) :
    (LaurentSeriesX (k := k)) ^ n = HahnSeries.single (n : ℤ) (1 : k) := by
  unfold LaurentSeriesX
  rw [HahnSeries.single_pow, one_pow, nsmul_eq_mul, mul_one]

theorem valuation_le_pow_iff_coeff_eq_zero {W : HPlace k E} {s : E} {φ : E →ₐ[k] LaurentSeries k}
    (hE : IsLaurentExpansionAt W s φ) (x : E) (n : ℕ) :
    W.1.valuation x ≤ W.1.valuation s ^ n ↔ ∀ j : ℤ, j < n → (φ x).coeff j = 0 := by
  have hs0 : s ≠ 0 := fun h => Voc_unif_ne_zero W hE.1 (by rw [h, map_zero])
  have hsn : s ^ n ≠ 0 := pow_ne_zero _ hs0
  have hvs : W.1.valuation (s ^ n) ≠ 0 := (Valuation.ne_zero_iff _).2 hsn
  have key : W.1.valuation x ≤ W.1.valuation s ^ n ↔ W.1.valuation (x / s ^ n) ≤ 1 := by
    rw [map_div₀, map_pow, div_le_one₀ (zero_lt_iff.2 (by rwa [← map_pow]))]
  rw [key, hE.2.2]
  have hφ : φ x = φ (x / s ^ n) * HahnSeries.single (n : ℤ) (1 : k) := by
    rw [← laurent_X_pow_eq_single, ← hE.2.1, ← map_pow, ← map_mul, div_mul_cancel₀ _ hsn]
  constructor
  · intro h j hj
    rw [hφ, HahnSeries.coeff_mul_single, mul_one]
    exact h _ (by omega)
  · intro h j hj
    have e := HahnSeries.coeff_mul_single (r := (1 : k)) (x := φ (x / s ^ n)) (a := j + n)
      (b := (n : ℤ))
    rw [mul_one, ← hφ, add_sub_cancel_right] at e
    rw [← e]; exact h _ (by omega)

end G
end PadicSections
