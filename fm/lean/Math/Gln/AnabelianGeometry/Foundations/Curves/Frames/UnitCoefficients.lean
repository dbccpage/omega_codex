import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.CoordinateReduction.CoefficientInduction
import Gln.AnabelianGeometry.Foundations.Curves.LeadingCoefficient.Multiplicative
import Gln.AnabelianGeometry.Foundations.Curves.TorsionReduction.Units

noncomputable section

open Classical

namespace PadicSections.G.ThetaVarieties
namespace UnitConstantCoefficient

open PadicSections.B

variable {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] {C : Cv K Ω}

theorem shift (hc : C.HasLaurentCoefficients) {V : C.CurvePlace₂} {t : C.F} (ht : IsUnif V t) (n : ℤ) (h : C.F) :
    C.cf V t n h = C.cf V t 0 (t ^ n * h) := by
  have ht0 : t ≠ 0 := Cv.ne_zero_of_isUnif₁₀ V ht
  rcases n with m | m
  · have := Cv.laurentCoeff_uniformizer_pow_mul₂ hc ht m (m : ℤ) h
    rw [sub_self] at this
    rw [Int.ofNat_eq_natCast, zpow_natCast, this]
  · have := Cv.laurentCoeff_uniformizer_pow_mul₂ hc ht (m + 1) 0 (t ^ (Int.negSucc m) * h)
    rw [← mul_assoc, ← zpow_natCast, ← zpow_add₀ ht0] at this
    have e : (((m + 1 : ℕ) : ℤ) + Int.negSucc m) = 0 := by omega
    rw [e, zpow_zero, one_mul] at this
    rw [← this]
    congr 1

theorem constantCoeff_mul_of_valuation_le_one (hc : C.HasLaurentCoefficients) {V : C.CurvePlace₂} {t : C.F} (ht : IsUnif V t) {x y : C.F}
    (hx : V.1.valuation x ≤ 1) (hy : V.1.valuation y ≤ 1) :
    C.cf V t 0 (x * y) = C.cf V t 0 x * C.cf V t 0 y := by
  have h := LeadingCoefficientMul₂.mul_lead C ht (hc V t ht).1 (hc V t ht).2.1 (hc V t ht).2.2.1
    (f := x) (f' := y) (m := 0) (m' := 0) (by simpa using hx) (by simpa using hy)
  simpa using h

theorem laurent_constantCoeff_one (hc : C.HasLaurentCoefficients) {V : C.CurvePlace₂} {t : C.F} (ht : IsUnif V t) : C.cf V t 0 1 = 1 := by
  have := Cv.laurentCoeff_algebraMap hc ht (1 : Ω) 0
  simpa using this

theorem constantCoeff_pow_of_valuation_le_one (hc : C.HasLaurentCoefficients) {V : C.CurvePlace₂} {t : C.F} (ht : IsUnif V t) {u : C.F}
    (hu : V.1.valuation u ≤ 1) (m : ℕ) : C.cf V t 0 (u ^ m) = C.cf V t 0 u ^ m := by
  induction m with
  | zero => simpa using laurent_constantCoeff_one hc ht
  | succ m ih =>
    rw [pow_succ, constantCoeff_mul_of_valuation_le_one hc ht (by rw [map_pow]; exact pow_le_one' hu m) hu, ih, pow_succ]

theorem constantCoeff_inv_mul_of_valuation_eq_one (hc : C.HasLaurentCoefficients) {V : C.CurvePlace₂} {t : C.F} (ht : IsUnif V t) {u : C.F}
    (hu : V.1.valuation u = 1) : C.cf V t 0 u⁻¹ * C.cf V t 0 u = 1 := by
  have hu0 : u ≠ 0 := by
    intro h; rw [h, map_zero] at hu; exact zero_ne_one hu
  have hi : V.1.valuation u⁻¹ = 1 := by rw [map_inv₀, hu, inv_one]
  rw [← constantCoeff_mul_of_valuation_le_one hc ht hi.le hu.le, inv_mul_cancel₀ hu0, laurent_constantCoeff_one hc ht]

theorem ne0 (hc : C.HasLaurentCoefficients) {V : C.CurvePlace₂} {t : C.F} (ht : IsUnif V t) {u : C.F}
    (hu : V.1.valuation u = 1) : C.cf V t 0 u ≠ 0 := by
  intro h
  have := constantCoeff_inv_mul_of_valuation_eq_one hc ht hu
  rw [h, mul_zero] at this
  exact zero_ne_one this

theorem constantCoeff_zpow_of_valuation_eq_one (hc : C.HasLaurentCoefficients) {V : C.CurvePlace₂} {t : C.F} (ht : IsUnif V t) {u : C.F}
    (hu : V.1.valuation u = 1) (n : ℤ) : C.cf V t 0 (u ^ n) = C.cf V t 0 u ^ n := by
  have hi : V.1.valuation u⁻¹ = 1 := by rw [map_inv₀, hu, inv_one]
  rcases n with m | m
  · simpa using constantCoeff_pow_of_valuation_le_one hc ht hu.le m
  · rw [zpow_negSucc, zpow_negSucc, ← inv_pow, constantCoeff_pow_of_valuation_le_one hc ht hi.le]
    have := constantCoeff_inv_mul_of_valuation_eq_one hc ht hu
    rw [eq_inv_of_mul_eq_one_left this, inv_pow]

end UnitConstantCoefficient
end PadicSections.G.ThetaVarieties
