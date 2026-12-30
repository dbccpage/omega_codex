import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.Curves.Hyperelliptic.Defs
import Gln.AnabelianGeometry.Foundations.Curves.Curves.HyperellipticPlaces.ValuationBasic
import Gln.AnabelianGeometry.Foundations.HyperellipticJacobian.KernelPoints.ValuationCongruences

noncomputable section

open Polynomial

namespace PadicSections
namespace J

universe u

section
variable {K F : Type u} [Field K] [Field F] [Algebra K F] {f : K[X]}

theorem curve_x_ne_zero (C : PadicSections.K.KCurve K F f) : C.x ≠ 0 :=
  fun h => C.tr (h ▸ isAlgebraic_zero)

theorem affineChart_of_secondChart (C : PadicSections.K.KCurve K F f) (g : ℕ) (V : PadicSections.B.HPlace K F) {u w : K}
    (hu : u ≠ 0) (h : C.IsSecondChartPoint g V u w) : C.IsFirstChartPoint V u⁻¹ (w * u⁻¹ ^ (g + 1)) := by
  have h1 : V.1.valuation (C.x - algebraMap K F u⁻¹) < 1 := by
    have := valuation_inv_sub_const_lt_one V hu h.1; rwa [inv_inv] at this
  refine ⟨h1, ?_⟩
  have h2 := valuation_mul_sub_const_lt_one₂ V h.2 (valuation_pow_sub_const_lt_one V h1 (g + 1))
  rwa [div_mul_cancel₀ _ (pow_ne_zero _ (curve_x_ne_zero C))] at h2

theorem secondChart_of_affineChart (C : PadicSections.K.KCurve K F f) (g : ℕ) (V : PadicSections.B.HPlace K F) {a b : K}
    (ha : a ≠ 0) (h : C.IsFirstChartPoint V a b) : C.IsSecondChartPoint g V a⁻¹ (b * a⁻¹ ^ (g + 1)) := by
  refine ⟨valuation_inv_sub_const_lt_one V ha h.1, ?_⟩
  have h2 := valuation_mul_sub_const_lt_one₂ V h.2 (valuation_inv_sub_const_lt_one V (pow_ne_zero (g + 1) ha) (valuation_pow_sub_const_lt_one V h.1 (g + 1)))
  rwa [← div_eq_mul_inv, ← inv_pow] at h2

theorem not_valuation_inv_x_lt_one_of_affineChart (C : PadicSections.K.KCurve K F f) (V : PadicSections.B.HPlace K F) {a b : K}
    (h : C.IsFirstChartPoint V a b) (hx : V.1.valuation C.x⁻¹ < 1) : False := by
  have h1 := PadicSections.K.PlaceChartPoint.mul_lt V hx (PadicSections.K.PlaceChartPoint.le_of_lt_sub V h.1)
  rw [inv_mul_cancel₀ (curve_x_ne_zero C), map_one] at h1
  exact lt_irrefl _ h1

theorem not_secondChart_zero_of_affineChart (C : PadicSections.K.KCurve K F f) (g : ℕ) (V : PadicSections.B.HPlace K F) {a b w : K}
    (h : C.IsFirstChartPoint V a b) (h2 : C.IsSecondChartPoint g V 0 w) : False := by
  have := h2.1; rw [map_zero, sub_zero] at this
  exact not_valuation_inv_x_lt_one_of_affineChart C V h this

end
