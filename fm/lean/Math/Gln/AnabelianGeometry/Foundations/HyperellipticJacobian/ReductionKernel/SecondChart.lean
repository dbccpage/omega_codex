import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.Curves.Hyperelliptic.Defs
import Gln.AnabelianGeometry.Foundations.Curves.Curves.HyperellipticPlaces.ValuationBasic
import Gln.AnabelianGeometry.Foundations.HyperellipticJacobian.ReductionKernel.PlaceCoordinates

noncomputable section

open Polynomial

namespace PadicSections
namespace J

universe u

variable {K F : Type u} [Field K] [Field F] [Algebra K F] {f : K[X]}

theorem curve_x_ne_zero₂ (C : PadicSections.K.KCurve K F f) : C.x ≠ 0 := fun h => C.tr (h ▸ isAlgebraic_zero)

theorem secondChart_equation (C : PadicSections.K.KCurve K F f) (g : ℕ) (hf : f.natDegree ≤ 2 * g + 2) :
    (C.y / C.x ^ (g + 1)) ^ 2 = aeval C.x⁻¹ (reflect (2 * g + 2) f) := by
  have hx := curve_x_ne_zero₂ C
  let _ : Invertible C.x := invertibleOfNonzero hx
  have h1 := eval₂_reflect_mul_pow (algebraMap K F) C.x (2 * g + 2) f hf
  rw [invOf_eq_inv] at h1
  have hN : C.x ^ (2 * g + 2) ≠ 0 := pow_ne_zero _ hx
  rw [div_pow, ← pow_mul, C.eq, aeval_def, aeval_def, ← h1]
  rw [show (g + 1) * 2 = 2 * g + 2 by ring]
  field_simp

theorem secondChart_coord_ne_zero_of_at (C : PadicSections.K.KCurve K F f) (g : ℕ) (V : PadicSections.B.HPlace K F) {a b u w : K}
    (h1 : C.IsFirstChartPoint V a b) (h2 : C.IsSecondChartPoint g V u w) : u ≠ 0 := by
  rintro rfl
  have hx := curve_x_ne_zero₂ C
  have hle := PadicSections.K.PlaceChartPoint.le_of_lt_sub V h1.1
  have hlt : V.1.valuation C.x⁻¹ < 1 := by simpa using h2.1
  have : V.1.valuation (C.x * C.x⁻¹) < 1 := by
    rw [mul_comm]; exact PadicSections.K.PlaceChartPoint.mul_lt V hlt hle
  rw [mul_inv_cancel₀ hx, map_one] at this
  exact lt_irrefl _ this

theorem at_of_secondChart_of_ne_zero (C : PadicSections.K.KCurve K F f) (g : ℕ) (V : PadicSections.B.HPlace K F) {u w : K}
    (h2 : C.IsSecondChartPoint g V u w) (hu : u ≠ 0) : C.IsFirstChartPoint V u⁻¹ (w * u⁻¹ ^ (g + 1)) := by
  have hx := curve_x_ne_zero₂ C
  have hxi : V.1.valuation C.x⁻¹ = 1 := by
    have e : C.x⁻¹ = algebraMap K F u + (C.x⁻¹ - algebraMap K F u) := by ring
    rw [e]
    exact by rw [Valuation.map_add_eq_of_lt_left _ (by rw [PadicSections.K.PlaceChartPoint.cval V u hu]; exact h2.1), PadicSections.K.PlaceChartPoint.cval V u hu]
  have hxv : V.1.valuation C.x = 1 := by
    have : V.1.valuation C.x * V.1.valuation C.x⁻¹ = 1 := by
      rw [← map_mul, mul_inv_cancel₀ hx, map_one]
    rwa [hxi, mul_one] at this
  have hA : V.1.valuation (C.x - algebraMap K F u⁻¹) < 1 := by
    have e : C.x - algebraMap K F u⁻¹ =
        (algebraMap K F u - C.x⁻¹) * (C.x * algebraMap K F u⁻¹) := by
      rw [map_inv₀]
      have hu' : algebraMap K F u ≠ 0 := by simpa using hu
      field_simp
    rw [e, map_mul, map_mul, hxv, PadicSections.K.PlaceChartPoint.cval V _ (inv_ne_zero hu), mul_one, mul_one,
      Valuation.map_sub_swap]
    exact h2.1
  refine ⟨hA, ?_⟩
  have hp := PadicSections.K.PlaceChartPoint.aeval_sub V hA (X ^ (g + 1))
  simp only [map_pow, aeval_X, eval_pow, eval_X] at hp
  have e : C.y - algebraMap K F (w * u⁻¹ ^ (g + 1)) =
      (C.y / C.x ^ (g + 1) - algebraMap K F w) * C.x ^ (g + 1) +
        algebraMap K F w * (C.x ^ (g + 1) - algebraMap K F u⁻¹ ^ (g + 1)) := by
    rw [map_mul, map_pow]
    field_simp
    ring
  rw [e]
  refine lt_of_le_of_lt (Valuation.map_add _ _ _) (max_lt ?_ ?_)
  · rw [map_mul, map_pow, hxv, one_pow, mul_one]; exact h2.2
  · rw [mul_comm]; exact PadicSections.K.PlaceChartPoint.mul_lt V hp (PadicSections.K.PlaceChartPoint.cle V w)

end J
end PadicSections

end
