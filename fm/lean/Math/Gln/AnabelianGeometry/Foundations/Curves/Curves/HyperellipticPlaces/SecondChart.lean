import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.Curves.HyperellipticPlaces.ValuationBasic

noncomputable section

open Polynomial

namespace PadicSections
namespace K
namespace PlaceChartPoint

universe u

variable {K F : Type u} [Field K] [Field F] [Algebra K F]

theorem x_ne {f : K[X]} (C : KCurve K F f) : C.x ≠ 0 := by
  intro h0
  apply C.tr
  exact ⟨X, X_ne_zero, by simp [h0]⟩

theorem inf_key {f : K[X]} (C : KCurve K F f) (g : ℕ) (hdeg : f.natDegree ≤ 2 * g + 2) :
    (C.y / C.x ^ (g + 1)) ^ 2 = aeval C.x⁻¹ (reflect (2 * g + 2) f) := by
  have hx0 := x_ne C
  let _ := invertibleOfNonzero hx0
  have e := eval₂_reflect_mul_pow (algebraMap K F) C.x (2 * g + 2) f hdeg
  rw [invOf_eq_inv] at e
  rw [div_pow, ← pow_mul, show (g + 1) * 2 = 2 * g + 2 by ring, C.eq, aeval_def, aeval_def, ← e,
    mul_div_assoc, div_self (pow_ne_zero _ hx0), mul_one]

theorem inf_sq {f : K[X]} (C : KCurve K F f) (g : ℕ) (hdeg : f.natDegree ≤ 2 * g + 2)
    (V : PadicSections.B.HPlace K F) (ht : V.1.valuation C.x⁻¹ < 1) :
    V.1.valuation ((C.y / C.x ^ (g + 1)) ^ 2 - algebraMap K F (f.coeff (2 * g + 2))) < 1 := by
  rw [inf_key C g hdeg]
  have := aeval_sub V (c := 0) (by rw [map_zero, sub_zero]; exact ht) (reflect (2 * g + 2) f)
  rw [← coeff_zero_eq_eval_zero, coeff_reflect, revAt_zero] at this
  exact this

end PlaceChartPoint
end K
end PadicSections

end
