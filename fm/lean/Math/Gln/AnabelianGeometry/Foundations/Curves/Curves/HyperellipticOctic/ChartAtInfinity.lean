import Gln.AnabelianGeometry.Foundations.Curves.Curves.HyperellipticOctic.AffineUniformizer

noncomputable section

open Polynomial IntermediateField

namespace PadicSections
namespace K

universe u

variable {K F : Type u} [Field K] [Field F] [Algebra K F] {f : K[X]}

theorem octic_x_ne_zero (C : KCurve K F f) : C.x ≠ 0 := by
  simpa using x_sub_algebraMap_ne_zero C 0

theorem octic_equation_at_infinity (C : KCurve K F f) (hd : f.natDegree = 8) :
    (C.y / C.x ^ (3 + 1)) ^ 2 = aeval C.x⁻¹ f.reverse := by
  have hx := octic_x_ne_zero C
  let _ : Invertible C.x := invertibleOfNonzero hx
  have h := eval₂_reverse_mul_pow (algebraMap K F) C.x f
  rw [hd] at h
  rw [div_pow, C.eq, aeval_def, aeval_def, ← invOf_eq_inv, ← h,
    div_eq_iff (pow_ne_zero _ (pow_ne_zero _ hx))]
  ring

theorem transcendental_x_inv (C : KCurve K F f) : Transcendental K C.x⁻¹ :=
  fun h => C.tr (IsAlgebraic.inv_iff.1 h)

theorem octic_adjoin_second_chart_eq_top (C : KCurve K F f) :
    adjoin K ({C.x⁻¹, C.y / C.x ^ (3 + 1)} : Set F) = ⊤ := by
  have hx := octic_x_ne_zero C
  rw [eq_top_iff, ← C.gen, adjoin_le_iff]
  have h1 : C.x⁻¹ ∈ adjoin K ({C.x⁻¹, C.y / C.x ^ (3 + 1)} : Set F) :=
    subset_adjoin _ _ (by simp)
  have h2 : C.y / C.x ^ (3 + 1) ∈ adjoin K ({C.x⁻¹, C.y / C.x ^ (3 + 1)} : Set F) :=
    subset_adjoin _ _ (by simp)
  have h3 : C.x ∈ adjoin K ({C.x⁻¹, C.y / C.x ^ (3 + 1)} : Set F) := by
    simpa using inv_mem h1
  intro z hz
  rcases hz with rfl | rfl
  · exact h3
  · have h4 := mul_mem h2 (pow_mem h3 (3 + 1))
    rwa [div_mul_cancel₀ _ (pow_ne_zero _ hx)] at h4

def secondChartCurve (C : KCurve K F f) (hd : f.natDegree = 8) : KCurve K F f.reverse where
  x := C.x⁻¹
  y := C.y / C.x ^ (3 + 1)
  eq := octic_equation_at_infinity C hd
  tr := transcendental_x_inv C
  gen := octic_adjoin_second_chart_eq_top C

theorem at_secondChartCurve_iff (C : KCurve K F f) (hd : f.natDegree = 8) (V : B.HPlace K F) (u w : K) :
    C.IsSecondChartPoint 3 V u w ↔ (secondChartCurve C hd).IsFirstChartPoint V u w := Iff.rfl

theorem secondChart_y_not_mem_adjoin (C : KCurve K F f) (hd : f.natDegree = 8) (hy : C.y ∉ K⟮C.x⟯) :
    (secondChartCurve C hd).y ∉ K⟮(secondChartCurve C hd).x⟯ := by
  intro h
  apply hy
  have hx := octic_x_ne_zero C
  have hle : K⟮C.x⁻¹⟯ ≤ K⟮C.x⟯ := by
    rw [adjoin_simple_le_iff]; exact inv_mem (mem_adjoin_simple_self K C.x)
  have h1 : C.y / C.x ^ (3 + 1) ∈ K⟮C.x⟯ := hle h
  have h2 : C.y = C.y / C.x ^ (3 + 1) * C.x ^ (3 + 1) := by
    rw [div_mul_cancel₀ _ (pow_ne_zero _ hx)]
  rw [h2]
  exact mul_mem h1 (pow_mem (mem_adjoin_simple_self K C.x) _)

theorem eval_zero_reverse_of_monic (hm : f.Monic) : f.reverse.eval 0 = 1 := by
  rw [← coeff_zero_eq_eval_zero, coeff_zero_reverse, hm.leadingCoeff]

end K
end PadicSections

end
