import Mathlib
import Gln.AnabelianGeometry.Foundations.Valuations.GaussRing.Scaling

noncomputable section

namespace PadicSections
namespace G
namespace GaussRingResidueMap

open Polynomial

variable {F : Type} [Field F] (u : ValuationSubring F)

theorem rep_zero : Rep u 0 0 1 := ⟨by simp, by simp⟩

theorem mem_or_inv (x : RatFunc F) : (∃ f g, Rep u x f g) ∨ (∃ f g, Rep u x⁻¹ f g) := by
  by_cases hx : x = 0
  · exact Or.inl ⟨0, 1, hx ▸ rep_zero u⟩
  have hb : x.denom ≠ 0 := RatFunc.denom_ne_zero x
  have ha : x.num ≠ 0 := RatFunc.num_ne_zero hx
  have hxab : x * algebraMap (Polynomial F) (RatFunc F) x.denom =
      algebraMap (Polynomial F) (RatFunc F) x.num := by
    have h1 := RatFunc.num_div_denom x
    have h2 : algebraMap (Polynomial F) (RatFunc F) x.denom ≠ 0 :=
      (map_ne_zero_iff _ (RatFunc.algebraMap_injective F)).mpr hb
    nth_rewrite 1 [← h1]
    exact div_mul_cancel₀ _ h2
  obtain ⟨ca, hca, a0, hpa, ha0⟩ := lift_norm u _ ha
  obtain ⟨cb, hcb, b0, hpb, hb0⟩ := lift_norm u _ hb
  have ea := iA_eq_mul_of_map_eq_C_mul u ha0
  have eb := iA_eq_mul_of_map_eq_C_mul u hb0
  set A := algebraMap (Polynomial F) (RatFunc F) x.num
  set B := algebraMap (Polynomial F) (RatFunc F) x.denom
  have hαa : algebraMap F (RatFunc F) ca ≠ 0 := (map_ne_zero_iff _ (algebraMap F (RatFunc F)).injective).mpr hca
  have hαb : algebraMap F (RatFunc F) cb ≠ 0 := (map_ne_zero_iff _ (algebraMap F (RatFunc F)).injective).mpr hcb
  rcases u.mem_or_inv_mem (cb * ca⁻¹) with hr | hr
  · refine Or.inl ⟨C ⟨_, hr⟩ * a0, b0, hpb, ?_⟩
    rw [map_mul, iA_C_eq_algebraMap, ea, eb]
    simp only [map_mul, map_inv₀]
    rw [← hxab]
    field_simp
    try ring
  · refine Or.inr ⟨C ⟨_, hr⟩ * b0, a0, hpa, ?_⟩
    rw [map_mul, iA_C_eq_algebraMap, ea, eb]
    simp only [map_mul, map_inv₀, mul_inv_rev, inv_inv]
    rw [← hxab]
    field_simp
    try ring

end GaussRingResidueMap
end G
end PadicSections
