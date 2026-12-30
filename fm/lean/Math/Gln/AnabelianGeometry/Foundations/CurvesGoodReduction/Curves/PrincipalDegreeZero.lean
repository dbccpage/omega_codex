import Mathlib
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.CurveStatements.BasicProperties

universe u

namespace PadicSections
namespace V

open B

private theorem inL_sub_mul_iff_of_isDivOf₂ {k F : Type u} [Field k] [Field F] [Algebra k F]
    {f : F} {D : HDiv k F} (hD : IsDivOf k F f D) (A : HDiv k F) (h : F) :
    InL (A - D) (f * h) ↔ InL A h := by
  have key : ∀ (V : HPlace k F) (t : F), IsUnif V t →
      (V.1.valuation (f * h) ≤ V.1.valuation t ^ (-((A - D) V)) ↔
        V.1.valuation h ≤ V.1.valuation t ^ (-(A V))) := by
    intro V t ht
    have ht0 : V.1.valuation t ≠ 0 := Voc_unif_ne_zero V ht
    have e : V.1.valuation t ^ (-((A - D) V)) =
        V.1.valuation t ^ D V * V.1.valuation t ^ (-(A V)) := by
      rw [← zpow_add₀ ht0, Finsupp.sub_apply]; congr 1; ring
    rw [map_mul, hD V t ht, e]
    exact mul_le_mul_iff_right₀ (pos_iff_ne_zero.2 (zpow_ne_zero _ ht0))
  exact ⟨fun H V t ht => (key V t ht).1 (H V t ht), fun H V t ht => (key V t ht).2 (H V t ht)⟩

private theorem finrank_riemannRochSpace_sub_principal {k F : Type u} [Field k] [Field F] [Algebra k F]
    {f : F} {D : HDiv k F} (hf : f ≠ 0) (hD : IsDivOf k F f D) (A : HDiv k F) :
    Module.finrank k (LSp A) = Module.finrank k (LSp (A - D)) := by
  let m : F →ₗ[k] F := LinearMap.mulLeft k f
  have hm : Function.Injective m := fun x y hxy => mul_left_cancel₀ hf hxy
  have himg : m '' {h | InL A h} = {h | InL (A - D) h} := by
    ext y
    constructor
    · rintro ⟨h, hh, rfl⟩
      exact (inL_sub_mul_iff_of_isDivOf₂ hD A h).2 hh
    · intro hy
      refine ⟨f⁻¹ * y, (inL_sub_mul_iff_of_isDivOf₂ hD A _).1 ?_, ?_⟩
      · rw [← mul_assoc, mul_inv_cancel₀ hf, one_mul]; exact hy
      · show f * (f⁻¹ * y) = y
        rw [← mul_assoc, mul_inv_cancel₀ hf, one_mul]
  have hmap : (LSp A).map m = LSp (A - D) := by
    unfold LSp
    rw [Submodule.map_span, himg]
  rw [← hmap]
  exact (Submodule.equivMapOfInjective m hm (LSp A)).finrank_eq

theorem principalDegreeZeroOfBaseFacts_holds : PrincipalDegreeZeroOfBaseFacts.{u} := by
  intro hB hRR k F _ _ _ _ hF D hDP
  obtain ⟨f, hf, hD⟩ := hDP
  obtain ⟨g, hg⟩ := (hB k F hF).1
  obtain ⟨K, hK⟩ := hRR k F hF g hg
  have h0 := hK 0
  have h1 := hK (-D)
  have e0 : Module.finrank k (LSp (0 : HDiv k F)) = Module.finrank k (LSp (-D)) := by
    rw [finrank_riemannRochSpace_sub_principal hf hD 0, zero_sub]
  have e1 : Module.finrank k (LSp (K - -D)) = Module.finrank k (LSp K) := by
    rw [finrank_riemannRochSpace_sub_principal hf hD (K - -D), sub_neg_eq_add, add_sub_cancel_right]
  have d0 : HDiv.deg (0 : HDiv k F) = 0 := (degHom k F).map_zero
  have dn : HDiv.deg (-D) = -HDiv.deg D := (degHom k F).map_neg D
  rw [e1, dn] at h1
  rw [e0, d0, sub_zero] at h0
  linarith

theorem principal_degree_zero_of_riemannRoch : PrincipalDegreeZeroOfBaseFacts.{0} := principalDegreeZeroOfBaseFacts_holds

end V
end PadicSections
