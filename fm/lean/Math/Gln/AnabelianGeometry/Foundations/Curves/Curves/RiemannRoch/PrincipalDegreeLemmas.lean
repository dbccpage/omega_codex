import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.Curves.RiemannRoch.Defs

universe u

namespace PadicSections
namespace K

open B V

private theorem mul_mem_riemannRochSpace_sub_iff {k F : Type u} [Field k] [Field F] [Algebra k F]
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

private theorem finrank_eq_finrank_sub_principal {k F : Type u} [Field k] [Field F] [Algebra k F]
    {f : F} {D : HDiv k F} (hf : f ≠ 0) (hD : IsDivOf k F f D) (A : HDiv k F) :
    Module.finrank k (LSp A) = Module.finrank k (LSp (A - D)) := by
  let m : F →ₗ[k] F := LinearMap.mulLeft k f
  have hm : Function.Injective m := fun x y hxy => mul_left_cancel₀ hf hxy
  have himg : m '' {h | InL A h} = {h | InL (A - D) h} := by
    ext y
    constructor
    · rintro ⟨h, hh, rfl⟩
      exact (mul_mem_riemannRochSpace_sub_iff hD A h).2 hh
    · intro hy
      refine ⟨f⁻¹ * y, (mul_mem_riemannRochSpace_sub_iff hD A _).1 ?_, ?_⟩
      · rw [← mul_assoc, mul_inv_cancel₀ hf, one_mul]; exact hy
      · show f * (f⁻¹ * y) = y
        rw [← mul_assoc, mul_inv_cancel₀ hf, one_mul]
  have hmap : (LSp A).map m = LSp (A - D) := by
    unfold LSp
    rw [Submodule.map_span, himg]
  rw [← hmap]
  exact (Submodule.equivMapOfInjective m hm (LSp A)).finrank_eq

private theorem deg_single_eq_mul_deg₄ {k F : Type u} [Field k] [Field F] [Algebra k F]
    (P : HPlace k F) (n : ℤ) : HDiv.deg (Finsupp.single P n) = n * (P.deg : ℤ) := by
  unfold HDiv.deg
  rw [Finsupp.sum_single_index (by simp)]

theorem principalDivisorDegreeZero_of_riemannRochLargeDegree : CurveBasicProperties.{u} → RiemannRochLargeDegree.{u} → PrincipalDivisorDegreeZero₄.{u} := by
  intro hB hRR k F _ _ _ _ hF D hDP
  obtain ⟨f, hf, hD⟩ := hDP
  obtain ⟨⟨g, hg⟩, -, -, -, hInf, hdeg1, -⟩ := hB k F hF
  have := hInf
  obtain ⟨P⟩ : Nonempty (HPlace k F) := inferInstance
  set n : ℤ := 2 * (g : ℤ) + |HDiv.deg D| with hn
  set E : HDiv k F := Finsupp.single P n with hE
  have dE : HDiv.deg E = n := by
    rw [hE, deg_single_eq_mul_deg₄, hdeg1 P]; simp
  have dED : HDiv.deg (E - D) = HDiv.deg E - HDiv.deg D := (degHom k F).map_sub E D
  have habs := le_abs_self (HDiv.deg D)
  have habs0 := abs_nonneg (HDiv.deg D)
  have h1 := hRR k F hF g hg E (by rw [dE]; omega)
  have h2 := hRR k F hF g hg (E - D) (by rw [dED, dE]; omega)
  rw [← finrank_eq_finrank_sub_principal hf hD E, dED] at h2
  linarith

end K
end PadicSections
