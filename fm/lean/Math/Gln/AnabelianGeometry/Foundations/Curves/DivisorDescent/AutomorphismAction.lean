import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.UnramifiedCovers.Basic
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.FunctionFields.UniformizerExistence
import Gln.AnabelianGeometry.Foundations.Curves.Curves.PicardTorsionCharZero.ZeroDivisorConstant

noncomputable section

namespace PadicSections
namespace G
namespace DivisorAutomorphismAction

open B V K UnramifiedGaloisCover

variable {k F F' : Type} [Field k] [Field F] [Field F'] [Algebra k F] [Algebra k F']
  [Algebra F F'] [IsScalarTower k F F']

theorem place_push_mul (σ τ : F' ≃ₐ[F] F') (V : HPlace k F') :
    HPlace.push (ConstantPreservingAut₄ (k := k) (σ * τ)) V =
      HPlace.push (ConstantPreservingAut₄ (k := k) σ) (HPlace.push (ConstantPreservingAut₄ (k := k) τ) V) := by
  apply Subtype.ext
  ext x
  simp [HPlace.push, ConstantPreservingAut₄, ValuationSubring.mem_comap]
  rfl

theorem place_push_one (V : HPlace k F') :
    HPlace.push (ConstantPreservingAut₄ (k := k) (1 : F' ≃ₐ[F] F')) V = V := by
  apply Subtype.ext
  ext x
  simp [HPlace.push, ConstantPreservingAut₄, ValuationSubring.mem_comap]
  rfl

theorem div_push_mul (σ τ : F' ≃ₐ[F] F') (D : HDiv k F') :
    HDiv.push (ConstantPreservingAut₄ (σ * τ)) D = HDiv.push (ConstantPreservingAut₄ σ) (HDiv.push (ConstantPreservingAut₄ τ) D) := by
  simp only [HDiv.push, Finsupp.mapDomain.addMonoidHom_apply]
  rw [← Finsupp.mapDomain_comp]
  congr 1

theorem div_push_one (D : HDiv k F') :
    HDiv.push (ConstantPreservingAut₄ (1 : F' ≃ₐ[F] F')) D = D := by
  simp only [HDiv.push, Finsupp.mapDomain.addMonoidHom_apply]
  have : (HPlace.push (ConstantPreservingAut₄ (k := k) (1 : F' ≃ₐ[F] F'))) = id := funext place_push_one
  rw [this, Finsupp.mapDomain_id]

theorem isDivOf_mul {f g : F'} {D E : HDiv k F'} (hf : IsDivOf k F' f D) (hg : IsDivOf k F' g E) :
    IsDivOf k F' (f * g) (D + E) := fun V t ht => by
  rw [map_mul, hf V t ht, hg V t ht, Finsupp.add_apply, zpow_add₀ (Voc_unif_ne_zero V ht)]

theorem isDivOf_inv {f : F'} {D : HDiv k F'} (hf : IsDivOf k F' f D) :
    IsDivOf k F' f⁻¹ (-D) := fun V t ht => by
  rw [map_inv₀, hf V t ht, Finsupp.neg_apply, zpow_neg]

theorem isDivOf_map (σ : F' ≃ₐ[F] F') {f : F'} {D : HDiv k F'} (hf : IsDivOf k F' f D) :
    IsDivOf k F' (σ f) (HDiv.push (ConstantPreservingAut₄ σ) D) := by
  intro W t ht
  obtain ⟨V, rfl⟩ : ∃ V, HPlace.push (ConstantPreservingAut₄ (k := k) σ) V = W :=
    ⟨_, HPlace.push_inv (ConstantPreservingAut₄ σ) W⟩
  rw [HDiv.push_apply, ← map_zpow₀, HPlace.push_eq_iff, map_zpow₀, map_zpow₀]
  have e : (ConstantPreservingAut₄ (k := k) σ).σ.symm (σ f) = f := by
    show σ.symm (σ f) = f
    exact σ.symm_apply_apply f
  rw [e]
  exact hf V _ (IsUnif.of_push (ConstantPreservingAut₄ σ) V ht)

theorem isDivOf_const (a : k) (ha : a ≠ 0) : IsDivOf k F' (algebraMap k F' a) 0 := by
  intro V t _
  have h1 : V.1.valuation (algebraMap k F' a) ≤ 1 := (V.1.valuation_le_one_iff _).2 (V.2.1 a)
  have h2 : V.1.valuation (algebraMap k F' a⁻¹) ≤ 1 := (V.1.valuation_le_one_iff _).2 (V.2.1 _)
  have h3 : V.1.valuation (algebraMap k F' a) * V.1.valuation (algebraMap k F' a⁻¹) = 1 := by
    rw [← map_mul, ← map_mul, mul_inv_cancel₀ ha, map_one, map_one]
  have h4 : V.1.valuation (algebraMap k F' a) = 1 := by
    refine le_antisymm h1 ?_
    calc (1 : _) = V.1.valuation (algebraMap k F' a) * V.1.valuation (algebraMap k F' a⁻¹) := h3.symm
      _ ≤ V.1.valuation (algebraMap k F' a) * 1 := by gcongr
      _ = _ := mul_one _
  rw [h4, Finsupp.zero_apply, zpow_zero]

theorem isDivOf_unique (hF : IsFunField k F') {f : F'} {D E : HDiv k F'}
    (hD : IsDivOf k F' f D) (hE : IsDivOf k F' f E) : D = E := by
  ext V
  obtain ⟨t, ht⟩ := Sec4RUnifB_unif.{0} k F' hF V
  have h := (hD V t ht).symm.trans (hE V t ht)
  have h0 : 0 < V.1.valuation t := zero_lt_iff.2 (Voc_unif_ne_zero V ht)
  exact (zpow_right_strictAnti₀ h0 ht.1).injective h

end DivisorAutomorphismAction
end G
end PadicSections
