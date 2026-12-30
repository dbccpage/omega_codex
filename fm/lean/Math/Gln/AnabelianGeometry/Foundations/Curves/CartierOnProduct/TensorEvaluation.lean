import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.CartierOnProduct.PowerExpansion
import Gln.AnabelianGeometry.Foundations.Curves.CartierOnProduct.GenericValues
import Gln.AnabelianGeometry.Foundations.Curves.LaurentExpansion.Main
import Gln.AnabelianGeometry.Foundations.Curves.CartierStableForms.Nonvanishing
import Gln.AnabelianGeometry.Foundations.Curves.CartierCompatibility.TensorProduct
import Gln.AnabelianGeometry.Foundations.Statements.CurvesAndJacobians.Part13

noncomputable section

open Classical Finset

open scoped TensorProduct

namespace PadicSections.G

open PadicSections.G.ThetaVarieties PadicSections.G.Mv

theorem isUnif_un_of_isAlgClosed {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] (C : Cv K Ω)
    (hF : B.IsFunField Ω C.F) (hΩ : IsAlgClosed Ω) (V : C.CurvePlace₂) : B.IsUnif V (un C V) := by
  have := hΩ
  obtain ⟨t, ht⟩ := (PadicSections.V.CBaseT_base Ω C.F hF).2.1 V
  have hh : ∃ τ : C.F, B.IsUnif V τ := ⟨t, ht⟩
  unfold un
  rw [dif_pos hh]
  exact Classical.choose_spec hh

theorem ev_tmul_eq_cf_mul_cf (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k]
    [Algebra k Ω] [Algebra K Ω] [IsScalarTower K k Ω] (hp : p.Prime) (hU : IsUniversalDomain p K k Ω)
    (C₁ C₂ : Cv K Ω) (hC₁ : C₁.IsCurveModel) (hC₂ : C₂.IsCurveModel) {T : ThetaVarietyData K Ω} (S : Sf T C₁ C₂)
    (f : C₁.F) (f' : C₂.F) :
    S.ev (f ⊗ₜ[Ω] f') = C₁.cf S.P₁ (un C₁ S.P₁) 0 f * C₂.cf S.P₂ (un C₂ S.P₂) 0 f' := by
  have hl1 := (laurentExpansion_Cf_holds p K k Ω hp hU C₁ hC₁ S.P₁ _ (isUnif_un_of_isAlgClosed C₁ hC₁.1 hU.2.2.1 S.P₁)).2.1 0
  have hl2 := (laurentExpansion_Cf_holds p K k Ω hp hU C₂ hC₂ S.P₂ _ (isUnif_un_of_isAlgClosed C₂ hC₂.1 hU.2.2.1 S.P₂)).2.1 0
  have z1 : C₁.cf S.P₁ (un C₁ S.P₁) 0 0 = 0 := by have := hl1 1 0 0; simpa using this
  have z2 : C₂.cf S.P₂ (un C₂ S.P₂) 0 0 = 0 := by have := hl2 1 0 0; simpa using this
  let B1 : C₁.F →ₗ[Ω] Ω :=
    { toFun := fun f => C₁.cf S.P₁ (un C₁ S.P₁) 0 f
      map_add' := fun f g => by have := hl1 1 f g; simpa using this
      map_smul' := fun b f => by have := hl1 b f 0; simpa [z1] using this }
  let B2 : C₂.F →ₗ[Ω] Ω :=
    { toFun := fun f => C₂.cf S.P₂ (un C₂ S.P₂) 0 f
      map_add' := fun f g => by have := hl2 1 f g; simpa using this
      map_smul' := fun b f => by have := hl2 b f 0; simpa [z2] using this }
  let e : TensorFunctionField C₁ C₂ →ₗ[Ω] Ω := TensorProduct.lift ((LinearMap.mul Ω Ω).compl₁₂ B1 B2)
  have hh : ∃ e : TensorFunctionField C₁ C₂ →ₗ[Ω] Ω, ∀ (f : C₁.F) (f' : C₂.F),
      e (f ⊗ₜ[Ω] f') = C₁.cf S.P₁ (un C₁ S.P₁) 0 f * C₂.cf S.P₂ (un C₂ S.P₂) 0 f' :=
    ⟨e, fun f f' => by simp [e, B1, B2]⟩
  unfold Sf.ev
  rw [dif_pos hh]
  exact Classical.choose_spec hh f f'

end PadicSections.G
