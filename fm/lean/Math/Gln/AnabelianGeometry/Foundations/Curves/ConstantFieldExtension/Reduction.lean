import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ConstantFieldExtension.ExtensionStatement
import Gln.AnabelianGeometry.Foundations.Curves.ConstantFieldExtension.Pullback
import Gln.AnabelianGeometry.Foundations.Curves.ConstantFieldExtension.Pushforward
import Gln.AnabelianGeometry.Foundations.Curves.ConstantFieldExtension.LinearDisjointness

noncomputable section

open Classical

namespace PadicSections.G.ConstantFieldExtensionReduction

open PadicSections.B PadicSections.G.ThetaVarieties PadicSections.G.Mv PadicSections.G.DivisorPullbackClause PadicSections.G.DivisorPushforwardClause PadicSections.G.LinearDisjointness

theorem ex2_of (hE : FieldMapExtensionStatement.Ext) (hU : CurveMapOnPlacesParts.PlaceBelowExists) : CurveMapExistence := by
  intro p k Ω _ _ _ hp hUm C C₁ hC hC₁ g g₁ Fk Fk₁ _ _ _ _ hFk hFk₁ j e j₁ e₁ hL hL₁ a
  obtain ⟨J, hJu, hJb⟩ := hE k Ω C.F C₁.F Fk Fk₁ j j₁ hL.1 hL₁.1 (gen_top hC hL) (disj hC hL)
    (disj hC₁ hL₁) a
  have hJ : (J : C.F →+* C₁.F).comp j = j₁.comp (a : Fk →+* Fk₁) := (hJu J).2 rfl
  have hJx : ∀ x, J (j x) = j₁ (a x) := fun x => congrArg (fun φ => φ x) hJ
  refine ⟨J, hJu, ?_, fun D D₁ hP => pu_mapDomain hU hFk hFk₁ hL hL₁ a J hJx D D₁ hP,
    fun D₁ D hP => ph_mapDomain hU hC.1 hC₁.1 hFk hFk₁ hL hL₁ a J hJx D₁ D hP,
    fun hb => hJb hb (gen_top hC₁ hL₁)⟩
  intro σ _ f
  have hl : ∀ σ : Ω ≃ₐ[k] Ω, (∀ a : Ω, (C.lift σ).σ (algebraMap Ω C.F a) = algebraMap Ω C.F (σ a)) ∧
      ∀ f ∈ C.F₀, (C.lift σ).σ f = f := hC.2.2.2.2.2.2.1
  have hl₁ : ∀ σ : Ω ≃ₐ[k] Ω,
      (∀ a : Ω, (C₁.lift σ).σ (algebraMap Ω C₁.F a) = algebraMap Ω C₁.F (σ a)) ∧
      ∀ f ∈ C₁.F₀, (C₁.lift σ).σ f = f := hC₁.2.2.2.2.2.2.1
  let J' : C.F →ₐ[Ω] C₁.F :=
    { toRingHom := (C₁.lift σ).σ.symm.toRingHom.comp
        ((J : C.F →+* C₁.F).comp (C.lift σ).σ.toRingHom)
      commutes' := fun c => by
        show (C₁.lift σ).σ.symm (J ((C.lift σ).σ (algebraMap Ω C.F c))) = algebraMap Ω C₁.F c
        rw [(hl σ).1 c, J.commutes, RingEquiv.symm_apply_eq, (hl₁ σ).1 c] }
  have hJ' : J' = J := (hJu J').1 (by
    ext x
    show (C₁.lift σ).σ.symm (J ((C.lift σ).σ (j x))) = j₁ (a x)
    rw [(hl σ).2 _ (in_F0 hC hL x), hJx, RingEquiv.symm_apply_eq,
      (hl₁ σ).2 _ (in_F0 hC₁ hL₁ (a x))])
  have h2 : (C₁.lift σ).σ.symm (J ((C.lift σ).σ f)) = J f :=
    congrArg (fun φ : C.F →ₐ[Ω] C₁.F => φ f) hJ'
  rw [RingEquiv.symm_apply_eq] at h2
  exact h2

end PadicSections.G.ConstantFieldExtensionReduction
