import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.PRank.CartierFixedForms
import Gln.AnabelianGeometry.Foundations.Curves.Curves.LogarithmicForms.AutomorphismAction
import Gln.AnabelianGeometry.Foundations.Curves.Curves.LogarithmicForms.BoundedPoles

namespace PadicSections
namespace G
open PadicSections.B PadicSections.O

variable {k F E₁ E : Type} [Field k] [Field F] [Algebra k F] [Field E₁] [Algebra k E₁]
  [Algebra F E₁] [IsScalarTower k F E₁] [Field E] [Algebra k E] [Algebra E₁ E]
  [IsScalarTower k E₁ E]

noncomputable def ConstantKeepingAutOfAlgHom (σ : E →ₐ[k] E) (hs : Function.Surjective σ) : ConstantPreservingAut₃ k E :=
  ⟨RingEquiv.ofBijective σ.toRingHom ⟨σ.toRingHom.injective, hs⟩,
    fun a => ⟨a, σ.commutes a⟩, fun a => ⟨a, by
      apply (RingEquiv.ofBijective σ.toRingHom ⟨σ.toRingHom.injective, hs⟩).injective
      rw [RingEquiv.apply_symm_apply]
      exact (σ.commutes a).symm⟩⟩

theorem constantKeepingAutOfAlgHom_apply (σ : E →ₐ[k] E) (hs : Function.Surjective σ) (x : E) :
    (ConstantKeepingAutOfAlgHom σ hs).σ x = σ x := rfl

noncomputable def FormActionLinearMap (σ : E →ₐ[k] E) (hs : Function.Surjective σ) :
    KaehlerDifferential k E →ₗ[k] KaehlerDifferential k E where
  toFun := PadicSections.K.formAction (ConstantKeepingAutOfAlgHom σ hs)
  map_add' := map_add _
  map_smul' a ω := by
    simp only [RingHom.id_apply]
    rw [← algebraMap_smul E a ω, PadicSections.K.formAction_smul₂, constantKeepingAutOfAlgHom_apply, σ.commutes, algebraMap_smul]

theorem formActionLinearMap_smul (σ : E →ₐ[k] E) (hs : Function.Surjective σ) (e : E)
    (ω : KaehlerDifferential k E) : FormActionLinearMap σ hs (e • ω) = σ e • FormActionLinearMap σ hs ω :=
  PadicSections.K.formAction_smul₂ _ e ω

theorem formActionLinearMap_mem_holo (σ : E →ₐ[k] E) (hs : Function.Surjective σ) :
    ∀ ω ∈ holo k E, FormActionLinearMap σ hs ω ∈ holo k E := by
  intro ω hω
  induction hω using Submodule.span_induction with
  | mem x hx =>
    have := PadicSections.K.FormsBoundedPoles.formIn_push (ConstantKeepingAutOfAlgHom σ hs)
      (PadicSections.K.formAction (ConstantKeepingAutOfAlgHom σ hs))
      (PadicSections.K.formAction_d _) (PadicSections.K.formAction_smul₂ _) 0 x hx
    rw [map_zero] at this
    exact Submodule.subset_span this
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add x y _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
  | smul a x _ hx => rw [LinearMap.map_smul]; exact Submodule.smul_mem _ a hx

theorem formActionLinearMap_pull_pull (σ : E →ₐ[k] E) (hs : Function.Surjective σ)
    (hF : ∀ x : F, σ (algebraMap E₁ E (algebraMap F E₁ x)) = algebraMap E₁ E (algebraMap F E₁ x))
    (η : KaehlerDifferential k F) :
    FormActionLinearMap σ hs (pull E (pull E₁ η)) = pull E (pull E₁ η) := by
  have hη : η ∈ Submodule.span F (Set.range (KaehlerDifferential.D k F)) := by
    rw [KaehlerDifferential.span_range_derivation]; trivial
  induction hη using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨f, rfl⟩ := hx
    have h1 : pull E (pull E₁ (KaehlerDifferential.D k F f)) =
        KaehlerDifferential.D k E (algebraMap E₁ E (algebraMap F E₁ f)) := by
      rw [show pull E₁ (KaehlerDifferential.D k F f) =
          KaehlerDifferential.D k E₁ (algebraMap F E₁ f) from KaehlerDifferential.map_D k k F E₁ f]
      exact KaehlerDifferential.map_D k k E₁ E _
    rw [h1]
    exact (PadicSections.K.formAction_d (ConstantKeepingAutOfAlgHom σ hs) _).trans (congrArg _ (hF f))
  | zero => simp
  | add x y _ _ hx hy => rw [map_add, map_add, map_add, hx, hy]
  | smul a x _ hx =>
    rw [LinearMap.map_smul, ← algebraMap_smul E₁ a (pull E₁ x), LinearMap.map_smul,
      ← algebraMap_smul E (algebraMap F E₁ a), formActionLinearMap_smul, hF, hx]

end G
end PadicSections
