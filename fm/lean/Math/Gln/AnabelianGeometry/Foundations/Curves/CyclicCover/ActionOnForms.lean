import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.PRank.CartierFixedForms
import Gln.AnabelianGeometry.Foundations.Curves.Curves.LogarithmicForms.AutomorphismAction
import Gln.AnabelianGeometry.Foundations.Curves.Curves.LogarithmicForms.BoundedPoles

namespace PadicSections
namespace G
open PadicSections.B PadicSections.O

variable {k F E : Type} [Field k] [Field F] [Algebra k F] [Field E] [Algebra k E] [Algebra F E]
  [IsScalarTower k F E]

theorem BSplitE2_const (σ : E ≃ₐ[F] E) (a : k) : σ (algebraMap k E a) = algebraMap k E a := by
  rw [IsScalarTower.algebraMap_apply k F E, σ.commutes]

def ConstantPreservingAut (σ : E ≃ₐ[F] E) : ConstantPreservingAut₃ k E :=
  ⟨σ.toRingEquiv, fun a => ⟨a, BSplitE2_const σ a⟩, fun a => ⟨a, by
    show σ.symm (algebraMap k E a) = _
    exact BSplitE2_const σ.symm a⟩⟩

theorem BSplitE2_sig (σ : E ≃ₐ[F] E) (x : E) : (ConstantPreservingAut (k := k) σ).σ x = σ x := rfl

noncomputable def BSplitE2_P (σ : E ≃ₐ[F] E) : KaehlerDifferential k E →+ KaehlerDifferential k E :=
  PadicSections.K.formAction (ConstantPreservingAut σ)

theorem BSplitE2_smul (σ : E ≃ₐ[F] E) (e : E) (ω : KaehlerDifferential k E) :
    BSplitE2_P σ (e • ω) = σ e • BSplitE2_P σ ω :=
  PadicSections.K.formAction_smul₂ _ e ω

theorem BSplitE2_ksmul (σ : E ≃ₐ[F] E) (a : k) (ω : KaehlerDifferential k E) :
    BSplitE2_P σ (a • ω) = a • BSplitE2_P σ ω := by
  rw [← algebraMap_smul E a ω, BSplitE2_smul, BSplitE2_const, algebraMap_smul]

theorem BSplitE2_pull (σ : E ≃ₐ[F] E) (η : KaehlerDifferential k F) :
    BSplitE2_P σ (pull E η) = pull E η := by
  have hη : η ∈ Submodule.span F (Set.range (KaehlerDifferential.D k F)) := by
    rw [KaehlerDifferential.span_range_derivation]; trivial
  induction hη using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨f, rfl⟩ := hx
    show BSplitE2_P σ (KaehlerDifferential.map k k F E (KaehlerDifferential.D k F f)) = _
    rw [KaehlerDifferential.map_D]
    show PadicSections.K.formAction _ _ = _
    rw [PadicSections.K.formAction_d, BSplitE2_sig, σ.commutes]
    show _ = KaehlerDifferential.map k k F E (KaehlerDifferential.D k F f)
    rw [KaehlerDifferential.map_D]
  | zero => simp
  | add x y _ _ hx hy => rw [map_add, map_add, hx, hy]
  | smul a x _ hx =>
    rw [LinearMap.map_smul, ← algebraMap_smul E a, BSplitE2_smul, σ.commutes, hx]

theorem BSplitE2_holo (σ : E ≃ₐ[F] E) : ∀ ω ∈ holo k E, BSplitE2_P σ ω ∈ holo k E := by
  intro ω hω
  induction hω using Submodule.span_induction with
  | mem x hx =>
    have := PadicSections.K.FormsBoundedPoles.formIn_push (ConstantPreservingAut (k := k) σ) (BSplitE2_P σ)
      (PadicSections.K.formAction_d _) (PadicSections.K.formAction_smul₂ _) 0 x hx
    rw [map_zero] at this
    exact Submodule.subset_span this
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add x y _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
  | smul a x _ hx => rw [BSplitE2_ksmul]; exact Submodule.smul_mem _ a hx

end G
end PadicSections
