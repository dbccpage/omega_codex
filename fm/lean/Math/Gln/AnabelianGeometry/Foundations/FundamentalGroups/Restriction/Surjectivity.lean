import Mathlib

noncomputable section

namespace PadicSections
namespace G
namespace RestrictionSurjectivity

variable {L A : Type} [Field L] [Field A] [Algebra L A] {T₀ T₁ : IntermediateField L A}

theorem surj_of (h : T₀ ≤ T₁) [Normal L T₁] (f : (T₁ ≃ₐ[L] T₁) →* (T₀ ≃ₐ[L] T₀))
    (hf : ∀ (σ : T₁ ≃ₐ[L] T₁) (y : T₀) (y' : T₁), (y' : A) = (y : A) →
      ((f σ y : T₀) : A) = ((σ y' : T₁) : A)) : Function.Surjective f := by
  intro τ
  letI : Algebra T₀ T₁ := (IntermediateField.inclusion h).toRingHom.toAlgebra
  haveI : IsScalarTower L T₀ T₁ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  refine ⟨τ.liftNormal T₁, ?_⟩
  ext y
  rw [hf _ y (IntermediateField.inclusion h y) rfl]
  exact congrArg Subtype.val (AlgEquiv.liftNormal_commutes τ T₁ y)

end RestrictionSurjectivity
end G
end PadicSections

end
