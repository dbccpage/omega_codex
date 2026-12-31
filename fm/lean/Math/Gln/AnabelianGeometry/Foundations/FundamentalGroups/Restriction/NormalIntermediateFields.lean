import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.Restriction.Continuity

noncomputable section

namespace PadicSections
namespace G
namespace RestrictionExistence₂

theorem exists_continuous_restriction_of_normal_le {L A : Type} [Field L] [Field A] [Algebra L A]
    (T₀ T₁ : IntermediateField L A) (h : T₀ ≤ T₁) [Normal L T₀] :
    ∃ f : (T₁ ≃ₐ[L] T₁) →* (T₀ ≃ₐ[L] T₀),
      (∀ (si : T₁ ≃ₐ[L] T₁) (y : T₀) (y' : T₁), (y' : A) = (y : A) →
        ((f si y : T₀) : A) = ((si y' : T₁) : A)) ∧ Continuous f ∧
      (Normal L T₁ → Function.Surjective f) := by
  letI : Algebra T₀ T₁ := (IntermediateField.inclusion h).toRingHom.toAlgebra
  have : IsScalarTower L T₀ T₁ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  refine ⟨AlgEquiv.restrictNormalHom T₀, ?_, continuous_restrictNormalHom_krull, fun _ =>
    AlgEquiv.restrictNormalHom_surjective _⟩
  intro si y y' hy
  have hy' : y' = algebraMap T₀ T₁ y := Subtype.ext hy
  subst hy'
  exact congrArg (fun z : T₁ => (z : A)) (AlgEquiv.restrictNormal_commutes si T₀ y)

end RestrictionExistence₂
end G
end PadicSections
