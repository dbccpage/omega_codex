import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.FixedPlaces.HurwitzDefs

noncomputable section

namespace PadicSections
namespace G

open B

def placesWithUniqueExtension (K F₁ F₂ : Type) [Field K] [Field F₁] [Field F₂] [Algebra K F₁] [Algebra K F₂]
    [Algebra F₁ F₂] : Set (HPlace K F₁) :=
  {x | {Q : HPlace K F₂ | Q.1.comap (algebraMap F₁ F₂) = x.1}.ncard = 1}

theorem fixedField_zpowers_le_fixedField_zpowers_pow {F E : Type} [Field F] [Field E] [Algebra F E] (σ : E ≃ₐ[F] E) (l : ℕ) :
    IntermediateField.fixedField (Subgroup.zpowers σ) ≤ IntermediateField.fixedField (Subgroup.zpowers (σ ^ l)) := by
  intro x hx
  rw [IntermediateField.mem_fixedField_iff] at hx ⊢
  intro τ hτ
  exact hx τ ((Subgroup.zpowers_le.2 (Subgroup.npow_mem_zpowers σ l)) hτ)

def HurwitzPrimeDegreeGalois : Prop :=
  ∀ (l : ℕ), l.Prime →
  ∀ (K F₁ F₂ : Type) [Field K] [IsAlgClosed K] [Field F₁] [Algebra K F₁] [Field F₂] [Algebra F₁ F₂]
    [Algebra K F₂] [IsScalarTower K F₁ F₂] [FiniteDimensional F₁ F₂] [IsGalois F₁ F₂],
    (l : K) ≠ 0 → IsFunField K F₁ → Module.finrank F₁ F₂ = l →
    ∀ g₁ g₂ : ℤ, IsGenus K F₁ g₁ → IsGenus K F₂ g₂ →
      (placesWithUniqueExtension K F₁ F₂).Finite ∧
        ((l : ℤ) - 1) * ((placesWithUniqueExtension K F₁ F₂).ncard : ℤ) = 2 * g₂ - 2 - (l : ℤ) * (2 * g₁ - 2)

def FixedPlacesMatchUniqueExtension : Prop :=
  ∀ (l a : ℕ), l.Prime →
  ∀ (K F E : Type) [Field K] [IsAlgClosed K] [Field F] [Algebra K F] [Field E] [Algebra F E]
    [Algebra K E] [IsScalarTower K F E] [FiniteDimensional F E] [IsGalois F E],
    (l : K) ≠ 0 → IsFunField K F → Module.finrank F E = l ^ a →
    ∀ σ : E ≃ₐ[F] E, σ ≠ 1 →
      letI : Algebra K (IntermediateField.fixedField (Subgroup.zpowers σ)) :=
        ((algebraMap F (IntermediateField.fixedField (Subgroup.zpowers σ))).comp (algebraMap K F)).toAlgebra
      letI : Algebra K (IntermediateField.fixedField (Subgroup.zpowers (σ ^ l))) :=
        ((algebraMap F (IntermediateField.fixedField (Subgroup.zpowers (σ ^ l)))).comp (algebraMap K F)).toAlgebra
      letI : Algebra (IntermediateField.fixedField (Subgroup.zpowers σ)) (IntermediateField.fixedField (Subgroup.zpowers (σ ^ l))) :=
        (IntermediateField.inclusion (fixedField_zpowers_le_fixedField_zpowers_pow σ l)).toRingHom.toAlgebra
      IsScalarTower K (IntermediateField.fixedField (Subgroup.zpowers σ)) (IntermediateField.fixedField (Subgroup.zpowers (σ ^ l))) ∧
      FiniteDimensional (IntermediateField.fixedField (Subgroup.zpowers σ)) (IntermediateField.fixedField (Subgroup.zpowers (σ ^ l))) ∧
      IsGalois (IntermediateField.fixedField (Subgroup.zpowers σ)) (IntermediateField.fixedField (Subgroup.zpowers (σ ^ l))) ∧
      Module.finrank (IntermediateField.fixedField (Subgroup.zpowers σ)) (IntermediateField.fixedField (Subgroup.zpowers (σ ^ l))) = l ∧
      IsFunField K (IntermediateField.fixedField (Subgroup.zpowers σ)) ∧
      ((galoisFixedPlaces (K := K) σ).Finite ↔
        (placesWithUniqueExtension K (IntermediateField.fixedField (Subgroup.zpowers σ)) (IntermediateField.fixedField (Subgroup.zpowers (σ ^ l)))).Finite) ∧
      (galoisFixedPlaces (K := K) σ).ncard =
        (placesWithUniqueExtension K (IntermediateField.fixedField (Subgroup.zpowers σ)) (IntermediateField.fixedField (Subgroup.zpowers (σ ^ l)))).ncard

end G
end PadicSections
