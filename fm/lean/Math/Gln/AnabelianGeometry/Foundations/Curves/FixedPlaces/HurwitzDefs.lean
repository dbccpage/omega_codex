import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ResidueTower.CountTransportDefs

noncomputable section

namespace PadicSections
namespace G

open B

section Voc

variable {K F E : Type} [Field K] [Field F] [Algebra K F] [Field E] [Algebra F E] [Algebra K E]

def galoisPlaceStabilizer (P : HPlace K E) : Subgroup (E ≃ₐ[F] E) where
  carrier := {σ | ∀ y, σ y ∈ P.1 ↔ y ∈ P.1}
  one_mem' := fun _ => Iff.rfl
  mul_mem' := fun {σ τ} hσ hτ y => (hσ (τ y)).trans (hτ y)
  inv_mem' := fun {σ} hσ y => by
    have := hσ (σ⁻¹ y)
    rw [show σ (σ⁻¹ y) = y from AlgEquiv.apply_symm_apply σ y] at this
    exact this.symm

def galoisFixedPlaces (γ : E ≃ₐ[F] E) : Set (HPlace K E) :=
  {P | γ ∈ galoisPlaceStabilizer (F := F) P}

end Voc

def HurwitzFixedPlacesOfElement : Prop :=
  ∀ (l a : ℕ), l.Prime →
  ∀ (K F E : Type) [Field K] [IsAlgClosed K] [Field F] [Algebra K F] [Field E] [Algebra F E]
    [Algebra K E] [IsScalarTower K F E] [FiniteDimensional F E] [IsGalois F E],
    (l : K) ≠ 0 → IsFunField K F → Module.finrank F E = l ^ a →
    ∀ σ : E ≃ₐ[F] E, σ ≠ 1 → ∀ g₁ g₂ : ℤ,
      fixedFieldHasGenusEq K (Subgroup.zpowers σ) g₁ →
      fixedFieldHasGenusEq K (Subgroup.zpowers (σ ^ l)) g₂ →
      (galoisFixedPlaces (K := K) σ).Finite ∧
        ((l : ℤ) - 1) * ((galoisFixedPlaces (K := K) σ).ncard : ℤ) =
          2 * g₂ - 2 - (l : ℤ) * (2 * g₁ - 2)

end G
end PadicSections
