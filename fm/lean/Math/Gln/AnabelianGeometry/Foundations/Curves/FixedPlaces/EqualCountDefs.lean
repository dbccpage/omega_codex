import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.FixedPlaces.HurwitzDefs

noncomputable section

namespace PadicSections
namespace G

open B

def FixedFieldHasGenus : Prop :=
  ∀ (K F E : Type) [Field K] [IsAlgClosed K] [Field F] [Algebra K F] [Field E] [Algebra F E]
    [FiniteDimensional F E], IsFunField K F →
    ∀ U : Subgroup (E ≃ₐ[F] E), ∃ γ : ℤ, fixedFieldHasGenusEq K U γ

def FixedPlacesCountEqOfGroupIso : Prop :=
  ∀ (l a a' : ℕ), l.Prime →
  ∀ (K F E K' F' E' : Type) [Field K] [IsAlgClosed K] [Field F] [Algebra K F] [Field E] [Algebra F E] [Algebra K E] [IsScalarTower K F E] [FiniteDimensional F E] [IsGalois F E] [Field K'] [IsAlgClosed K'] [Field F'] [Algebra K' F'] [Field E'] [Algebra F' E'] [Algebra K' E'] [IsScalarTower K' F' E'] [FiniteDimensional F' E'] [IsGalois F' E'],
    (l : K) ≠ 0 → (l : K') ≠ 0 → IsFunField K F → IsFunField K' F' →
    Module.finrank F E = l ^ a → Module.finrank F' E' = l ^ a' →
    ∀ φ : (E ≃ₐ[F] E) ≃* (E' ≃ₐ[F'] E'),
      (∀ U : Subgroup (E ≃ₐ[F] E), IsCyclic U → ∀ γ : ℤ,
        (fixedFieldHasGenusEq K U γ ↔ fixedFieldHasGenusEq K' (U.map φ.toMonoidHom) γ)) →
      ∀ σ : E ≃ₐ[F] E, σ ≠ 1 →
        (galoisFixedPlaces (K := K) σ).Finite ∧
          (galoisFixedPlaces (K := K) σ).ncard = (galoisFixedPlaces (K := K') (φ σ)).ncard

end G
end PadicSections
