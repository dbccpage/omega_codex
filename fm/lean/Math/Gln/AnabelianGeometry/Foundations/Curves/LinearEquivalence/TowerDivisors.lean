import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.LinearEquivalence.PrincipalDivisors
import Gln.AnabelianGeometry.Foundations.Assembly.FunctionFieldReconstruction.Part04
import Gln.AnabelianGeometry.Foundations.Curves.LinearEquivalence.TowerFields

noncomputable section

namespace PadicSections
namespace G

open B

section
variable {ka K : Type} [Finite ka] [Field K] {l : ℕ}

def DivisorOnPlacesOverConstants (E : IntermediateField K (M ka K l)) (D : ValuationDivisor₂ E) : HDiv (towerFieldConstants E) E :=
  Finsupp.comapDomain (fun P : HPlace (towerFieldConstants E) E => P.1) D (fun _ _ _ _ h => Subtype.ext h)

end

def TowerIsFunctionFieldOverConstants : Prop :=
  ∀ (l : ℕ) (ka K : Type) [Field ka] [Finite ka] [CharP ka 2] [Field K] [Algebra ka K],
    l.Prime → IsFunField ka K → ∀ H : Subgroup (Gal ka K l), IsOpenSub H →
      IsAlgClosed (towerFieldConstants (FixedFieldInfDelta H)) ∧ IsFunField (towerFieldConstants (FixedFieldInfDelta H)) (FixedFieldInfDelta H)

def PrincipalDivisorOnPlacesOverConstants : Prop :=
  ∀ (l : ℕ) (ka K : Type) [Field ka] [Finite ka] [CharP ka 2] [Field K] [Algebra ka K],
    l.Prime → IsFunField ka K → ∀ H : Subgroup (Gal ka K l), IsOpenSub H →
      ∀ D : ValuationDivisor₂ (FixedFieldInfDelta H), IsPrincipalValuationDivisor₂ D ↔ D ⊤ = 0 ∧ DivisorOnPlacesOverConstants (FixedFieldInfDelta H) D ∈ Prin (towerFieldConstants (FixedFieldInfDelta H)) (FixedFieldInfDelta H)

def PlaceOverConstantsRestrictionSurjective : Prop :=
  ∀ (l : ℕ) (ka K : Type) [Field ka] [Finite ka] [CharP ka 2] [Field K] [Algebra ka K],
    l.Prime → IsFunField ka K → ∀ H : Subgroup (Gal ka K l), IsOpenSub H →
      ∀ P : HPlace (towerFieldConstants (FixedFieldInfDelta H)) (FixedFieldInfDelta H), ∃ V : ValuationSubring (M ka K l),
        P.1 = restrictValuationSubring (FixedFieldInfDelta H) V

def InducedPlaceBijectionOverConstants : Prop :=
  ∀ (l : ℕ) (ka₁ ka₂ K₁ K₂ : Type) [Field ka₁] [Finite ka₁] [CharP ka₁ 2] [Field ka₂]
    [Finite ka₂] [CharP ka₂ 2] [Field K₁] [Algebra ka₁ K₁] [Field K₂] [Algebra ka₂ K₂]
    (al : Gal ka₂ K₂ l ≃ₜ* Gal ka₁ K₁ l) (z z' be), ProLReconstructionHypotheses l ka₁ ka₂ K₁ K₂ al → LevelwisePlaceMatchingProps al z z' be →
    ∀ H : Subgroup (Gal ka₂ K₂ l), IsOpenSub H →
      ∃ β : HPlace (towerFieldConstants (FixedFieldInfDelta H)) (FixedFieldInfDelta H) ≃
          HPlace (towerFieldConstants (FixedFieldInfDelta (partner al H))) (FixedFieldInfDelta (partner al H)),
        ∀ (V : ValuationSubring (M ka₂ K₂ l)) (P : HPlace (towerFieldConstants (FixedFieldInfDelta H)) (FixedFieldInfDelta H)),
          P.1 = restrictValuationSubring (FixedFieldInfDelta H) V → (β P).1 = restrictValuationSubring (FixedFieldInfDelta (partner al H)) (be V)

def LinearEquivalenceInputsOverConstants : Prop :=
  ∀ (l : ℕ) (ka₁ ka₂ K₁ K₂ : Type) [Field ka₁] [Finite ka₁] [CharP ka₁ 2] [Field ka₂]
    [Finite ka₂] [CharP ka₂ 2] [Field K₁] [Algebra ka₁ K₁] [Field K₂] [Algebra ka₂ K₂]
    (al : Gal ka₂ K₂ l ≃ₜ* Gal ka₁ K₁ l) (z z' be), ProLReconstructionHypotheses l ka₁ ka₂ K₁ K₂ al →
    ConjKummerRelationProps al z z' → LevelwisePlaceMatchingProps al z z' be → OrdinarityMatchedOnPlaces al z z' →
    ∀ H : Subgroup (Gal ka₂ K₂ l), IsOpenSub H →
      ∀ β : HPlace (towerFieldConstants (FixedFieldInfDelta H)) (FixedFieldInfDelta H) ≃
          HPlace (towerFieldConstants (FixedFieldInfDelta (partner al H))) (FixedFieldInfDelta (partner al H)),
        (∀ (V : ValuationSubring (M ka₂ K₂ l)) (P : HPlace (towerFieldConstants (FixedFieldInfDelta H)) (FixedFieldInfDelta H)),
          P.1 = restrictValuationSubring (FixedFieldInfDelta H) V → (β P).1 = restrictValuationSubring (FixedFieldInfDelta (partner al H)) (be V)) →
        ∃ (S : FixedFieldInfDelta H → FixedFieldInfDelta (partner al H) → Prop) (BB : HDiv (towerFieldConstants (FixedFieldInfDelta H)) (FixedFieldInfDelta H))
          (BB' : HDiv (towerFieldConstants (FixedFieldInfDelta (partner al H))) (FixedFieldInfDelta (partner al H))),
          IsHalfCanonicalDivisor BB ∧ IsHalfCanonicalDivisor BB' ∧ LIn l _ _ _ _ β S BB BB'

end G
end PadicSections

end
