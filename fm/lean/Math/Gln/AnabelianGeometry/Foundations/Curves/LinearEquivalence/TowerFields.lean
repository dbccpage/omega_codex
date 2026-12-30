import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.LinearEquivalence.PrincipalDivisors
import Gln.AnabelianGeometry.Foundations.Assembly.FunctionFieldReconstruction.Part03

noncomputable section

namespace PadicSections
namespace G

open B

section
variable {ka K : Type} [Finite ka] [Field K] {l : ℕ}

def LBk (E : IntermediateField K (M ka K l)) : Subfield E :=
  Subfield.closure {x : E | IsConstM (x : M ka K l)}

def DivisorOnPlaces (E : IntermediateField K (M ka K l)) (D : ValuationDivisor₂ E) : HDiv (LBk E) E :=
  Finsupp.comapDomain (fun P : HPlace (LBk E) E => P.1) D (fun _ _ _ _ h => Subtype.ext h)

theorem restrictValuationSubring_top (E : IntermediateField K (M ka K l)) :
    restrictValuationSubring E (⊤ : ValuationSubring (M ka K l)) = ⊤ := by
  ext x; simp [restrictValuationSubring, ValuationSubring.mem_comap]

end

def SwapSidesOfInputs : Prop :=
  ∀ (l : ℕ) (k F k' F' : Type) [Field k] [Field F] [Algebra k F] [Field k'] [Field F']
    [Algebra k' F'] (β : HPlace k F ≃ HPlace k' F') (S : F → F' → Prop) (BB : HDiv k F)
    (BB' : HDiv k' F'), LIn l k F k' F' β S BB BB' →
      LIn l k' F' k F β.symm (fun f' f => S f f') BB' BB

def TowerIsFunctionField : Prop :=
  ∀ (l : ℕ) (ka K : Type) [Field ka] [Finite ka] [CharP ka 2] [Field K] [Algebra ka K],
    l.Prime → IsFunField ka K → ∀ H : Subgroup (Gal ka K l), IsOpenSub H →
      IsAlgClosed (LBk (FixedFieldInfDelta H)) ∧ IsFunField (LBk (FixedFieldInfDelta H)) (FixedFieldInfDelta H)

def PrincipalDivisorOnPlaces : Prop :=
  ∀ (l : ℕ) (ka K : Type) [Field ka] [Finite ka] [CharP ka 2] [Field K] [Algebra ka K],
    l.Prime → IsFunField ka K → ∀ H : Subgroup (Gal ka K l), IsOpenSub H →
      ∀ D : ValuationDivisor₂ (FixedFieldInfDelta H), IsPrincipalValuationDivisor₂ D ↔ D ⊤ = 0 ∧ DivisorOnPlaces (FixedFieldInfDelta H) D ∈ Prin (LBk (FixedFieldInfDelta H)) (FixedFieldInfDelta H)

def TowerPlaceRestrictionSurjective : Prop :=
  ∀ (l : ℕ) (ka K : Type) [Field ka] [Finite ka] [CharP ka 2] [Field K] [Algebra ka K],
    l.Prime → IsFunField ka K → ∀ H : Subgroup (Gal ka K l), IsOpenSub H →
      ∀ P : HPlace (LBk (FixedFieldInfDelta H)) (FixedFieldInfDelta H), ∃ V : ValuationSubring (M ka K l),
        P.1 = restrictValuationSubring (FixedFieldInfDelta H) V

def PartnerSubgroupIsOpen : Prop :=
  ∀ (l : ℕ) (ka₁ ka₂ K₁ K₂ : Type) [Finite ka₁] [Finite ka₂] [Field K₁] [Field K₂]
    (al : Gal ka₂ K₂ l ≃ₜ* Gal ka₁ K₁ l) (H : Subgroup (Gal ka₂ K₂ l)), IsOpenSub H →
      IsOpenSub (partner al H)

def InducedPlaceBijection : Prop :=
  ∀ (l : ℕ) (ka₁ ka₂ K₁ K₂ : Type) [Field ka₁] [Finite ka₁] [CharP ka₁ 2] [Field ka₂]
    [Finite ka₂] [CharP ka₂ 2] [Field K₁] [Algebra ka₁ K₁] [Field K₂] [Algebra ka₂ K₂]
    (al : Gal ka₂ K₂ l ≃ₜ* Gal ka₁ K₁ l) (z z' be), ProLReconstructionHypotheses l ka₁ ka₂ K₁ K₂ al →
    ConjKummerRelationProps al z z' → LevelwisePlaceMatchingProps al z z' be → OrdinarityMatched al z z' →
    ∀ H : Subgroup (Gal ka₂ K₂ l), IsOpenSub H →
      ∃ β : HPlace (LBk (FixedFieldInfDelta H)) (FixedFieldInfDelta H) ≃
          HPlace (LBk (FixedFieldInfDelta (partner al H))) (FixedFieldInfDelta (partner al H)),
        ∀ (V : ValuationSubring (M ka₂ K₂ l)) (P : HPlace (LBk (FixedFieldInfDelta H)) (FixedFieldInfDelta H)),
          P.1 = restrictValuationSubring (FixedFieldInfDelta H) V → (β P).1 = restrictValuationSubring (FixedFieldInfDelta (partner al H)) (be V)

def LinearEquivalenceInputs : Prop :=
  ∀ (l : ℕ) (ka₁ ka₂ K₁ K₂ : Type) [Field ka₁] [Finite ka₁] [CharP ka₁ 2] [Field ka₂]
    [Finite ka₂] [CharP ka₂ 2] [Field K₁] [Algebra ka₁ K₁] [Field K₂] [Algebra ka₂ K₂]
    (al : Gal ka₂ K₂ l ≃ₜ* Gal ka₁ K₁ l) (z z' be), ProLReconstructionHypotheses l ka₁ ka₂ K₁ K₂ al →
    ConjKummerRelationProps al z z' → LevelwisePlaceMatchingProps al z z' be → OrdinarityMatched al z z' →
    ∀ H : Subgroup (Gal ka₂ K₂ l), IsOpenSub H →
      ∀ β : HPlace (LBk (FixedFieldInfDelta H)) (FixedFieldInfDelta H) ≃
          HPlace (LBk (FixedFieldInfDelta (partner al H))) (FixedFieldInfDelta (partner al H)),
        (∀ (V : ValuationSubring (M ka₂ K₂ l)) (P : HPlace (LBk (FixedFieldInfDelta H)) (FixedFieldInfDelta H)),
          P.1 = restrictValuationSubring (FixedFieldInfDelta H) V → (β P).1 = restrictValuationSubring (FixedFieldInfDelta (partner al H)) (be V)) →
        ∃ (S : FixedFieldInfDelta H → FixedFieldInfDelta (partner al H) → Prop) (BB : HDiv (LBk (FixedFieldInfDelta H)) (FixedFieldInfDelta H))
          (BB' : HDiv (LBk (FixedFieldInfDelta (partner al H))) (FixedFieldInfDelta (partner al H))),
          IsHalfCanonicalDivisor BB ∧ IsHalfCanonicalDivisor BB' ∧ LIn l _ _ _ _ β S BB BB'

end G
end PadicSections

end
