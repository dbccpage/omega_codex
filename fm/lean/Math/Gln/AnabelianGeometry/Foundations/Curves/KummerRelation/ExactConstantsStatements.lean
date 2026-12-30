import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.KummerRelation.Statements
import Gln.AnabelianGeometry.Foundations.Curves.FunctionFieldTower.Basic

noncomputable section

namespace PadicSections
namespace G

open PadicSections.B PadicSections.O

def LayersAreFunctionFieldsAnyConstants : Prop :=
  ∀ (p l : ℕ) (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K],
    p.Prime → l.Prime → (l : ka) ≠ 0 → IsFunField ka K → ∀ H : Subgroup (Gal ka K l), IsOpenSub H →
    ∀ (k : Type) [Field k] [Algebra k (FixedFieldInfDelta H)], TIsConst H k →
      IsAlgClosed k ∧ IsFunField k (FixedFieldInfDelta H)

def ExistsKummerRelationAnyConstants : Prop :=
  ∀ (p l : ℕ) (ka₁ ka₂ K₁ K₂ : Type) [Field ka₁] [Finite ka₁] [CharP ka₁ p] [Field ka₂]
    [Finite ka₂] [CharP ka₂ p] [Field K₁] [Algebra ka₁ K₁] [Field K₂] [Algebra ka₂ K₂]
    (al : Gal ka₂ K₂ l ≃ₜ* Gal ka₁ K₁ l) (z z' be), p.Prime → p ≠ 2 →
    ProLReconstructionHypotheses l ka₁ ka₂ K₁ K₂ al → ConjKummerRelationProps al z z' → LevelwisePlaceMatchingProps al z z' be →
    ∀ H : Subgroup (Gal ka₂ K₂ l), IsOpenSub H →
    ∀ (k k' : Type) [Field k] [Field k'] [Algebra k (FixedFieldInfDelta H)] [Algebra k' (FixedFieldInfDelta (partner al H))],
      TIsConst H k → TIsConst (partner al H) k' →
      ∀ β : HPlace k (FixedFieldInfDelta H) ≃
          HPlace k' (FixedFieldInfDelta (partner al H)),
        (∀ (V : ValuationSubring (M ka₂ K₂ l)) (P : HPlace k (FixedFieldInfDelta H)),
          P.1 = restrictValuationSubring (FixedFieldInfDelta H) V → (β P).1 = restrictValuationSubring (FixedFieldInfDelta (partner al H)) (be V)) →
        ∀ a : ℕ, ∃ u : ℕ, ¬ (l : ℤ) ∣ u ∧ IsKummerRelation (l ^ a) β (PowerKummerRelation al z z' H a u)

def GoodTriplesMatchAnyConstants : Prop :=
  ∀ (p l : ℕ) (ka₁ ka₂ K₁ K₂ : Type) [Field ka₁] [Finite ka₁] [CharP ka₁ p] [Field ka₂]
    [Finite ka₂] [CharP ka₂ p] [Field K₁] [Algebra ka₁ K₁] [Field K₂] [Algebra ka₂ K₂]
    (al : Gal ka₂ K₂ l ≃ₜ* Gal ka₁ K₁ l) (z z' be), p.Prime → p ≠ 2 →
    ProLReconstructionHypotheses l ka₁ ka₂ K₁ K₂ al → ConjKummerRelationProps al z z' → LevelwisePlaceMatchingProps al z z' be →
    ∀ H : Subgroup (Gal ka₂ K₂ l), IsOpenSub H →
    ∀ (k k' : Type) [Field k] [Field k'] [Algebra k (FixedFieldInfDelta H)] [Algebra k' (FixedFieldInfDelta (partner al H))],
      TIsConst H k → TIsConst (partner al H) k' →
      ∀ β : HPlace k (FixedFieldInfDelta H) ≃
          HPlace k' (FixedFieldInfDelta (partner al H)),
        (∀ (V : ValuationSubring (M ka₂ K₂ l)) (P : HPlace k (FixedFieldInfDelta H)),
          P.1 = restrictValuationSubring (FixedFieldInfDelta H) V → (β P).1 = restrictValuationSubring (FixedFieldInfDelta (partner al H)) (be V)) →
        ∀ a u : ℕ, p < l ^ a → ¬ (l : ℤ) ∣ u → IsKummerRelation (l ^ a) β (PowerKummerRelation al z z' H a u) →
        ∀ (A B D : HDiv k (FixedFieldInfDelta H))
          (D' : HDiv k' (FixedFieldInfDelta (partner al H)))
          (f : FixedFieldInfDelta H) (f' : FixedFieldInfDelta (partner al H)), IsReducedPair A B →
          IsDivOf _ _ f (A - B + ((l ^ a : ℕ) : ℤ) • D) → PowerKummerRelation al z z' H a u f f' →
          IsDivOf _ _ f' (divisorEquivOfPlaceEquiv β A - divisorEquivOfPlaceEquiv β B + ((l ^ a : ℕ) : ℤ) • D') →
            (NoExactFormTriple p l (l ^ a) A B D ↔ NoExactFormTriple p l (l ^ a) (divisorEquivOfPlaceEquiv β A) (divisorEquivOfPlaceEquiv β B) D')

def TInBothWaysOddCharAnyConstants : Prop :=
  ∀ (p l : ℕ) (ka₁ ka₂ K₁ K₂ : Type) [Field ka₁] [Finite ka₁] [CharP ka₁ p] [Field ka₂]
    [Finite ka₂] [CharP ka₂ p] [Field K₁] [Algebra ka₁ K₁] [Field K₂] [Algebra ka₂ K₂]
    (al : Gal ka₂ K₂ l ≃ₜ* Gal ka₁ K₁ l) (z z' be), p.Prime → p ≠ 2 →
    ProLReconstructionHypotheses l ka₁ ka₂ K₁ K₂ al → ConjKummerRelationProps al z z' → LevelwisePlaceMatchingProps al z z' be →
    ∀ H : Subgroup (Gal ka₂ K₂ l), IsOpenSub H →
    ∀ (k k' : Type) [Field k] [Field k'] [Algebra k (FixedFieldInfDelta H)] [Algebra k' (FixedFieldInfDelta (partner al H))],
      TIsConst H k → TIsConst (partner al H) k' →
      ∀ β : HPlace k (FixedFieldInfDelta H) ≃
          HPlace k' (FixedFieldInfDelta (partner al H)),
        (∀ (V : ValuationSubring (M ka₂ K₂ l)) (P : HPlace k (FixedFieldInfDelta H)),
          P.1 = restrictValuationSubring (FixedFieldInfDelta H) V → (β P).1 = restrictValuationSubring (FixedFieldInfDelta (partner al H)) (be V)) →
        ∀ a : ℕ, p < l ^ a →
          ∃ (mp : WGa k (FixedFieldInfDelta H) (l ^ a) →+
                Pic k' (FixedFieldInfDelta (partner al H)))
            (mp' : WGa k' (FixedFieldInfDelta (partner al H)) (l ^ a) →+
                Pic k (FixedFieldInfDelta H)),
            TIn p l (l ^ a) β mp ∧ TIn p l (l ^ a) β.symm mp'

end G
end PadicSections

end
