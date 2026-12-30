import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.GoodReductionAnyRank.Statements
import Gln.AnabelianGeometry.Foundations.Curves.GoodReduction.GroupHypothesis

noncomputable section

namespace PadicSections
namespace G

open B

def GoodReductionCompositionWithCounts : Prop :=
  ∀ (l n g : ℕ) (k₁ L A : Type) [Field k₁] [IsAlgClosed k₁] [Field L] [Algebra k₁ L] [Field A]
    [Algebra L A] (S : Fin n → HPlace k₁ L), HR.IsHyperbolicCurveData k₁ L A g S → HasCurveCyclicQuotientCounts k₁ L A l g S →
  ∀ (O O₁ : ValuationSubring k₁) (h : O ≤ O₁),
    (∀ τ : k₁ ≃+* k₁, (∀ c, c ∈ O ↔ τ c ∈ O) → ∀ c, c ∈ O₁ ↔ τ c ∈ O₁) →
    HR.InO k₁ L A l S O → TowerHasGoodReductionAt l n g k₁ L A S O₁ →
    (∀ (Lb Ab : Type) [Field Lb] [Field Ab] [Algebra (IsLocalRing.ResidueField O₁) Lb] [Algebra Lb Ab]
      (Sb : Fin n → HPlace (IsLocalRing.ResidueField O₁) Lb),
      HR.IsHyperbolicCurveData (IsLocalRing.ResidueField O₁) Lb Ab g Sb →
      HasCurveCyclicQuotientCounts (IsLocalRing.ResidueField O₁) Lb Ab l g Sb →
      HR.InO (IsLocalRing.ResidueField O₁) Lb Ab l Sb (ResidueValuationSubringOfLe O O₁ h) →
      TowerHasGoodReductionAt l n g (IsLocalRing.ResidueField O₁) Lb Ab Sb (ResidueValuationSubringOfLe O O₁ h)) →
    TowerHasGoodReductionAt l n g k₁ L A S O

end G
end PadicSections
