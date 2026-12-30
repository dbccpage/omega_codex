import Mathlib
import Gln.AnabelianGeometry.Foundations.Valuations.ResiduePlaceStabilizer.Defs

noncomputable section

namespace PadicSections
namespace G

open B

def ResidueActionFaithful : Prop :=
  CyclicQuotientCountsTransfer → UltralimitFunctionField.PicAll → ∀ (p l n g : ℕ), p.Prime → l.Prime → p ≠ l →
  ∀ (k₁ L A : Type) [Field k₁] [IsAlgClosed k₁] [CharP k₁ p] [Field L] [Algebra k₁ L] [Field A]
    [Algebra L A], (∃ s : Finset k₁, Algebra.IsAlgebraic (Subfield.closure (s : Set k₁)) k₁) →
  ∀ S : Fin n → HPlace k₁ L, HR.IsHyperbolicCurveData k₁ L A g S → HasCurveCyclicQuotientCounts k₁ L A l g S →
  ∀ O : ValuationSubring k₁, GrdRankOne O → HR.InO k₁ L A l S O →
  ∀ W : ValuationSubring (twT k₁ L A l (Set.range S)), ∀ hW : TowerValuationLiesOver O W, ∀ hSt : IsGaloisStableTowerValuation W,
    letI : Algebra (IsLocalRing.ResidueField O) (IsLocalRing.ResidueField (towerRingComapBase W)) := (constantResidueToBaseResidue hW).toAlgebra
    letI : Algebra (IsLocalRing.ResidueField (towerRingComapBase W)) (AlgebraicClosure (IsLocalRing.ResidueField W)) := (baseResidueToAlgebraicClosure W).toAlgebra
    ∀ σ : towerGaloisGroup₂ k₁ L A l (Set.range S),
      (∀ a : W, grdOneRed W ⟨σ a, (hSt σ a).2 a.2⟩ = grdOneRed W a) → σ = 1

def ResidueTowerPlaceResidueField : Prop :=
  CyclicQuotientCountsTransfer → UltralimitFunctionField.PicAll → ∀ (p l n g : ℕ), p.Prime → l.Prime → p ≠ l →
  ∀ (k₁ L A : Type) [Field k₁] [IsAlgClosed k₁] [CharP k₁ p] [Field L] [Algebra k₁ L] [Field A]
    [Algebra L A], (∃ s : Finset k₁, Algebra.IsAlgebraic (Subfield.closure (s : Set k₁)) k₁) →
  ∀ S : Fin n → HPlace k₁ L, HR.IsHyperbolicCurveData k₁ L A g S → HasCurveCyclicQuotientCounts k₁ L A l g S →
  ∀ O : ValuationSubring k₁, GrdRankOne O → HR.InO k₁ L A l S O →
  ∀ W : ValuationSubring (twT k₁ L A l (Set.range S)), ∀ hW : TowerValuationLiesOver O W, ∀ hSt : IsGaloisStableTowerValuation W,
    letI : Algebra (IsLocalRing.ResidueField O) (IsLocalRing.ResidueField (towerRingComapBase W)) := (constantResidueToBaseResidue hW).toAlgebra
    letI : Algebra (IsLocalRing.ResidueField (towerRingComapBase W)) (AlgebraicClosure (IsLocalRing.ResidueField W)) := (baseResidueToAlgebraicClosure W).toAlgebra
    ∀ y : ValuationSubring (AlgebraicClosure (IsLocalRing.ResidueField W)),
      y.comap (algebraMap (IsLocalRing.ResidueField (towerRingComapBase W)) (AlgebraicClosure (IsLocalRing.ResidueField W))) ≠ ⊤ →
      (∀ c : IsLocalRing.ResidueField O,
        algebraMap (IsLocalRing.ResidueField O) (IsLocalRing.ResidueField (towerRingComapBase W)) c ∈
          y.comap (algebraMap (IsLocalRing.ResidueField (towerRingComapBase W)) (AlgebraicClosure (IsLocalRing.ResidueField W)))) →
      ∀ z ∈ y, ∃ c : IsLocalRing.ResidueField O,
        y.valuation (z - algebraMap (IsLocalRing.ResidueField (towerRingComapBase W)) (AlgebraicClosure (IsLocalRing.ResidueField W))
          (algebraMap (IsLocalRing.ResidueField O) (IsLocalRing.ResidueField (towerRingComapBase W)) c)) < 1

end G
end PadicSections
