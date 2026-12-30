import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ResidueTower.CuspPlaceDefs

noncomputable section

namespace PadicSections
namespace G

open B

section Voc

variable {k₁ L A : Type} [Field k₁] [Field L] [Algebra k₁ L] [Field A] [Algebra L A] {l n : ℕ}
  {S : Fin n → HPlace k₁ L} {W : ValuationSubring (twT k₁ L A l (Set.range S))}

def residuePlaceCarriedBy (hSt : IsGaloisStableTowerValuation W) (γ : towerGaloisGroup₂ k₁ L A l (Set.range S))
    (y y' : ValuationSubring (AlgebraicClosure (IsLocalRing.ResidueField W))) : Prop :=
  ∀ a : W, grdOneRed W a ∈ y' ↔ grdOneRed W ⟨γ a, (hSt γ a).2 a.2⟩ ∈ y

end Voc

def ResidueTowerPlacesConjugate : Prop :=
  CyclicQuotientCountsTransfer → UltralimitFunctionField.PicAll → ∀ (p l n g : ℕ), p.Prime → l.Prime → p ≠ l →
  ∀ (k₁ L A : Type) [Field k₁] [IsAlgClosed k₁] [CharP k₁ p] [Field L] [Algebra k₁ L] [Field A]
    [Algebra L A], (∃ s : Finset k₁, Algebra.IsAlgebraic (Subfield.closure (s : Set k₁)) k₁) →
  ∀ S : Fin n → HPlace k₁ L, HR.IsHyperbolicCurveData k₁ L A g S → HasCurveCyclicQuotientCounts k₁ L A l g S →
  ∀ O : ValuationSubring k₁, GrdRankOne O → HR.InO k₁ L A l S O →
  ∀ W : ValuationSubring (twT k₁ L A l (Set.range S)), ∀ hW : TowerValuationLiesOver O W, ∀ hSt : IsGaloisStableTowerValuation W,
    letI : Algebra (IsLocalRing.ResidueField O) (IsLocalRing.ResidueField (towerRingComapBase W)) := (constantResidueToBaseResidue hW).toAlgebra
    letI : Algebra (IsLocalRing.ResidueField (towerRingComapBase W)) (AlgebraicClosure (IsLocalRing.ResidueField W)) := (baseResidueToAlgebraicClosure W).toAlgebra
    ∀ y y' : ValuationSubring (AlgebraicClosure (IsLocalRing.ResidueField W)),
      y.comap (algebraMap (IsLocalRing.ResidueField (towerRingComapBase W)) (AlgebraicClosure (IsLocalRing.ResidueField W))) ≠ ⊤ →
      (∀ c : IsLocalRing.ResidueField O,
        algebraMap (IsLocalRing.ResidueField O) (IsLocalRing.ResidueField (towerRingComapBase W)) c ∈
          y.comap (algebraMap (IsLocalRing.ResidueField (towerRingComapBase W)) (AlgebraicClosure (IsLocalRing.ResidueField W)))) →
      y.comap (algebraMap (IsLocalRing.ResidueField (towerRingComapBase W)) (AlgebraicClosure (IsLocalRing.ResidueField W))) = y'.comap (algebraMap (IsLocalRing.ResidueField (towerRingComapBase W)) (AlgebraicClosure (IsLocalRing.ResidueField W))) →
      ∃ γ : towerGaloisGroup₂ k₁ L A l (Set.range S), residuePlaceCarriedBy hSt γ y y'

def ResiduePlaceStabilizerCommutative : Prop :=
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
      ∀ σ τ : towerGaloisGroup₂ k₁ L A l (Set.range S), stabilizesResiduePlace hSt σ y → stabilizesResiduePlace hSt τ y →
        σ * τ = τ * σ

end G
end PadicSections
