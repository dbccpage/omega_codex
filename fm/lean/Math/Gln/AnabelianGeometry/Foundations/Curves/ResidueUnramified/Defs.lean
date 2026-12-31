import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ResidueTower.CuspPlaceDefs

noncomputable section

namespace PadicSections
namespace G

open B

def ResidueFixedPlaceBelowCuspPlace : Prop :=
  CyclicQuotientCountsTransfer → UltralimitFunctionField.PicAll → ∀ (p l n g : ℕ), p.Prime → l.Prime → p ≠ l →
  ∀ (k₁ L A : Type) [Field k₁] [IsAlgClosed k₁] [CharP k₁ p] [Field L] [Algebra k₁ L] [Field A]
    [Algebra L A], (∃ s : Finset k₁, Algebra.IsAlgebraic (Subfield.closure (s : Set k₁)) k₁) →
  ∀ S : Fin n → HPlace k₁ L, HR.IsHyperbolicCurveData k₁ L A g S → HasCurveCyclicQuotientCounts k₁ L A l g S →
  ∀ O : ValuationSubring k₁, GrdRankOne O → HR.InO k₁ L A l S O →
  ∀ W : ValuationSubring (twT k₁ L A l (Set.range S)), ∀ hW : TowerValuationLiesOver O W, ∀ hSt : IsGaloisStableTowerValuation W,
    letI : Algebra (IsLocalRing.ResidueField O) (IsLocalRing.ResidueField (towerRingComapBase W)) := (constantResidueToBaseResidue hW).toAlgebra
    letI : Algebra (IsLocalRing.ResidueField (towerRingComapBase W)) (AlgebraicClosure (IsLocalRing.ResidueField W)) := (baseResidueToAlgebraicClosure W).toAlgebra
    ∀ y : Fin n → ValuationSubring (AlgebraicClosure (IsLocalRing.ResidueField W)),
      (∀ i, residuePlaceStableUnderCuspGroup (O := O) hSt (y i) i) →
      ∀ N : IntermediateField L (twT k₁ L A l (Set.range S)), grdOneLayer N →
      ∀ σ : layerResidueField W N ≃ₐ[IsLocalRing.ResidueField (towerRingComapBase W)] layerResidueField W N, σ ≠ 1 →
      ∀ w : ValuationSubring (layerResidueField W N), w ≠ ⊤ →
        (∀ c : IsLocalRing.ResidueField O, algebraMap (IsLocalRing.ResidueField (towerRingComapBase W)) (layerResidueField W N)
          (algebraMap (IsLocalRing.ResidueField O) (IsLocalRing.ResidueField (towerRingComapBase W)) c) ∈ w) →
        (∀ a, σ a ∈ w ↔ a ∈ w) →
        twOverSet (IsLocalRing.ResidueField O) (IsLocalRing.ResidueField (towerRingComapBase W))
          {x | ∃ i, x.1 = (y i).comap (algebraMap (IsLocalRing.ResidueField (towerRingComapBase W)) (AlgebraicClosure (IsLocalRing.ResidueField W)))}
          (layerResidueField W N) w

end G
end PadicSections
