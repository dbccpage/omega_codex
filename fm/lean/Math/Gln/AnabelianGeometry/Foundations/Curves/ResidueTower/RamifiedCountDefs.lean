import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ResidueTower.RamifiedPlaceDefs

noncomputable section

namespace PadicSections
namespace G

open B

def layerRamifiedPlaces {k₁ L M : Type} [Field k₁] [Field L] [Algebra k₁ L] [Field M] [Algebra L M]
    (N : IntermediateField L M) : Set (HPlace k₁ L) :=
  {x | ∃ w : ValuationSubring N, w ≠ ⊤ ∧ w.comap (algebraMap L N) = x.1 ∧ galoisInertiaSet L N w ≠ {1}}

def ExistsLayerRamifiedCountEq : Prop :=
  CyclicQuotientCountsTransfer → UltralimitFunctionField.PicAll → ∀ (p l n g : ℕ), p.Prime → l.Prime → p ≠ l →
  ∀ (k₁ L A : Type) [Field k₁] [IsAlgClosed k₁] [CharP k₁ p] [Field L] [Algebra k₁ L] [Field A]
    [Algebra L A], (∃ s : Finset k₁, Algebra.IsAlgebraic (Subfield.closure (s : Set k₁)) k₁) →
  ∀ S : Fin n → HPlace k₁ L, HR.IsHyperbolicCurveData k₁ L A g S → HasCurveCyclicQuotientCounts k₁ L A l g S →
    ∃ N₀ : IntermediateField L (twT k₁ L A l (Set.range S)), grdOneLayer N₀ ∧
      (layerRamifiedPlaces (k₁ := k₁) N₀).ncard = n

def LayerResidueRamifiedCountTransport : Prop :=
  CyclicQuotientCountsTransfer → UltralimitFunctionField.PicAll → ∀ (p l n g : ℕ), p.Prime → l.Prime → p ≠ l →
  ∀ (k₁ L A : Type) [Field k₁] [IsAlgClosed k₁] [CharP k₁ p] [Field L] [Algebra k₁ L] [Field A]
    [Algebra L A], (∃ s : Finset k₁, Algebra.IsAlgebraic (Subfield.closure (s : Set k₁)) k₁) →
  ∀ S : Fin n → HPlace k₁ L, HR.IsHyperbolicCurveData k₁ L A g S → HasCurveCyclicQuotientCounts k₁ L A l g S →
  ∀ O : ValuationSubring k₁, GrdRankOne O → HR.InO k₁ L A l S O →
  ∀ W : ValuationSubring (twT k₁ L A l (Set.range S)), ∀ hW : TowerValuationLiesOver O W, IsGaloisStableTowerValuation W →
    letI : Algebra (IsLocalRing.ResidueField O) (IsLocalRing.ResidueField (towerRingComapBase W)) := (constantResidueToBaseResidue hW).toAlgebra
    letI : Algebra (IsLocalRing.ResidueField (towerRingComapBase W)) (AlgebraicClosure (IsLocalRing.ResidueField W)) := (baseResidueToAlgebraicClosure W).toAlgebra
    ∀ N : IntermediateField L (twT k₁ L A l (Set.range S)), grdOneLayer N →
      (layerResidueRamifiedPlaces (O := O) W N).ncard = (layerRamifiedPlaces (k₁ := k₁) N).ncard

end G
end PadicSections
