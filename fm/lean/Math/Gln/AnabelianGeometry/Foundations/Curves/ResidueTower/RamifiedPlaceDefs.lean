import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ResidueTower.Defs

noncomputable section

namespace PadicSections
namespace G

open B

def layerResidueRamifiedPlaces {k₁ L A : Type} [Field k₁] [Field L] [Algebra k₁ L] [Field A] [Algebra L A] {l n : ℕ}
    {S : Fin n → HPlace k₁ L} {O : ValuationSubring k₁} (W : ValuationSubring (twT k₁ L A l (Set.range S)))
    [Algebra (IsLocalRing.ResidueField O) (IsLocalRing.ResidueField (towerRingComapBase W))] [Algebra (IsLocalRing.ResidueField (towerRingComapBase W)) (AlgebraicClosure (IsLocalRing.ResidueField W))]
    (N : IntermediateField L (twT k₁ L A l (Set.range S))) : Set (HPlace (IsLocalRing.ResidueField O) (IsLocalRing.ResidueField (towerRingComapBase W))) :=
  {x | ∃ w : ValuationSubring (layerResidueField W N), w ≠ ⊤ ∧
    w.comap (algebraMap (IsLocalRing.ResidueField (towerRingComapBase W)) (layerResidueField W N)) = x.1 ∧ galoisInertiaSet (IsLocalRing.ResidueField (towerRingComapBase W)) (layerResidueField W N) w ≠ {1}}

def AlgebraicExtensionPlaceLiesOverPlace : Prop :=
  ∀ (K E : Type) [Field K] [Field E] [Algebra K E], Algebra.IsAlgebraic K E →
    ∀ w : ValuationSubring E, w ≠ ⊤ → w.comap (algebraMap K E) ≠ ⊤

def ResidueRamifiedPlacesFiniteLe : Prop :=
  CyclicQuotientCountsTransfer → UltralimitFunctionField.PicAll → ∀ (p l n g : ℕ), p.Prime → l.Prime → p ≠ l →
  ∀ (k₁ L A : Type) [Field k₁] [IsAlgClosed k₁] [CharP k₁ p] [Field L] [Algebra k₁ L] [Field A]
    [Algebra L A], (∃ s : Finset k₁, Algebra.IsAlgebraic (Subfield.closure (s : Set k₁)) k₁) →
  ∀ S : Fin n → HPlace k₁ L, HR.IsHyperbolicCurveData k₁ L A g S → HasCurveCyclicQuotientCounts k₁ L A l g S →
  ∀ O : ValuationSubring k₁, GrdRankOne O → HR.InO k₁ L A l S O →
  ∀ W : ValuationSubring (twT k₁ L A l (Set.range S)), ∀ hW : TowerValuationLiesOver O W, IsGaloisStableTowerValuation W →
    letI : Algebra (IsLocalRing.ResidueField O) (IsLocalRing.ResidueField (towerRingComapBase W)) := (constantResidueToBaseResidue hW).toAlgebra
    letI : Algebra (IsLocalRing.ResidueField (towerRingComapBase W)) (AlgebraicClosure (IsLocalRing.ResidueField W)) := (baseResidueToAlgebraicClosure W).toAlgebra
    ∀ N : IntermediateField L (twT k₁ L A l (Set.range S)), grdOneLayer N →
      (layerResidueRamifiedPlaces (O := O) W N).Finite ∧ (layerResidueRamifiedPlaces (O := O) W N).ncard ≤ n

def ResidueRamifiedPlacesMonotone : Prop :=
  CyclicQuotientCountsTransfer → UltralimitFunctionField.PicAll → ∀ (p l n g : ℕ), p.Prime → l.Prime → p ≠ l →
  ∀ (k₁ L A : Type) [Field k₁] [IsAlgClosed k₁] [CharP k₁ p] [Field L] [Algebra k₁ L] [Field A]
    [Algebra L A], (∃ s : Finset k₁, Algebra.IsAlgebraic (Subfield.closure (s : Set k₁)) k₁) →
  ∀ S : Fin n → HPlace k₁ L, HR.IsHyperbolicCurveData k₁ L A g S → HasCurveCyclicQuotientCounts k₁ L A l g S →
  ∀ O : ValuationSubring k₁, GrdRankOne O → HR.InO k₁ L A l S O →
  ∀ W : ValuationSubring (twT k₁ L A l (Set.range S)), ∀ hW : TowerValuationLiesOver O W, IsGaloisStableTowerValuation W →
    letI : Algebra (IsLocalRing.ResidueField O) (IsLocalRing.ResidueField (towerRingComapBase W)) := (constantResidueToBaseResidue hW).toAlgebra
    letI : Algebra (IsLocalRing.ResidueField (towerRingComapBase W)) (AlgebraicClosure (IsLocalRing.ResidueField W)) := (baseResidueToAlgebraicClosure W).toAlgebra
    ∀ N N' : IntermediateField L (twT k₁ L A l (Set.range S)), grdOneLayer N → grdOneLayer N' → N ≤ N' →
      layerResidueRamifiedPlaces (O := O) W N ⊆ layerResidueRamifiedPlaces (O := O) W N'

def ExistsResidueRamifiedCountEq : Prop :=
  CyclicQuotientCountsTransfer → UltralimitFunctionField.PicAll → ∀ (p l n g : ℕ), p.Prime → l.Prime → p ≠ l →
  ∀ (k₁ L A : Type) [Field k₁] [IsAlgClosed k₁] [CharP k₁ p] [Field L] [Algebra k₁ L] [Field A]
    [Algebra L A], (∃ s : Finset k₁, Algebra.IsAlgebraic (Subfield.closure (s : Set k₁)) k₁) →
  ∀ S : Fin n → HPlace k₁ L, HR.IsHyperbolicCurveData k₁ L A g S → HasCurveCyclicQuotientCounts k₁ L A l g S →
  ∀ O : ValuationSubring k₁, GrdRankOne O → HR.InO k₁ L A l S O →
  ∀ W : ValuationSubring (twT k₁ L A l (Set.range S)), ∀ hW : TowerValuationLiesOver O W, IsGaloisStableTowerValuation W →
    letI : Algebra (IsLocalRing.ResidueField O) (IsLocalRing.ResidueField (towerRingComapBase W)) := (constantResidueToBaseResidue hW).toAlgebra
    letI : Algebra (IsLocalRing.ResidueField (towerRingComapBase W)) (AlgebraicClosure (IsLocalRing.ResidueField W)) := (baseResidueToAlgebraicClosure W).toAlgebra
    ∃ N₀ : IntermediateField L (twT k₁ L A l (Set.range S)), grdOneLayer N₀ ∧
      (layerResidueRamifiedPlaces (O := O) W N₀).ncard = n

end G
end PadicSections
