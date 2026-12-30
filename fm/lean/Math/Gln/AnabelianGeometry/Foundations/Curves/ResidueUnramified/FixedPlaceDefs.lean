import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ResidueUnramified.Defs

noncomputable section

namespace PadicSections
namespace G

open B

section Voc

variable {k₁ L A : Type} [Field k₁] [Field L] [Algebra k₁ L] [Field A] [Algebra L A] {l n : ℕ}
  {S : Fin n → HPlace k₁ L} {O : ValuationSubring k₁} {W : ValuationSubring (twT k₁ L A l (Set.range S))}

def layerFixedPlaces (N : IntermediateField L (twT k₁ L A l (Set.range S))) (σ : N ≃ₐ[L] N) :
    Set (ValuationSubring N) :=
  {v | v ≠ ⊤ ∧ (∀ c : k₁, algebraMap L N (algebraMap k₁ L c) ∈ v) ∧ ∀ a, σ a ∈ v ↔ a ∈ v}

def layerFixedPlacesOverCusp (N : IntermediateField L (twT k₁ L A l (Set.range S))) (σ : N ≃ₐ[L] N)
    (i : Fin n) : Set (ValuationSubring N) :=
  {v | v ∈ layerFixedPlaces N σ ∧ v.comap (algebraMap L N) = (S i).1}

variable [Algebra (IsLocalRing.ResidueField O) (IsLocalRing.ResidueField (towerRingComapBase W))] [Algebra (IsLocalRing.ResidueField (towerRingComapBase W)) (AlgebraicClosure (IsLocalRing.ResidueField W))]

def layerResidueFixedPlaces (N : IntermediateField L (twT k₁ L A l (Set.range S)))
    (τ : layerResidueField W N ≃ₐ[IsLocalRing.ResidueField (towerRingComapBase W)] layerResidueField W N) : Set (ValuationSubring (layerResidueField W N)) :=
  {u | u ≠ ⊤ ∧ (∀ c : IsLocalRing.ResidueField O, algebraMap (IsLocalRing.ResidueField (towerRingComapBase W)) (layerResidueField W N) (algebraMap (IsLocalRing.ResidueField O) (IsLocalRing.ResidueField (towerRingComapBase W)) c) ∈ u) ∧
    ∀ a, τ a ∈ u ↔ a ∈ u}

def layerResidueFixedPlacesOverCusp (N : IntermediateField L (twT k₁ L A l (Set.range S)))
    (τ : layerResidueField W N ≃ₐ[IsLocalRing.ResidueField (towerRingComapBase W)] layerResidueField W N) (y : Fin n → ValuationSubring (AlgebraicClosure (IsLocalRing.ResidueField W))) (i : Fin n) :
    Set (ValuationSubring (layerResidueField W N)) :=
  {u | u ∈ layerResidueFixedPlaces (O := O) N τ ∧
    u.comap (algebraMap (IsLocalRing.ResidueField (towerRingComapBase W)) (layerResidueField W N)) = (y i).comap (algebraMap (IsLocalRing.ResidueField (towerRingComapBase W)) (AlgebraicClosure (IsLocalRing.ResidueField W)))}

def layerGaloisIsoIsReduction (N : IntermediateField L (twT k₁ L A l (Set.range S)))
    (φ : (N ≃ₐ[L] N) ≃* (layerResidueField W N ≃ₐ[IsLocalRing.ResidueField (towerRingComapBase W)] layerResidueField W N)) : Prop :=
  ∀ (σ : N ≃ₐ[L] N) (a : W) (haN : (a : twT k₁ L A l (Set.range S)) ∈ N)
    (h : ((σ ⟨_, haN⟩ : N) : twT k₁ L A l (Set.range S)) ∈ W),
    ((φ σ ⟨grdOneRed W a, IntermediateField.subset_adjoin _ _ ⟨a, haN, rfl⟩⟩ : layerResidueField W N) : AlgebraicClosure (IsLocalRing.ResidueField W)) =
      grdOneRed W ⟨_, h⟩

end Voc

def LayerFixedPlaceLiesOverCusp : Prop :=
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
      ∀ σ : N ≃ₐ[L] N, σ ≠ 1 → ∀ v ∈ layerFixedPlaces N σ, ∃ i, v ∈ layerFixedPlacesOverCusp N σ i

def ReductionFixedPlacesCountEq : Prop :=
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
      ∀ φ : (N ≃ₐ[L] N) ≃* (layerResidueField W N ≃ₐ[IsLocalRing.ResidueField (towerRingComapBase W)] layerResidueField W N), layerGaloisIsoIsReduction N φ →
      ∀ σ : N ≃ₐ[L] N, σ ≠ 1 →
        (layerFixedPlaces N σ).Finite ∧ (layerResidueFixedPlaces (O := O) N (φ σ)).Finite ∧
        (layerFixedPlaces N σ).ncard = (layerResidueFixedPlaces (O := O) N (φ σ)).ncard

def ReductionFixedPlacesCountEqAtCusp : Prop :=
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
      ∀ φ : (N ≃ₐ[L] N) ≃* (layerResidueField W N ≃ₐ[IsLocalRing.ResidueField (towerRingComapBase W)] layerResidueField W N), layerGaloisIsoIsReduction N φ →
      ∀ σ : N ≃ₐ[L] N, σ ≠ 1 → ∀ i,
        (layerFixedPlacesOverCusp N σ i).ncard = (layerResidueFixedPlacesOverCusp (O := O) N (φ σ) y i).ncard

end G
end PadicSections
