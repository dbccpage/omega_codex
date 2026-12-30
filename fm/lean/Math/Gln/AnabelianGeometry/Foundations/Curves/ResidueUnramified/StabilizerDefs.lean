import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ResidueUnramified.CuspDefs

noncomputable section

namespace PadicSections
namespace G

open B

def CuspStabilizerReductionForward : Prop :=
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
      ∀ i, ∀ Wp : towerPlace k₁ L A l (Set.range S), twOverSet k₁ L {S i} _ Wp.1 →
        (∀ τ ∈ twStab Wp, stabilizesResiduePlace hSt τ (y i)) →
        ∀ σ : N ≃ₐ[L] N, (∀ a, σ a ∈ Wp.1.comap (algebraMap N (twT k₁ L A l (Set.range S))) ↔
            a ∈ Wp.1.comap (algebraMap N (twT k₁ L A l (Set.range S)))) →
          ∀ b, φ σ b ∈ (y i).comap (layerResidueField W N).val.toRingHom ↔ b ∈ (y i).comap (layerResidueField W N).val.toRingHom

def CuspStabilizerReductionBackward : Prop :=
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
      ∀ i, ∀ Wp : towerPlace k₁ L A l (Set.range S), twOverSet k₁ L {S i} _ Wp.1 →
        (∀ τ ∈ twStab Wp, stabilizesResiduePlace hSt τ (y i)) →
        ∀ σ : N ≃ₐ[L] N, (∀ b, φ σ b ∈ (y i).comap (layerResidueField W N).val.toRingHom ↔ b ∈ (y i).comap (layerResidueField W N).val.toRingHom) →
          ∀ a, σ a ∈ Wp.1.comap (algebraMap N (twT k₁ L A l (Set.range S))) ↔
            a ∈ Wp.1.comap (algebraMap N (twT k₁ L A l (Set.range S)))

end G
end PadicSections
