import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ResidueUnramified.FixedPlaceDefs

noncomputable section

namespace PadicSections
namespace G

open B

def GaloisValuationSubringsConjugate : Prop :=
  ∀ (F E : Type) [Field F] [Field E] [Algebra F E] [FiniteDimensional F E] [IsGalois F E]
    (v v' : ValuationSubring E), v.comap (algebraMap F E) = v'.comap (algebraMap F E) →
    ∃ g : E ≃ₐ[F] E, ∀ a, g a ∈ v' ↔ a ∈ v

def LayerResidueFiniteGalois : Prop :=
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
        FiniteDimensional (IsLocalRing.ResidueField (towerRingComapBase W)) (layerResidueField W N) ∧
          IsGalois (IsLocalRing.ResidueField (towerRingComapBase W)) (layerResidueField W N)

def CuspStabilizerMapsOntoResidue : Prop :=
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
      ∀ i, ∃ v₀ : ValuationSubring N, v₀ ≠ ⊤ ∧ (∀ c : k₁, algebraMap L N (algebraMap k₁ L c) ∈ v₀) ∧
        v₀.comap (algebraMap L N) = (S i).1 ∧
        ∀ σ : N ≃ₐ[L] N, ((∀ a, σ a ∈ v₀ ↔ a ∈ v₀) ↔
          (∀ b, φ σ b ∈ (y i).comap (layerResidueField W N).val.toRingHom ↔ b ∈ (y i).comap (layerResidueField W N).val.toRingHom))

end G
end PadicSections
