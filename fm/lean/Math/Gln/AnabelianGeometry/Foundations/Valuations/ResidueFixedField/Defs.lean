import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.SpecializationMap.GroupIsoStatements

noncomputable section

namespace PadicSections
namespace G

open B

def grdOne2T1GenM {L M : Type} [Field L] [Field M] [Algebra L M] (N : IntermediateField L M)
    (U : Subgroup (N ≃ₐ[L] N)) : IntermediateField L M :=
  (IntermediateField.fixedField U).map N.val

def FixedFieldResidueField : Prop :=
  CyclicQuotientCountsTransfer → UltralimitFunctionField.PicAll → ∀ (p l n g : ℕ), p.Prime → l.Prime → p ≠ l →
  ∀ (k₁ L A : Type) [Field k₁] [IsAlgClosed k₁] [CharP k₁ p] [Field L] [Algebra k₁ L] [Field A]
    [Algebra L A], (∃ s : Finset k₁, Algebra.IsAlgebraic (Subfield.closure (s : Set k₁)) k₁) →
  ∀ S : Fin n → HPlace k₁ L, HR.IsHyperbolicCurveData k₁ L A g S → HasCurveCyclicQuotientCounts k₁ L A l g S →
  ∀ O : ValuationSubring k₁, GrdRankOne O → HR.InO k₁ L A l S O →
  ∀ W : ValuationSubring (twT k₁ L A l (Set.range S)), ∀ hW : TowerValuationLiesOver O W, IsGaloisStableTowerValuation W →
    letI : Algebra (IsLocalRing.ResidueField O) (IsLocalRing.ResidueField (towerRingComapBase W)) := (constantResidueToBaseResidue hW).toAlgebra
    letI : Algebra (IsLocalRing.ResidueField (towerRingComapBase W)) (AlgebraicClosure (IsLocalRing.ResidueField W)) := (baseResidueToAlgebraicClosure W).toAlgebra
    ∀ N : IntermediateField L (twT k₁ L A l (Set.range S)), grdOneLayer N →
    ∀ φ : (N ≃ₐ[L] N) ≃* (layerResidueField W N ≃ₐ[IsLocalRing.ResidueField (towerRingComapBase W)] layerResidueField W N),
      (∀ (σ : N ≃ₐ[L] N) (a : W) (haN : (a : twT k₁ L A l (Set.range S)) ∈ N)
          (h : ((σ ⟨_, haN⟩ : N) : twT k₁ L A l (Set.range S)) ∈ W),
          ((φ σ ⟨grdOneRed W a, IntermediateField.subset_adjoin _ _ ⟨a, haN, rfl⟩⟩ : layerResidueField W N) :
            AlgebraicClosure (IsLocalRing.ResidueField W)) = grdOneRed W ⟨_, h⟩) →
      ∀ U : Subgroup (N ≃ₐ[L] N),
      ∀ h : valuationLiesOverAlong (grdOneIota (k₁ := k₁) (grdOne2T1GenM N U)) O
          (W.comap (grdOne2T1GenM N U).val.toRingHom),
        letI := (grdOneResHom (grdOneIota (k₁ := k₁) (grdOne2T1GenM N U)) O
          (W.comap (grdOne2T1GenM N U).val.toRingHom) h).toAlgebra
        letI : Algebra (IsLocalRing.ResidueField O) (IntermediateField.fixedField (U.map φ.toMonoidHom)) :=
          ((algebraMap (IsLocalRing.ResidueField (towerRingComapBase W)) (IntermediateField.fixedField (U.map φ.toMonoidHom))).comp
            (constantResidueToBaseResidue hW)).toAlgebra
        Nonempty (IsLocalRing.ResidueField (W.comap (grdOne2T1GenM N U).val.toRingHom) ≃ₐ[IsLocalRing.ResidueField O]
          IntermediateField.fixedField (U.map φ.toMonoidHom))

end G
end PadicSections
