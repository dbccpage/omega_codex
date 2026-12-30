import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ResidueTower.RamifiedCountDefs

noncomputable section

namespace PadicSections
namespace G

open B

def galoisRamifiedPlacesBelow (K F E : Type) [Field K] [Field F] [Algebra K F] [Field E] [Algebra F E] :
    Set (HPlace K F) :=
  {x | ∃ w : ValuationSubring E, w ≠ ⊤ ∧ w.comap (algebraMap F E) = x.1 ∧ galoisInertiaSet F E w ≠ {1}}

def fixedFieldHasGenusEq (K : Type) {F E : Type} [Field K] [Field F] [Algebra K F] [Field E] [Algebra F E]
    (U : Subgroup (E ≃ₐ[F] E)) (γ : ℤ) : Prop :=
  letI : Algebra K (IntermediateField.fixedField U) :=
    ((algebraMap F (IntermediateField.fixedField U)).comp (algebraMap K F)).toAlgebra
  IsGenus K (IntermediateField.fixedField U) γ

def RamifiedCountEqOfFixedFieldGenera : Prop :=
  ∀ (p l a : ℕ), p.Prime → l.Prime → p ≠ l →
  ∀ (K F E K' F' E' : Type) [Field K] [IsAlgClosed K] [CharP K p] [Field F] [Algebra K F] [Field E]
    [Algebra F E] [FiniteDimensional F E] [IsGalois F E] [Field K'] [IsAlgClosed K'] [CharP K' p]
    [Field F'] [Algebra K' F'] [Field E'] [Algebra F' E'] [FiniteDimensional F' E'] [IsGalois F' E'],
    IsFunField K F → IsFunField K' F' → Module.finrank F E = l ^ a →
    ∀ φ : (E ≃ₐ[F] E) ≃* (E' ≃ₐ[F'] E'),
      (∀ U : Subgroup (E ≃ₐ[F] E), IsCyclic U → ∀ γ : ℤ,
        (fixedFieldHasGenusEq K U γ ↔ fixedFieldHasGenusEq K' (U.map φ.toMonoidHom) γ)) →
      (galoisRamifiedPlacesBelow K F E).ncard = (galoisRamifiedPlacesBelow K' F' E').ncard

def LayerResidueGaloisComparisonData : Prop :=
  CyclicQuotientCountsTransfer → UltralimitFunctionField.PicAll → ∀ (p l n g : ℕ), p.Prime → l.Prime → p ≠ l →
  ∀ (k₁ L A : Type) [Field k₁] [IsAlgClosed k₁] [CharP k₁ p] [Field L] [Algebra k₁ L] [Field A]
    [Algebra L A], (∃ s : Finset k₁, Algebra.IsAlgebraic (Subfield.closure (s : Set k₁)) k₁) →
  ∀ S : Fin n → HPlace k₁ L, HR.IsHyperbolicCurveData k₁ L A g S → HasCurveCyclicQuotientCounts k₁ L A l g S →
  ∀ O : ValuationSubring k₁, GrdRankOne O → HR.InO k₁ L A l S O →
  ∀ W : ValuationSubring (twT k₁ L A l (Set.range S)), ∀ hW : TowerValuationLiesOver O W, IsGaloisStableTowerValuation W →
    letI : Algebra (IsLocalRing.ResidueField O) (IsLocalRing.ResidueField (towerRingComapBase W)) := (constantResidueToBaseResidue hW).toAlgebra
    letI : Algebra (IsLocalRing.ResidueField (towerRingComapBase W)) (AlgebraicClosure (IsLocalRing.ResidueField W)) := (baseResidueToAlgebraicClosure W).toAlgebra
    ∀ N : IntermediateField L (twT k₁ L A l (Set.range S)), grdOneLayer N →
      IsAlgClosed (IsLocalRing.ResidueField O) ∧ CharP (IsLocalRing.ResidueField O) p ∧
      IsFunField k₁ L ∧ IsFunField (IsLocalRing.ResidueField O) (IsLocalRing.ResidueField (towerRingComapBase W)) ∧
      FiniteDimensional (IsLocalRing.ResidueField (towerRingComapBase W)) (layerResidueField W N) ∧
      IsGalois (IsLocalRing.ResidueField (towerRingComapBase W)) (layerResidueField W N) ∧
      (∃ a : ℕ, Module.finrank L N = l ^ a) ∧
      ∃ φ : (N ≃ₐ[L] N) ≃* (layerResidueField W N ≃ₐ[IsLocalRing.ResidueField (towerRingComapBase W)] layerResidueField W N),
        ∀ U : Subgroup (N ≃ₐ[L] N), IsCyclic U → ∀ γ : ℤ,
          (fixedFieldHasGenusEq k₁ U γ ↔ fixedFieldHasGenusEq (IsLocalRing.ResidueField O) (U.map φ.toMonoidHom) γ)

end G
end PadicSections
