import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.CuspPlaces.LayerDefs
import Gln.AnabelianGeometry.Foundations.Curves.FixedPlaces.HurwitzDefs
import Gln.AnabelianGeometry.Foundations.Curves.ResidueTower.Defs

noncomputable section

namespace PadicSections
namespace G

open B

def CuspGroupCyclicOnLayer : Prop :=
  ∀ (k L A : Type) [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A] (l n g : ℕ),
    IsAlgClosed k → l.Prime → (l : k) ≠ 0 →
  ∀ S : Fin n → HPlace k L, HR.IsHyperbolicCurveData k L A g S →
  ∀ Wp : towerPlace k L A l (Set.range S), twOverSet k L (Set.range S) _ Wp.1 →
  ∀ N : IntermediateField L (twT k L A l (Set.range S)), grdOneLayer N →
    ∃ σ₀ ∈ twStab Wp, ∀ τ ∈ twStab Wp, ∃ m : ℤ, ∀ x ∈ N, τ x = (σ₀ ^ m) x

def NormalLayerRestrictionFixesPlace : Prop :=
  ∀ (k L A : Type) [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A] (l : ℕ)
    (S : Set (HPlace k L)) (Wp : towerPlace k L A l S) (N : IntermediateField L (twT k L A l S))
    [Normal L N], ∀ σ ∈ twStab Wp,
    letI : Algebra k N := (grdOneIota (k₁ := k) N).toAlgebra
    (galoisFixedPlaces (K := k) (σ.restrictNormal N)).Nonempty

def LayerResidueFixedPlacesComparison : Prop :=
  CyclicQuotientCountsTransfer → UltralimitFunctionField.PicAll → ∀ (p l n g : ℕ), p.Prime → l.Prime → p ≠ l →
  ∀ (k₁ L A : Type) [Field k₁] [IsAlgClosed k₁] [CharP k₁ p] [Field L] [Algebra k₁ L] [Field A]
    [Algebra L A], (∃ s : Finset k₁, Algebra.IsAlgebraic (Subfield.closure (s : Set k₁)) k₁) →
  ∀ S : Fin n → HPlace k₁ L, HR.IsHyperbolicCurveData k₁ L A g S → HasCurveCyclicQuotientCounts k₁ L A l g S →
  ∀ O : ValuationSubring k₁, GrdRankOne O → HR.InO k₁ L A l S O →
  ∀ W : ValuationSubring (twT k₁ L A l (Set.range S)), ∀ hW : TowerValuationLiesOver O W, ∀ hSt : IsGaloisStableTowerValuation W,
    letI : Algebra (IsLocalRing.ResidueField O) (IsLocalRing.ResidueField (towerRingComapBase W)) := (constantResidueToBaseResidue hW).toAlgebra
    letI : Algebra (IsLocalRing.ResidueField (towerRingComapBase W)) (AlgebraicClosure (IsLocalRing.ResidueField W)) := (baseResidueToAlgebraicClosure W).toAlgebra
    ∀ N : IntermediateField L (twT k₁ L A l (Set.range S)), grdOneLayer N → ∀ [Normal L N],
    ∀ φ : (N ≃ₐ[L] N) ≃* (layerResidueField W N ≃ₐ[IsLocalRing.ResidueField (towerRingComapBase W)] layerResidueField W N),
      (∀ (σ : N ≃ₐ[L] N) (a : W) (haN : (a : twT k₁ L A l (Set.range S)) ∈ N)
          (h : ((σ ⟨_, haN⟩ : N) : twT k₁ L A l (Set.range S)) ∈ W),
          ((φ σ ⟨grdOneRed W a, IntermediateField.subset_adjoin _ _ ⟨a, haN, rfl⟩⟩ : layerResidueField W N) :
            AlgebraicClosure (IsLocalRing.ResidueField W)) = grdOneRed W ⟨_, h⟩) →
    ∀ Wp : towerPlace k₁ L A l (Set.range S), ∀ σ₀ ∈ twStab Wp,
      (∀ τ ∈ twStab Wp, ∃ m : ℤ, ∀ x ∈ N, τ x = (σ₀ ^ m) x) →
      letI : Algebra (IsLocalRing.ResidueField O) (layerResidueField W N) :=
        ((algebraMap (IsLocalRing.ResidueField (towerRingComapBase W)) (layerResidueField W N)).comp (constantResidueToBaseResidue hW)).toAlgebra
      ((galoisFixedPlaces (K := IsLocalRing.ResidueField O) (φ (σ₀.restrictNormal N))).Finite →
          (layerResidueStablePlaces hW hSt (twStab Wp) N).Finite) ∧
        ((galoisFixedPlaces (K := IsLocalRing.ResidueField O) (φ (σ₀.restrictNormal N))).Nonempty →
          (layerResidueStablePlaces hW hSt (twStab Wp) N).Nonempty)

end G
end PadicSections
