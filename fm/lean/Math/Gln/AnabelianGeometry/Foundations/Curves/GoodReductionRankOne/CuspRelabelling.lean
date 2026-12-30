import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.GoodReductionRankOne.ReducedTowerStatements

noncomputable section

namespace PadicSections
namespace G

open B

def ReductionIsoMapsCuspGroupsUpToPerm : Prop :=
  CyclicQuotientCountsTransfer → UltralimitFunctionField.PicAll → ∀ (p l n g : ℕ), p.Prime → l.Prime → p ≠ l →
  ∀ (k₁ L A : Type) [Field k₁] [IsAlgClosed k₁] [CharP k₁ p] [Field L] [Algebra k₁ L] [Field A]
    [Algebra L A], (∃ s : Finset k₁, Algebra.IsAlgebraic (Subfield.closure (s : Set k₁)) k₁) →
  ∀ S : Fin n → HPlace k₁ L, HR.IsHyperbolicCurveData k₁ L A g S → HasCurveCyclicQuotientCounts k₁ L A l g S →
  ∀ O : ValuationSubring k₁, GrdRankOne O → HR.InO k₁ L A l S O →
  ∀ W : ValuationSubring (twT k₁ L A l (Set.range S)), ∀ hW : TowerValuationLiesOver O W, IsGaloisStableTowerValuation W →
    letI : Algebra (IsLocalRing.ResidueField O) (IsLocalRing.ResidueField (towerRingComapBase W)) := (constantResidueToBaseResidue hW).toAlgebra
    letI : Algebra (IsLocalRing.ResidueField (towerRingComapBase W)) (AlgebraicClosure (IsLocalRing.ResidueField W)) := (baseResidueToAlgebraicClosure W).toAlgebra
    ∀ Sb : Fin n → HPlace (IsLocalRing.ResidueField O) (IsLocalRing.ResidueField (towerRingComapBase W)),
      HR.IsHyperbolicCurveData (IsLocalRing.ResidueField O) (IsLocalRing.ResidueField (towerRingComapBase W)) (AlgebraicClosure (IsLocalRing.ResidueField W)) g Sb →
      (∀ z : AlgebraicClosure (IsLocalRing.ResidueField W), z ∈ twT (IsLocalRing.ResidueField O) (IsLocalRing.ResidueField (towerRingComapBase W)) (AlgebraicClosure (IsLocalRing.ResidueField W)) l (Set.range Sb) ↔ ∃ a : W, grdOneRed W a = z) →
    ∀ be : towerGaloisGroup₂ k₁ L A l (Set.range S) ≃ₜ* towerGaloisGroup₂ (IsLocalRing.ResidueField O) (IsLocalRing.ResidueField (towerRingComapBase W)) (AlgebraicClosure (IsLocalRing.ResidueField W)) l (Set.range Sb),
      (∀ (σ : towerGaloisGroup₂ k₁ L A l (Set.range S)) (a : W) (h : σ a ∈ W) (h' : grdOneRed W a ∈ twT (IsLocalRing.ResidueField O) (IsLocalRing.ResidueField (towerRingComapBase W)) (AlgebraicClosure (IsLocalRing.ResidueField W)) l (Set.range Sb)),
          ((be σ ⟨_, h'⟩ : twT (IsLocalRing.ResidueField O) (IsLocalRing.ResidueField (towerRingComapBase W)) (AlgebraicClosure (IsLocalRing.ResidueField W)) l (Set.range Sb)) : AlgebraicClosure (IsLocalRing.ResidueField W)) = grdOneRed W ⟨σ a, h⟩) →
        ∃ π : Equiv.Perm (Fin n), ∀ (i : Fin n) (Wp : towerPlace k₁ L A l (Set.range S)), twOverSet k₁ L {S i} _ Wp.1 →
          ∃ Wq : towerPlace (IsLocalRing.ResidueField O) (IsLocalRing.ResidueField (towerRingComapBase W)) (AlgebraicClosure (IsLocalRing.ResidueField W)) l (Set.range Sb),
            twOverSet (IsLocalRing.ResidueField O) (IsLocalRing.ResidueField (towerRingComapBase W)) {Sb (π i)} _ Wq.1 ∧
            (twStab Wp).map be.toMulEquiv.toMonoidHom = twStab Wq

theorem reducedTowerOfStableRing_of_cusps_up_to_perm (ha : ResidueFieldEqReducedTower) (hb : ReductionGaloisGroupIso) (hc : ReductionIsoMapsCuspGroupsUpToPerm) :
    ReducedTowerOfStableRing := by
  intro hTr hP p l n g hp hl hpl k₁ L A _ _ _ _ _ _ _ hfin S hC hG O hO hIn W hW hS
  obtain ⟨Sb, hCb, hmem⟩ := ha hTr hP p l n g hp hl hpl k₁ L A hfin S hC hG O hO hIn W hW hS
  obtain ⟨be, heq⟩ := hb hTr hP p l n g hp hl hpl k₁ L A hfin S hC hG O hO hIn W hW hS Sb hCb hmem
  obtain ⟨π, hπ⟩ := hc hTr hP p l n g hp hl hpl k₁ L A hfin S hC hG O hO hIn W hW hS Sb hCb hmem be heq
  have hr : Set.range (Sb ∘ π) = Set.range Sb := π.surjective.range_comp Sb
  have hinj : Function.Injective (Sb ∘ π) := hCb.2.2.1.comp π.injective
  refine ⟨Sb ∘ π, ⟨hCb.1, hCb.2.1, hinj, ?_⟩, ?_, ?_⟩
  · rw [hr]; exact hCb.2.2.2
  · rw [hr]; exact hmem
  · rw [hr]; exact ⟨be, heq, hπ⟩

end G
end PadicSections
