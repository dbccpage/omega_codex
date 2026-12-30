import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.CuspGroups.Defs

noncomputable section

namespace PadicSections
namespace G

open B

def CuspGroupReductionFiniteLevel : Prop :=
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
      ∀ hin : (∀ a : W, grdOneRed W a ∈ twT (IsLocalRing.ResidueField O) (IsLocalRing.ResidueField (towerRingComapBase W)) (AlgebraicClosure (IsLocalRing.ResidueField W)) l (Set.range Sb)),
    ∀ ρ : towerGaloisGroup₂ (IsLocalRing.ResidueField O) (IsLocalRing.ResidueField (towerRingComapBase W)) (AlgebraicClosure (IsLocalRing.ResidueField W)) l (Set.range Sb) →* towerGaloisGroup₂ k₁ L A l (Set.range S), Continuous ρ → Function.Surjective ρ →
      (∀ (τ : towerGaloisGroup₂ (IsLocalRing.ResidueField O) (IsLocalRing.ResidueField (towerRingComapBase W)) (AlgebraicClosure (IsLocalRing.ResidueField W)) l (Set.range Sb)) (a : W) (h : ρ τ a ∈ W),
        ((τ ⟨_, hin a⟩ : twT (IsLocalRing.ResidueField O) (IsLocalRing.ResidueField (towerRingComapBase W)) (AlgebraicClosure (IsLocalRing.ResidueField W)) l (Set.range Sb)) : AlgebraicClosure (IsLocalRing.ResidueField W)) = grdOneRed W ⟨ρ τ a, h⟩) →
        ∀ H : Subgroup (towerGaloisGroup₂ k₁ L A l (Set.range S)), IsOpen (H : Set (towerGaloisGroup₂ k₁ L A l (Set.range S))) → H.Normal →
        ∀ i : Fin n, ∃ j : Fin n, ∀ Wp : towerPlace k₁ L A l (Set.range S), twOverSet k₁ L {S i} _ Wp.1 →
          ∃ Wq : towerPlace (IsLocalRing.ResidueField O) (IsLocalRing.ResidueField (towerRingComapBase W)) (AlgebraicClosure (IsLocalRing.ResidueField W)) l (Set.range Sb),
            twOverSet (IsLocalRing.ResidueField O) (IsLocalRing.ResidueField (towerRingComapBase W)) {Sb j} _ Wq.1 ∧
            (twStab Wq).map ρ ⊔ H = twStab Wp ⊔ H

end G
end PadicSections
