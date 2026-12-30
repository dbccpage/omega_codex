import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.GoodReductionRankOne.LayerDefs

noncomputable section

namespace PadicSections
namespace G

open B

section Vocab

variable {k₁ L A : Type} [Field k₁] [Field L] [Algebra k₁ L] [Field A] [Algebra L A] {l n : ℕ}
  {S : Fin n → HPlace k₁ L} {O : ValuationSubring k₁}

abbrev towerRingComapBase (W : ValuationSubring (twT k₁ L A l (Set.range S))) : ValuationSubring L :=
  W.comap (algebraMap L (twT k₁ L A l (Set.range S)))

theorem valuationLiesOverAlong_towerRingComapBase {W : ValuationSubring (twT k₁ L A l (Set.range S))} (hW : TowerValuationLiesOver O W) :
    valuationLiesOverAlong (algebraMap k₁ L) O (towerRingComapBase W) := fun c => hW c

def constantResidueToBaseResidue {W : ValuationSubring (twT k₁ L A l (Set.range S))} (hW : TowerValuationLiesOver O W) :
    IsLocalRing.ResidueField O →+* IsLocalRing.ResidueField (towerRingComapBase W) :=
  grdOneResHom (algebraMap k₁ L) O (towerRingComapBase W) (valuationLiesOverAlong_towerRingComapBase hW)

def grdOneLM (W : ValuationSubring (twT k₁ L A l (Set.range S))) :
    IsLocalRing.ResidueField (towerRingComapBase W) →+* IsLocalRing.ResidueField W :=
  grdOneResHom (algebraMap L (twT k₁ L A l (Set.range S))) (towerRingComapBase W) W (fun _ => Iff.rfl)

def baseResidueToAlgebraicClosure (W : ValuationSubring (twT k₁ L A l (Set.range S))) :
    IsLocalRing.ResidueField (towerRingComapBase W) →+* AlgebraicClosure (IsLocalRing.ResidueField W) :=
  (algebraMap (IsLocalRing.ResidueField W) (AlgebraicClosure (IsLocalRing.ResidueField W))).comp
    (grdOneLM W)

def grdOneRed (W : ValuationSubring (twT k₁ L A l (Set.range S))) (a : W) : AlgebraicClosure (IsLocalRing.ResidueField W) :=
  algebraMap (IsLocalRing.ResidueField W) (AlgebraicClosure (IsLocalRing.ResidueField W))
    (IsLocalRing.residue W a)

end Vocab

def ReducedTowerOfStableRing : Prop :=
  CyclicQuotientCountsTransfer → UltralimitFunctionField.PicAll → ∀ (p l n g : ℕ), p.Prime → l.Prime → p ≠ l →
  ∀ (k₁ L A : Type) [Field k₁] [IsAlgClosed k₁] [CharP k₁ p] [Field L] [Algebra k₁ L] [Field A]
    [Algebra L A], (∃ s : Finset k₁, Algebra.IsAlgebraic (Subfield.closure (s : Set k₁)) k₁) →
  ∀ S : Fin n → HPlace k₁ L, HR.IsHyperbolicCurveData k₁ L A g S → HasCurveCyclicQuotientCounts k₁ L A l g S →
  ∀ O : ValuationSubring k₁, GrdRankOne O → HR.InO k₁ L A l S O →
  ∀ W : ValuationSubring (twT k₁ L A l (Set.range S)), ∀ hW : TowerValuationLiesOver O W, IsGaloisStableTowerValuation W →
    letI : Algebra (IsLocalRing.ResidueField O) (IsLocalRing.ResidueField (towerRingComapBase W)) :=
      (constantResidueToBaseResidue hW).toAlgebra
    letI : Algebra (IsLocalRing.ResidueField (towerRingComapBase W)) (AlgebraicClosure (IsLocalRing.ResidueField W)) :=
      (baseResidueToAlgebraicClosure W).toAlgebra
    ∃ Sb : Fin n → HPlace (IsLocalRing.ResidueField O) (IsLocalRing.ResidueField (towerRingComapBase W)),
      HR.IsHyperbolicCurveData (IsLocalRing.ResidueField O) (IsLocalRing.ResidueField (towerRingComapBase W))
        (AlgebraicClosure (IsLocalRing.ResidueField W)) g Sb ∧
      (∀ z : AlgebraicClosure (IsLocalRing.ResidueField W),
        z ∈ twT (IsLocalRing.ResidueField O) (IsLocalRing.ResidueField (towerRingComapBase W))
          (AlgebraicClosure (IsLocalRing.ResidueField W)) l (Set.range Sb) ↔ ∃ a : W, grdOneRed W a = z) ∧
      ∃ be : towerGaloisGroup₂ k₁ L A l (Set.range S) ≃ₜ* towerGaloisGroup₂ (IsLocalRing.ResidueField O)
          (IsLocalRing.ResidueField (towerRingComapBase W)) (AlgebraicClosure (IsLocalRing.ResidueField W)) l
          (Set.range Sb),
        (∀ (σ : towerGaloisGroup₂ k₁ L A l (Set.range S)) (a : W) (h : σ a ∈ W)
          (h' : grdOneRed W a ∈ twT (IsLocalRing.ResidueField O) (IsLocalRing.ResidueField (towerRingComapBase W))
            (AlgebraicClosure (IsLocalRing.ResidueField W)) l (Set.range Sb)),
          ((be σ ⟨_, h'⟩ : twT _ _ _ l (Set.range Sb)) : AlgebraicClosure (IsLocalRing.ResidueField W)) =
            grdOneRed W ⟨σ a, h⟩) ∧
        ∀ (i : Fin n) (Wp : towerPlace k₁ L A l (Set.range S)), twOverSet k₁ L {S i} _ Wp.1 →
          ∃ Wq : towerPlace (IsLocalRing.ResidueField O) (IsLocalRing.ResidueField (towerRingComapBase W))
              (AlgebraicClosure (IsLocalRing.ResidueField W)) l (Set.range Sb),
            twOverSet (IsLocalRing.ResidueField O) (IsLocalRing.ResidueField (towerRingComapBase W)) {Sb i} _ Wq.1 ∧
            (twStab Wp).map be.toMulEquiv.toMonoidHom = twStab Wq

end G
end PadicSections
