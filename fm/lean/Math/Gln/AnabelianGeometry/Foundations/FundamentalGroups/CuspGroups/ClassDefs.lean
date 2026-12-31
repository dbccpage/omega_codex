import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.CuspGroups.FiniteLevelDefs
import Gln.AnabelianGeometry.Foundations.Curves.GoodReductionRankOne.LayerStatements

noncomputable section

namespace PadicSections
namespace G

open B

section Voc

variable (k L A : Type) [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A] (l : ℕ)
  (S : Set (HPlace k L))

def CuspPlace : Type := {W : towerPlace k L A l S // twOverSet k L S _ W.1}

variable {k L A l S}

def cuspPlaceConjugate (H : Subgroup (towerGaloisGroup₂ k L A l S)) (W W' : CuspPlace k L A l S) : Prop :=
  ∃ σ ∈ H, W'.1 = ConjugatePlaceStabilizer.placeComap σ W.1

def fixedCuspClassCount (H X : Subgroup (towerGaloisGroup₂ k L A l S)) : ℕ :=
  Nat.card {c : Quot (cuspPlaceConjugate H) // ∃ W : CuspPlace k L A l S, Quot.mk _ W = c ∧ X ≤ twStab W.1 ⊔ H}

end Voc

def HurwitzCyclicLayerStep : Prop :=
  ∀ (k L A : Type) [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A] (l n g : ℕ),
    IsAlgClosed k → l.Prime → (l : k) ≠ 0 →
  ∀ S : Fin n → HPlace k L, HR.IsHyperbolicCurveData k L A g S →
  ∀ H : Subgroup (towerGaloisGroup₂ k L A l (Set.range S)), IsOpen (H : Set (towerGaloisGroup₂ k L A l (Set.range S))) →
    H.Normal → ∀ x : towerGaloisGroup₂ k L A l (Set.range S), x ∉ H →
  ∀ gX gX' : ℤ, grdOneGen (k₁ := k) (IntermediateField.fixedField (Subgroup.closure {x} ⊔ H)) gX →
    grdOneGen (k₁ := k) (IntermediateField.fixedField (Subgroup.closure {x ^ l} ⊔ H)) gX' →
    2 * gX' - 2 = (l : ℤ) * (2 * gX - 2) + ((l : ℤ) - 1) * (fixedCuspClassCount H (Subgroup.closure {x} ⊔ H) : ℤ)

def HurwitzFixedPointFormula : Prop :=
  ∀ (k L A : Type) [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A] (l n g : ℕ),
    IsAlgClosed k → l.Prime → (l : k) ≠ 0 →
  ∀ S : Fin n → HPlace k L, HR.IsHyperbolicCurveData k L A g S →
  ∀ H : Subgroup (towerGaloisGroup₂ k L A l (Set.range S)), IsOpen (H : Set (towerGaloisGroup₂ k L A l (Set.range S))) →
    H.Normal → ∀ x : towerGaloisGroup₂ k L A l (Set.range S),
  ∀ gN gU : ℤ, grdOneGen (k₁ := k) (IntermediateField.fixedField H) gN →
    grdOneGen (k₁ := k) (IntermediateField.fixedField (Subgroup.closure {x} ⊔ H)) gU →
    2 * gN - 2 = (H.relIndex (Subgroup.closure {x} ⊔ H) : ℤ) * (2 * gU - 2) +
      ∑ a ∈ Finset.Ico 1 (H.relIndex (Subgroup.closure {x} ⊔ H)),
        (fixedCuspClassCount H (Subgroup.closure {x ^ a} ⊔ H) : ℤ)

def OpenSubgroupLayerHasGenus : Prop :=
  ∀ (k L A : Type) [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A] (l n g : ℕ),
    IsAlgClosed k → l.Prime → (l : k) ≠ 0 →
  ∀ S : Fin n → HPlace k L, HR.IsHyperbolicCurveData k L A g S →
  ∀ X : Subgroup (towerGaloisGroup₂ k L A l (Set.range S)), IsOpen (X : Set (towerGaloisGroup₂ k L A l (Set.range S))) →
    ∃ gX : ℤ, grdOneGen (k₁ := k) (IntermediateField.fixedField X) gX

def CuspGroupCyclicModOpen : Prop :=
  ∀ (k L A : Type) [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A] (l n g : ℕ),
    IsAlgClosed k → l.Prime → (l : k) ≠ 0 →
  ∀ S : Fin n → HPlace k L, HR.IsHyperbolicCurveData k L A g S →
  ∀ H : Subgroup (towerGaloisGroup₂ k L A l (Set.range S)), IsOpen (H : Set (towerGaloisGroup₂ k L A l (Set.range S))) →
    H.Normal → ∀ W : towerPlace k L A l (Set.range S), twOverSet k L (Set.range S) _ W.1 →
    ∃ x, twStab W ⊔ H = Subgroup.closure {x} ⊔ H

def FiniteCuspClasses : Prop :=
  ∀ (k L A : Type) [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A] (l n g : ℕ),
    IsAlgClosed k → l.Prime → (l : k) ≠ 0 →
  ∀ S : Fin n → HPlace k L, HR.IsHyperbolicCurveData k L A g S →
  ∀ H : Subgroup (towerGaloisGroup₂ k L A l (Set.range S)), IsOpen (H : Set (towerGaloisGroup₂ k L A l (Set.range S))) →
    H.Normal → Finite (Quot (cuspPlaceConjugate H))

def ResidueFieldAlgClosedCharP : Prop :=
  ∀ (p : ℕ) (k₁ : Type) [Field k₁] [IsAlgClosed k₁] [CharP k₁ p], p.Prime →
  ∀ O : ValuationSubring k₁, GrdRankOne O →
    IsAlgClosed (IsLocalRing.ResidueField O) ∧ CharP (IsLocalRing.ResidueField O) p

def LayerGeneraEqual : Prop :=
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
        ∀ X : Subgroup (towerGaloisGroup₂ k₁ L A l (Set.range S)), IsOpen (X : Set (towerGaloisGroup₂ k₁ L A l (Set.range S))) →
        ∀ gX : ℤ, grdOneGen (k₁ := k₁) (IntermediateField.fixedField X) gX →
          grdOneGen (k₁ := IsLocalRing.ResidueField O) (IntermediateField.fixedField (X.comap ρ)) gX

def OrbitsMatchByStabilizers : Prop :=
  ∀ (G : Type) [Group G] (K : Subgroup G), K.FiniteIndex → K.Normal →
  ∀ (Q Q' : Type) [MulAction G Q] [MulAction G Q'] [Finite Q] [Finite Q'] (n : ℕ)
    (c : Q → Fin n) (c' : Q' → Fin n),
    (∀ i, ∃ q, c q = i) → (∀ i, ∃ q, c' q = i) →
    (∀ q q₁ : Q, c q = c q₁ ↔ ∃ σ : G, σ • q = q₁) → (∀ q q₁ : Q', c' q = c' q₁ ↔ ∃ σ : G, σ • q = q₁) →
    (∀ q : Q, K ≤ MulAction.stabilizer G q) → (∀ q : Q', K ≤ MulAction.stabilizer G q) →
    (∀ q : Q, ∃ x, MulAction.stabilizer G q = Subgroup.closure {x} ⊔ K) →
    (∀ q : Q', ∃ x, MulAction.stabilizer G q = Subgroup.closure {x} ⊔ K) →
    (∀ x : G, x ∉ K → Nat.card {q : Q // Subgroup.closure {x} ⊔ K ≤ MulAction.stabilizer G q} =
      Nat.card {q : Q' // Subgroup.closure {x} ⊔ K ≤ MulAction.stabilizer G q}) →
    ∀ i, ∃ j, ∀ q : Q, c q = i → ∃ q₁ : Q', c' q₁ = j ∧ MulAction.stabilizer G q₁ = MulAction.stabilizer G q

end G
end PadicSections
