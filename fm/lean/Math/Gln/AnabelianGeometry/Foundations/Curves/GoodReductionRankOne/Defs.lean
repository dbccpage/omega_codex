import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.GoodReduction.GroupHypothesis

noncomputable section

namespace PadicSections
namespace G

open B

section Vocab

variable {k₁ L A : Type} [Field k₁] [Field L] [Algebra k₁ L] [Field A] [Algebra L A] {l n : ℕ}
  {S : Fin n → HPlace k₁ L}

def TowerValuationLiesOver (O : ValuationSubring k₁) (W : ValuationSubring (twT k₁ L A l (Set.range S))) : Prop :=
  ∀ c : k₁, algebraMap L _ (algebraMap k₁ L c) ∈ W ↔ c ∈ O

def IsGaloisStableTowerValuation (W : ValuationSubring (twT k₁ L A l (Set.range S))) : Prop :=
  ∀ σ : towerGaloisGroup₂ k₁ L A l (Set.range S), ∀ y, σ y ∈ W ↔ y ∈ W

end Vocab

def HasReducedTowerAt (l n g : ℕ) (k₁ L A : Type) [Field k₁] [Field L] [Algebra k₁ L] [Field A]
    [Algebra L A] (S : Fin n → HPlace k₁ L) (O : ValuationSubring k₁)
    (W : ValuationSubring (twT k₁ L A l (Set.range S))) : Prop :=
    ∃ (Lb Ab : Type) (_ : Field Lb) (_ : Field Ab) (_ : Algebra (IsLocalRing.ResidueField O) Lb)
      (_ : Algebra Lb Ab) (Sb : Fin n → HPlace (IsLocalRing.ResidueField O) Lb),
      HR.IsHyperbolicCurveData (IsLocalRing.ResidueField O) Lb Ab g Sb ∧
    ∃ r : W →+* twT (IsLocalRing.ResidueField O) Lb Ab l (Set.range Sb),
      Function.Surjective r ∧ (∀ a : W, r a = 0 ↔ W.valuation (a : twT k₁ L A l (Set.range S)) < 1) ∧
      (∀ (c : k₁) (hc : c ∈ O) (h : algebraMap L _ (algebraMap k₁ L c) ∈ W),
        r ⟨_, h⟩ = algebraMap Lb _ (algebraMap _ Lb (IsLocalRing.residue O ⟨c, hc⟩))) ∧
      (∀ (x : L) (h : algebraMap L _ x ∈ W), ∃ y : Lb, r ⟨_, h⟩ = algebraMap Lb _ y) ∧
      (∀ y : Lb, ∃ (x : L) (h : algebraMap L _ x ∈ W), r ⟨_, h⟩ = algebraMap Lb _ y) ∧
    ∃ be : towerGaloisGroup₂ k₁ L A l (Set.range S) ≃ₜ* towerGaloisGroup₂ (IsLocalRing.ResidueField O) Lb Ab l (Set.range Sb),
      (∀ (σ : towerGaloisGroup₂ k₁ L A l (Set.range S)) (a : W) (h : σ a ∈ W), r ⟨σ a, h⟩ = be σ (r a)) ∧
      ∀ (i : Fin n) (Wp : towerPlace k₁ L A l (Set.range S)), twOverSet k₁ L {S i} _ Wp.1 →
        ∃ Wq : towerPlace (IsLocalRing.ResidueField O) Lb Ab l (Set.range Sb),
          twOverSet (IsLocalRing.ResidueField O) Lb {Sb i} _ Wq.1 ∧
          (twStab Wp).map be.toMulEquiv.toMonoidHom = twStab Wq

def StableValuationExists : Prop :=
  UltralimitFunctionField.PicAll → ∀ (p l n g : ℕ), p.Prime → l.Prime → p ≠ l →
  ∀ (k₁ L A : Type) [Field k₁] [IsAlgClosed k₁] [CharP k₁ p] [Field L] [Algebra k₁ L] [Field A]
    [Algebra L A], (∃ s : Finset k₁, Algebra.IsAlgebraic (Subfield.closure (s : Set k₁)) k₁) →
  ∀ S : Fin n → HPlace k₁ L, HR.IsHyperbolicCurveData k₁ L A g S → HasCurveCyclicQuotientCounts k₁ L A l g S →
  ∀ O : ValuationSubring k₁, GrdRankOne O → HR.InO k₁ L A l S O →
  ∃ W : ValuationSubring (twT k₁ L A l (Set.range S)), TowerValuationLiesOver O W ∧ IsGaloisStableTowerValuation W

def StableValuationUnique : Prop :=
  UltralimitFunctionField.PicAll → ∀ (p l n g : ℕ), p.Prime → l.Prime → p ≠ l →
  ∀ (k₁ L A : Type) [Field k₁] [IsAlgClosed k₁] [CharP k₁ p] [Field L] [Algebra k₁ L] [Field A]
    [Algebra L A], (∃ s : Finset k₁, Algebra.IsAlgebraic (Subfield.closure (s : Set k₁)) k₁) →
  ∀ S : Fin n → HPlace k₁ L, HR.IsHyperbolicCurveData k₁ L A g S → HasCurveCyclicQuotientCounts k₁ L A l g S →
  ∀ O : ValuationSubring k₁, GrdRankOne O → HR.InO k₁ L A l S O →
  ∀ W W' : ValuationSubring (twT k₁ L A l (Set.range S)), TowerValuationLiesOver O W → IsGaloisStableTowerValuation W →
    TowerValuationLiesOver O W' → IsGaloisStableTowerValuation W' → W = W'

def StableValuationHasReducedTower : Prop :=
  CyclicQuotientCountsTransfer → UltralimitFunctionField.PicAll → ∀ (p l n g : ℕ), p.Prime → l.Prime → p ≠ l →
  ∀ (k₁ L A : Type) [Field k₁] [IsAlgClosed k₁] [CharP k₁ p] [Field L] [Algebra k₁ L] [Field A]
    [Algebra L A], (∃ s : Finset k₁, Algebra.IsAlgebraic (Subfield.closure (s : Set k₁)) k₁) →
  ∀ S : Fin n → HPlace k₁ L, HR.IsHyperbolicCurveData k₁ L A g S → HasCurveCyclicQuotientCounts k₁ L A l g S →
  ∀ O : ValuationSubring k₁, GrdRankOne O → HR.InO k₁ L A l S O →
  ∀ W : ValuationSubring (twT k₁ L A l (Set.range S)), TowerValuationLiesOver O W → IsGaloisStableTowerValuation W →
    HasReducedTowerAt l n g k₁ L A S O W

end G
end PadicSections
