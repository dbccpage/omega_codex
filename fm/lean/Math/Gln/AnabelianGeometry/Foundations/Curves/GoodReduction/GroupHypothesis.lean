import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.GoodReduction.Statement

noncomputable section

namespace PadicSections
namespace G

open B

def HasCurveCyclicQuotientCounts (k L A : Type) [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A] (l : ℕ) {n : ℕ}
    (g : ℕ) (S : Fin n → HPlace k L) : Prop :=
  (∀ H : Subgroup (towerGaloisGroup₂ k L A l (Set.range S)), IsOpen (H : Set (towerGaloisGroup₂ k L A l (Set.range S))) →
    Nat.card {f : H →* Multiplicative (ZMod l) | IsOpen (f.ker : Set H)} =
      l ^ (((if n = 0 then 2 else 1 : ℤ) + (H.index : ℤ) * (2 * (g : ℤ) - 2 + n)).toNat)) ∧
  (∀ W : towerPlace k L A l (Set.range S), twOverSet k L (Set.range S) _ W.1 →
    (twStab W : Set (towerGaloisGroup₂ k L A l (Set.range S))).Infinite) ∧
  ∀ W W' : towerPlace k L A l (Set.range S), twOverSet k L (Set.range S) _ W.1 →
    twOverSet k L (Set.range S) _ W'.1 → W ≠ W' → twStab W ⊓ twStab W' = ⊥

def CyclicQuotientCountsTransfer : Prop :=
  ∀ (k L A k' L' A' : Type) [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A] [Field k']
    [Field L'] [Algebra k' L'] [Field A'] [Algebra L' A'] (l n g : ℕ) (S : Fin n → HPlace k L)
    (S' : Fin n → HPlace k' L'), HR.IsHyperbolicCurveData k L A g S → HR.IsHyperbolicCurveData k' L' A' g S' →
    ∀ e : towerGaloisGroup₂ k L A l (Set.range S) ≃ₜ* towerGaloisGroup₂ k' L' A' l (Set.range S'),
    (∀ i, ∃ W : towerPlace k L A l (Set.range S), twOverSet k L {S i} _ W.1 ∧
      ∃ W' : towerPlace k' L' A' l (Set.range S'), twOverSet k' L' {S' i} _ W'.1 ∧
        (twStab W).map e.toMulEquiv.toMonoidHom = twStab W') →
    HasCurveCyclicQuotientCounts k L A l g S → HasCurveCyclicQuotientCounts k' L' A' l g S'

def TowerGoodReductionWithCounts : Prop :=
  ∀ (p l n g : ℕ), p.Prime → l.Prime → p ≠ l →
  ∀ (k₁ L A : Type) [Field k₁] [IsAlgClosed k₁] [CharP k₁ p] [Field L] [Algebra k₁ L] [Field A]
    [Algebra L A], (∃ s : Finset k₁, Algebra.IsAlgebraic (Subfield.closure (s : Set k₁)) k₁) →
  ∀ S : Fin n → HPlace k₁ L, HR.IsHyperbolicCurveData k₁ L A g S → HasCurveCyclicQuotientCounts k₁ L A l g S →
  ∀ O : ValuationSubring k₁, HR.InO k₁ L A l S O → TowerHasGoodReductionAt l n g k₁ L A S O

def RankOneTowerGoodReduction : Prop :=
  ∀ (p l n g : ℕ), p.Prime → l.Prime → p ≠ l →
  ∀ (k₁ L A : Type) [Field k₁] [IsAlgClosed k₁] [CharP k₁ p] [Field L] [Algebra k₁ L] [Field A]
    [Algebra L A], (∃ s : Finset k₁, Algebra.IsAlgebraic (Subfield.closure (s : Set k₁)) k₁) →
  ∀ S : Fin n → HPlace k₁ L, HR.IsHyperbolicCurveData k₁ L A g S → HasCurveCyclicQuotientCounts k₁ L A l g S →
  ∀ O : ValuationSubring k₁, GrdRankOne O → HR.InO k₁ L A l S O → TowerHasGoodReductionAt l n g k₁ L A S O

def TowerGoodReductionOfRankOne : Prop := RankOneTowerGoodReduction → TowerGoodReductionWithCounts

def RankOneGoodReductionOfPicTorsion : Prop := UltralimitFunctionField.PicAll → RankOneTowerGoodReduction

theorem towerGoodReductionWithCounts_of_picTorsion_of_rankOne (hp : UltralimitFunctionField.PicAll) (h1 : RankOneGoodReductionOfPicTorsion) (hr : TowerGoodReductionOfRankOne) : TowerGoodReductionWithCounts := hr (h1 hp)

end G
end PadicSections
