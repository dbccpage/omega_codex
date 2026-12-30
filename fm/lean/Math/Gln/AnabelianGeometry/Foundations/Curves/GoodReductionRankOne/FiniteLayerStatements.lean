import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.GoodReductionRankOne.LayerStatements

noncomputable section

namespace PadicSections
namespace G

open B

def FiniteLayerUniqueGoodReduction : Prop :=
  UltralimitFunctionField.PicAll → ∀ (p l n g : ℕ), p.Prime → l.Prime → p ≠ l →
  ∀ (k₁ L A : Type) [Field k₁] [IsAlgClosed k₁] [CharP k₁ p] [Field L] [Algebra k₁ L] [Field A]
    [Algebra L A], (∃ s : Finset k₁, Algebra.IsAlgebraic (Subfield.closure (s : Set k₁)) k₁) →
  ∀ S : Fin n → HPlace k₁ L, HR.IsHyperbolicCurveData k₁ L A g S → HasCurveCyclicQuotientCounts k₁ L A l g S →
  ∀ O : ValuationSubring k₁, GrdRankOne O → HR.InO k₁ L A l S O →
  ∀ N : IntermediateField L (twT k₁ L A l (Set.range S)), FiniteDimensional L N → ∀ gN : ℤ, 1 ≤ gN →
    grdOneGen (k₁ := k₁) N gN →
    ∃! w : ValuationSubring N, grdOneGood (grdOneIota (k₁ := k₁) N) O w gN

def StableRingGoodOnFiniteLayers : Prop :=
  UltralimitFunctionField.PicAll → ∀ (p l n g : ℕ), p.Prime → l.Prime → p ≠ l →
  ∀ (k₁ L A : Type) [Field k₁] [IsAlgClosed k₁] [CharP k₁ p] [Field L] [Algebra k₁ L] [Field A]
    [Algebra L A], (∃ s : Finset k₁, Algebra.IsAlgebraic (Subfield.closure (s : Set k₁)) k₁) →
  ∀ S : Fin n → HPlace k₁ L, HR.IsHyperbolicCurveData k₁ L A g S → HasCurveCyclicQuotientCounts k₁ L A l g S →
  ∀ O : ValuationSubring k₁, GrdRankOne O → HR.InO k₁ L A l S O →
  ∀ W : ValuationSubring (twT k₁ L A l (Set.range S)), TowerValuationLiesOver O W → IsGaloisStableTowerValuation W →
  ∀ N : IntermediateField L (twT k₁ L A l (Set.range S)), FiniteDimensional L N → ∀ gN : ℤ, grdOneGen (k₁ := k₁) N gN →
    grdOneGood (grdOneIota (k₁ := k₁) N) O (W.comap N.val.toRingHom) gN

def GoodReductionGenusSumLe : Prop :=
  UltralimitFunctionField.PicAll → ∀ (p l n g : ℕ), p.Prime → l.Prime → p ≠ l →
  ∀ (k₁ L A : Type) [Field k₁] [IsAlgClosed k₁] [CharP k₁ p] [Field L] [Algebra k₁ L] [Field A]
    [Algebra L A], (∃ s : Finset k₁, Algebra.IsAlgebraic (Subfield.closure (s : Set k₁)) k₁) →
  ∀ S : Fin n → HPlace k₁ L, HR.IsHyperbolicCurveData k₁ L A g S → HasCurveCyclicQuotientCounts k₁ L A l g S →
  ∀ O : ValuationSubring k₁, GrdRankOne O → HR.InO k₁ L A l S O →
  ∀ N : IntermediateField L (twT k₁ L A l (Set.range S)), FiniteDimensional L N → ∀ gN : ℤ, grdOneGen (k₁ := k₁) N gN →
  ∀ (m : ℕ) (w : Fin m → ValuationSubring N), Function.Injective w → ∀ gs : Fin m → ℤ,
    (∀ i, grdOneGood (grdOneIota (k₁ := k₁) N) O (w i) (gs i)) → ∑ i, gs i ≤ gN

theorem grdOne2R5_of (h : FiniteLayerUniqueGoodReduction) : GaloisLayerUniqueGoodReduction := by
  intro hP p l n g hp hl hpl k₁ L A _ _ _ _ _ _ _ hfin S hC hG O hO hIn N hN
  exact h hP p l n g hp hl hpl k₁ L A hfin S hC hG O hO hIn N hN.1

theorem grdOne2Stab_of (h : StableRingGoodOnFiniteLayers) : StableRingRestrictsToGoodReduction := by
  intro hP p l n g hp hl hpl k₁ L A _ _ _ _ _ _ _ hfin S hC hG O hO hIn W hW hS N hN gN _ hg
  exact h hP p l n g hp hl hpl k₁ L A hfin S hC hG O hO hIn W hW hS N hN.1 gN hg

end G
end PadicSections
