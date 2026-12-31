import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.GoodReductionRankOne.LayerSubgroups
import Gln.AnabelianGeometry.Foundations.Curves.GoodReductionRankOne.FiniteLayerStatements

noncomputable section

namespace PadicSections
namespace G

open B

def NonReductionDecompositionTrivial : Prop :=
  UltralimitFunctionField.PicAll → ∀ (p l n g : ℕ), p.Prime → l.Prime → p ≠ l →
  ∀ (k₁ L A : Type) [Field k₁] [IsAlgClosed k₁] [CharP k₁ p] [Field L] [Algebra k₁ L] [Field A]
    [Algebra L A], (∃ s : Finset k₁, Algebra.IsAlgebraic (Subfield.closure (s : Set k₁)) k₁) →
  ∀ S : Fin n → HPlace k₁ L, HR.IsHyperbolicCurveData k₁ L A g S → HasCurveCyclicQuotientCounts k₁ L A l g S →
  ∀ O : ValuationSubring k₁, GrdRankOne O → HR.InO k₁ L A l S O →
  ∀ W : ValuationSubring (twT k₁ L A l (Set.range S)), TowerValuationLiesOver O W →
  ∀ N : IntermediateField L (twT k₁ L A l (Set.range S)), FiniteDimensional L N →
    ¬ isNonconstantReductionOver (grdOneIota (k₁ := k₁) N) O (W.comap N.val.toRingHom) →
    (grdOneH0 (l := l) N).relIndex ((grdOneD W ⊓ grdOneH N) ⊔ grdOneH0 (l := l) N) = 1

def LayerQuotientCardinality : Prop :=
  UltralimitFunctionField.PicAll → ∀ (p l n g : ℕ), p.Prime → l.Prime → p ≠ l →
  ∀ (k₁ L A : Type) [Field k₁] [IsAlgClosed k₁] [CharP k₁ p] [Field L] [Algebra k₁ L] [Field A]
    [Algebra L A], (∃ s : Finset k₁, Algebra.IsAlgebraic (Subfield.closure (s : Set k₁)) k₁) →
  ∀ S : Fin n → HPlace k₁ L, HR.IsHyperbolicCurveData k₁ L A g S → HasCurveCyclicQuotientCounts k₁ L A l g S →
  ∀ O : ValuationSubring k₁, GrdRankOne O → HR.InO k₁ L A l S O →
  ∀ N : IntermediateField L (twT k₁ L A l (Set.range S)), FiniteDimensional L N → ∀ gN : ℤ,
    grdOneGen (k₁ := k₁) N gN →
    (grdOneH0 (l := l) N).relIndex (grdOneH N ⊔ grdOneH0 (l := l) N) = l ^ (2 * gN.toNat)

def LayerInPositiveGenusLayer : Prop :=
  UltralimitFunctionField.PicAll → ∀ (p l n g : ℕ), p.Prime → l.Prime → p ≠ l →
  ∀ (k₁ L A : Type) [Field k₁] [IsAlgClosed k₁] [CharP k₁ p] [Field L] [Algebra k₁ L] [Field A]
    [Algebra L A], (∃ s : Finset k₁, Algebra.IsAlgebraic (Subfield.closure (s : Set k₁)) k₁) →
  ∀ S : Fin n → HPlace k₁ L, HR.IsHyperbolicCurveData k₁ L A g S → HasCurveCyclicQuotientCounts k₁ L A l g S →
  ∀ O : ValuationSubring k₁, GrdRankOne O → HR.InO k₁ L A l S O →
  ∀ N : IntermediateField L (twT k₁ L A l (Set.range S)), FiniteDimensional L N →
    ∃ N' : IntermediateField L (twT k₁ L A l (Set.range S)), FiniteDimensional L N' ∧ N ≤ N' ∧
      ∃ g' : ℤ, 1 ≤ g' ∧ grdOneGen (k₁ := k₁) N' g'

def LayerReductionGood : Prop :=
  UltralimitFunctionField.PicAll → ∀ (p l n g : ℕ), p.Prime → l.Prime → p ≠ l →
  ∀ (k₁ L A : Type) [Field k₁] [IsAlgClosed k₁] [CharP k₁ p] [Field L] [Algebra k₁ L] [Field A]
    [Algebra L A], (∃ s : Finset k₁, Algebra.IsAlgebraic (Subfield.closure (s : Set k₁)) k₁) →
  ∀ S : Fin n → HPlace k₁ L, HR.IsHyperbolicCurveData k₁ L A g S → HasCurveCyclicQuotientCounts k₁ L A l g S →
  ∀ O : ValuationSubring k₁, GrdRankOne O → HR.InO k₁ L A l S O →
  ∀ W : ValuationSubring (twT k₁ L A l (Set.range S)), TowerValuationLiesOver O W →
  ∀ N : IntermediateField L (twT k₁ L A l (Set.range S)), FiniteDimensional L N →
    isNonconstantReductionOver (grdOneIota (k₁ := k₁) N) O (W.comap N.val.toRingHom) →
    ∃ gW : ℤ, 0 ≤ gW ∧ grdOneGood (grdOneIota (k₁ := k₁) N) O (W.comap N.val.toRingHom) gW

end G
end PadicSections
