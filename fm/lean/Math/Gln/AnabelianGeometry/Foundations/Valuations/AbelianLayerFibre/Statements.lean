import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.GoodReductionRankOne.UniqueGoodRingStatements
import Gln.AnabelianGeometry.Foundations.Curves.PositiveGenusReductions.Statements

noncomputable section

namespace PadicSections
namespace G

open B

def ExistsTowerRingOverLayerRing : Prop :=
  UltralimitFunctionField.PicAll → ∀ (p l n g : ℕ), p.Prime → l.Prime → p ≠ l →
  ∀ (k₁ L A : Type) [Field k₁] [IsAlgClosed k₁] [CharP k₁ p] [Field L] [Algebra k₁ L] [Field A]
    [Algebra L A], (∃ s : Finset k₁, Algebra.IsAlgebraic (Subfield.closure (s : Set k₁)) k₁) →
  ∀ S : Fin n → HPlace k₁ L, HR.IsHyperbolicCurveData k₁ L A g S → HasCurveCyclicQuotientCounts k₁ L A l g S →
  ∀ O : ValuationSubring k₁, GrdRankOne O → HR.InO k₁ L A l S O →
  ∀ N : IntermediateField L (twT k₁ L A l (Set.range S)), FiniteDimensional L N → ∀ hle : N ≤ IntermediateField.fixedField (grdOneH0 (l := l) N),
  ∀ (v : ValuationSubring N) (gv : ℤ), grdOneGood (grdOneIota (k₁ := k₁) N) O v gv →
    ∃ W : ValuationSubring (twT k₁ L A l (Set.range S)), TowerValuationLiesOver O W ∧
      W.comap N.val.toRingHom = v

def RingsAboveCorrespondToCosets : Prop :=
  UltralimitFunctionField.PicAll → ∀ (p l n g : ℕ), p.Prime → l.Prime → p ≠ l →
  ∀ (k₁ L A : Type) [Field k₁] [IsAlgClosed k₁] [CharP k₁ p] [Field L] [Algebra k₁ L] [Field A]
    [Algebra L A], (∃ s : Finset k₁, Algebra.IsAlgebraic (Subfield.closure (s : Set k₁)) k₁) →
  ∀ S : Fin n → HPlace k₁ L, HR.IsHyperbolicCurveData k₁ L A g S → HasCurveCyclicQuotientCounts k₁ L A l g S →
  ∀ O : ValuationSubring k₁, GrdRankOne O → HR.InO k₁ L A l S O →
  ∀ N : IntermediateField L (twT k₁ L A l (Set.range S)), FiniteDimensional L N → ∀ hle : N ≤ IntermediateField.fixedField (grdOneH0 (l := l) N),
  ∀ W : ValuationSubring (twT k₁ L A l (Set.range S)), TowerValuationLiesOver O W →
    Nat.card {u : ValuationSubring (IntermediateField.fixedField (grdOneH0 (l := l) N)) // u.comap (IntermediateField.inclusion hle).toRingHom =
        W.comap N.val.toRingHom} =
      ((grdOneD W ⊓ grdOneH N) ⊔ grdOneH0 (l := l) N).relIndex (grdOneH N)

def RingAboveGoodOfGenus : Prop :=
  UltralimitFunctionField.PicAll → ∀ (p l n g : ℕ), p.Prime → l.Prime → p ≠ l →
  ∀ (k₁ L A : Type) [Field k₁] [IsAlgClosed k₁] [CharP k₁ p] [Field L] [Algebra k₁ L] [Field A]
    [Algebra L A], (∃ s : Finset k₁, Algebra.IsAlgebraic (Subfield.closure (s : Set k₁)) k₁) →
  ∀ S : Fin n → HPlace k₁ L, HR.IsHyperbolicCurveData k₁ L A g S → HasCurveCyclicQuotientCounts k₁ L A l g S →
  ∀ O : ValuationSubring k₁, GrdRankOne O → HR.InO k₁ L A l S O →
  ∀ N : IntermediateField L (twT k₁ L A l (Set.range S)), FiniteDimensional L N → ∀ hle : N ≤ IntermediateField.fixedField (grdOneH0 (l := l) N),
  ∀ (v : ValuationSubring N) (gv : ℤ), grdOneGood (grdOneIota (k₁ := k₁) N) O v gv →
    ∀ u : ValuationSubring (IntermediateField.fixedField (grdOneH0 (l := l) N)), u.comap (IntermediateField.inclusion hle).toRingHom = v →
      grdOneGood (grdOneIota (k₁ := k₁) (IntermediateField.fixedField (grdOneH0 (l := l) N))) O u ((l : ℤ) ^ (2 * gv.toNat) * (gv - 1) + 1)

end G
end PadicSections
