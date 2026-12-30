import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.GoodReductionRankOne.LayerSubgroups

noncomputable section

namespace PadicSections
namespace G

open B

def UnramifiedKernelOpenIndex : Prop :=
  UltralimitFunctionField.PicAll → ∀ (p l n g : ℕ), p.Prime → l.Prime → p ≠ l →
  ∀ (k₁ L A : Type) [Field k₁] [IsAlgClosed k₁] [CharP k₁ p] [Field L] [Algebra k₁ L] [Field A]
    [Algebra L A], (∃ s : Finset k₁, Algebra.IsAlgebraic (Subfield.closure (s : Set k₁)) k₁) →
  ∀ S : Fin n → HPlace k₁ L, HR.IsHyperbolicCurveData k₁ L A g S → HasCurveCyclicQuotientCounts k₁ L A l g S →
  ∀ O : ValuationSubring k₁, GrdRankOne O → HR.InO k₁ L A l S O →
  ∀ N : IntermediateField L (twT k₁ L A l (Set.range S)), FiniteDimensional L N → ∀ gN : ℤ, grdOneGen (k₁ := k₁) N gN →
    IsOpen (grdOneH0 (l := l) N : Set (towerGaloisGroup₂ k₁ L A l (Set.range S))) ∧
      (grdOneH0 (l := l) N).relIndex (grdOneH N) = l ^ (2 * gN.toNat)

end G
end PadicSections
