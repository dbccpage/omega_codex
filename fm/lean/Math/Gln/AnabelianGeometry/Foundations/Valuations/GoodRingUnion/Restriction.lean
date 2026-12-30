import Mathlib
import Gln.AnabelianGeometry.Foundations.Valuations.GoodRingUnion.Assembly
import Gln.AnabelianGeometry.Foundations.Curves.GoodReductionRankOne.FiniteLayerStatements

noncomputable section

namespace PadicSections
namespace G

open B

def GoodRingExtendsToLargerLayer : Prop :=
  UltralimitFunctionField.PicAll → ∀ (p l n g : ℕ), p.Prime → l.Prime → p ≠ l →
  ∀ (k₁ L A : Type) [Field k₁] [IsAlgClosed k₁] [CharP k₁ p] [Field L] [Algebra k₁ L] [Field A]
    [Algebra L A], (∃ s : Finset k₁, Algebra.IsAlgebraic (Subfield.closure (s : Set k₁)) k₁) →
  ∀ S : Fin n → HPlace k₁ L, HR.IsHyperbolicCurveData k₁ L A g S → HasCurveCyclicQuotientCounts k₁ L A l g S →
  ∀ O : ValuationSubring k₁, GrdRankOne O → HR.InO k₁ L A l S O →
  ∀ N N' : IntermediateField L (twT k₁ L A l (Set.range S)), grdOneLayer N → grdOneLayer N' →
  ∀ h : N ≤ N', ∀ gN : ℤ, 1 ≤ gN → grdOneGen (k₁ := k₁) N gN →
  ∀ w : ValuationSubring N, grdOneGood (grdOneIota (k₁ := k₁) N) O w gN →
    ∃ u : ValuationSubring N', u.comap (IntermediateField.inclusion h).toRingHom = w ∧
      ∃ gu : ℤ, 1 ≤ gu ∧ grdOneGood (grdOneIota (k₁ := k₁) N') O u gu

theorem grdOne2UnionRes_of (hR5 : GaloisLayerUniqueGoodReduction) (hD2 : GoodReductionGenusSumLe) (hExt : GoodRingExtendsToLargerLayer) :
    GoodRingRestrictsBetweenLayers := by
  intro hP p l n g hp hl hpl k₁ L A _ _ _ _ _ _ _ hfin S hC hG O hO hIn N N' hN hN' h gN gN' hg hg' hgen hgen' w' hw'
  obtain ⟨w, hw, -⟩ := hR5 hP p l n g hp hl hpl k₁ L A hfin S hC hG O hO hIn N hN gN hg hgen
  obtain ⟨u, hu, gu, hgu, hgood⟩ := hExt hP p l n g hp hl hpl k₁ L A hfin S hC hG O hO hIn N N' hN hN' h gN hg hgen w hw
  have e : u = w' := by
    by_contra hne
    have hinj : Function.Injective ![u, w'] := by
      intro i j hij
      fin_cases i <;> fin_cases j <;> simp_all
    have := hD2 hP p l n g hp hl hpl k₁ L A hfin S hC hG O hO hIn N' hN'.1 gN' hgen' 2 ![u, w'] hinj ![gu, gN']
      (by intro i; fin_cases i <;> simpa using ‹_›)
    simp [Fin.sum_univ_two] at this
    omega
  subst e
  rw [hu]
  exact hw

end G
end PadicSections
