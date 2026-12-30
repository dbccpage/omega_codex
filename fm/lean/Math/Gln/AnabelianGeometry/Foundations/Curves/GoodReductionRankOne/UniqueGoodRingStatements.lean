import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.GoodReductionRankOne.LayerSubgroups
import Gln.AnabelianGeometry.Foundations.Curves.GoodReductionRankOne.FiniteLayerStatements

noncomputable section

namespace PadicSections
namespace G

open B

def UnramifiedLayerFinite : Prop :=
  UltralimitFunctionField.PicAll → ∀ (p l n g : ℕ), p.Prime → l.Prime → p ≠ l →
  ∀ (k₁ L A : Type) [Field k₁] [IsAlgClosed k₁] [CharP k₁ p] [Field L] [Algebra k₁ L] [Field A]
    [Algebra L A], (∃ s : Finset k₁, Algebra.IsAlgebraic (Subfield.closure (s : Set k₁)) k₁) →
  ∀ S : Fin n → HPlace k₁ L, HR.IsHyperbolicCurveData k₁ L A g S → HasCurveCyclicQuotientCounts k₁ L A l g S →
  ∀ O : ValuationSubring k₁, GrdRankOne O → HR.InO k₁ L A l S O →
  ∀ N : IntermediateField L (twT k₁ L A l (Set.range S)), FiniteDimensional L N →
    N ≤ IntermediateField.fixedField (grdOneH0 (l := l) N) ∧ FiniteDimensional L (IntermediateField.fixedField (grdOneH0 (l := l) N))

def UnramifiedLayerHurwitz : Prop :=
  UltralimitFunctionField.PicAll → ∀ (p l n g : ℕ), p.Prime → l.Prime → p ≠ l →
  ∀ (k₁ L A : Type) [Field k₁] [IsAlgClosed k₁] [CharP k₁ p] [Field L] [Algebra k₁ L] [Field A]
    [Algebra L A], (∃ s : Finset k₁, Algebra.IsAlgebraic (Subfield.closure (s : Set k₁)) k₁) →
  ∀ S : Fin n → HPlace k₁ L, HR.IsHyperbolicCurveData k₁ L A g S → HasCurveCyclicQuotientCounts k₁ L A l g S →
  ∀ O : ValuationSubring k₁, GrdRankOne O → HR.InO k₁ L A l S O →
  ∀ N : IntermediateField L (twT k₁ L A l (Set.range S)), FiniteDimensional L N → ∀ gN : ℤ, grdOneGen (k₁ := k₁) N gN →
    grdOneGen (k₁ := k₁) (IntermediateField.fixedField (grdOneH0 (l := l) N)) ((l : ℤ) ^ (2 * gN.toNat) * (gN - 1) + 1)

def GoodRingsAboveInUnramifiedLayer : Prop :=
  UltralimitFunctionField.PicAll → ∀ (p l n g : ℕ), p.Prime → l.Prime → p ≠ l →
  ∀ (k₁ L A : Type) [Field k₁] [IsAlgClosed k₁] [CharP k₁ p] [Field L] [Algebra k₁ L] [Field A]
    [Algebra L A], (∃ s : Finset k₁, Algebra.IsAlgebraic (Subfield.closure (s : Set k₁)) k₁) →
  ∀ S : Fin n → HPlace k₁ L, HR.IsHyperbolicCurveData k₁ L A g S → HasCurveCyclicQuotientCounts k₁ L A l g S →
  ∀ O : ValuationSubring k₁, GrdRankOne O → HR.InO k₁ L A l S O →
  ∀ N : IntermediateField L (twT k₁ L A l (Set.range S)), FiniteDimensional L N → ∀ hle : N ≤ IntermediateField.fixedField (grdOneH0 (l := l) N),
  ∀ gN : ℤ, grdOneGen (k₁ := k₁) N gN → ∀ (v : ValuationSubring N) (gv : ℤ),
    grdOneGood (grdOneIota (k₁ := k₁) N) O v gv →
    Nat.card {u : ValuationSubring (IntermediateField.fixedField (grdOneH0 (l := l) N)) // u.comap (IntermediateField.inclusion hle).toRingHom = v} =
      l ^ (2 * (gN - gv)).toNat ∧
    ∀ u : ValuationSubring (IntermediateField.fixedField (grdOneH0 (l := l) N)), u.comap (IntermediateField.inclusion hle).toRingHom = v →
      grdOneGood (grdOneIota (k₁ := k₁) (IntermediateField.fixedField (grdOneH0 (l := l) N))) O u ((l : ℤ) ^ (2 * gv.toNat) * (gv - 1) + 1)

def GoodRingBelowUnramifiedLayer : Prop :=
  UltralimitFunctionField.PicAll → ∀ (p l n g : ℕ), p.Prime → l.Prime → p ≠ l →
  ∀ (k₁ L A : Type) [Field k₁] [IsAlgClosed k₁] [CharP k₁ p] [Field L] [Algebra k₁ L] [Field A]
    [Algebra L A], (∃ s : Finset k₁, Algebra.IsAlgebraic (Subfield.closure (s : Set k₁)) k₁) →
  ∀ S : Fin n → HPlace k₁ L, HR.IsHyperbolicCurveData k₁ L A g S → HasCurveCyclicQuotientCounts k₁ L A l g S →
  ∀ O : ValuationSubring k₁, GrdRankOne O → HR.InO k₁ L A l S O →
  ∀ N : IntermediateField L (twT k₁ L A l (Set.range S)), FiniteDimensional L N → ∀ hle : N ≤ IntermediateField.fixedField (grdOneH0 (l := l) N),
  ∀ (u : ValuationSubring (IntermediateField.fixedField (grdOneH0 (l := l) N))) (h : ℤ), grdOneGood (grdOneIota (k₁ := k₁) (IntermediateField.fixedField (grdOneH0 (l := l) N))) O u h →
    ∃ gv : ℤ, grdOneGood (grdOneIota (k₁ := k₁) N) O (u.comap (IntermediateField.inclusion hle).toRingHom) gv

theorem grdOne2R5_genus_unique {K F : Type} [Field K] [Field F] [Algebra K F] {g g' : ℤ}
    (h : IsGenus K F g) (h' : IsGenus K F g') : g = g' := by
  obtain ⟨D, hD⟩ := h.2
  obtain ⟨D', hD'⟩ := h'.2
  have a := (h.1 D').2
  have b := (h'.1 D).2
  omega

theorem grdOne2R5_good_unique {k₁ F : Type} [Field k₁] [Field F] {ι : k₁ →+* F}
    {O : ValuationSubring k₁} {w : ValuationSubring F} {g g' : ℤ}
    (h : grdOneGood ι O w g) (h' : grdOneGood ι O w g') : g = g' := by
  obtain ⟨h1, -, hg⟩ := h
  obtain ⟨h2, -, hg'⟩ := h'
  letI := (grdOneResHom ι O w h1).toAlgebra
  exact grdOne2R5_genus_unique hg hg'

end G
end PadicSections
