import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.GoodReductionRankOne.UniqueGoodRingStatements

noncomputable section

namespace PadicSections
namespace G

open B

def FiniteGoodReductionsPosGenus : Prop :=
  UltralimitFunctionField.PicAll → ∀ (p l n g : ℕ), p.Prime → l.Prime → p ≠ l →
  ∀ (k₁ L A : Type) [Field k₁] [IsAlgClosed k₁] [CharP k₁ p] [Field L] [Algebra k₁ L] [Field A]
    [Algebra L A], (∃ s : Finset k₁, Algebra.IsAlgebraic (Subfield.closure (s : Set k₁)) k₁) →
  ∀ S : Fin n → HPlace k₁ L, HR.IsHyperbolicCurveData k₁ L A g S → HasCurveCyclicQuotientCounts k₁ L A l g S →
  ∀ O : ValuationSubring k₁, GrdRankOne O → HR.InO k₁ L A l S O →
  ∀ N : IntermediateField L (twT k₁ L A l (Set.range S)), FiniteDimensional L N →
    {v : ValuationSubring N | ∃ gv : ℤ, 1 ≤ gv ∧ grdOneGood (grdOneIota (k₁ := k₁) N) O v gv}.Finite

def UnramifiedKernelIndex : Prop :=
  UltralimitFunctionField.PicAll → ∀ (p l n g : ℕ), p.Prime → l.Prime → p ≠ l →
  ∀ (k₁ L A : Type) [Field k₁] [IsAlgClosed k₁] [CharP k₁ p] [Field L] [Algebra k₁ L] [Field A]
    [Algebra L A], (∃ s : Finset k₁, Algebra.IsAlgebraic (Subfield.closure (s : Set k₁)) k₁) →
  ∀ S : Fin n → HPlace k₁ L, HR.IsHyperbolicCurveData k₁ L A g S → HasCurveCyclicQuotientCounts k₁ L A l g S →
  ∀ O : ValuationSubring k₁, GrdRankOne O → HR.InO k₁ L A l S O →
  ∀ N : IntermediateField L (twT k₁ L A l (Set.range S)), FiniteDimensional L N → ∀ gN : ℤ, grdOneGen (k₁ := k₁) N gN →
    grdOneH0 (l := l) N ≤ grdOneH N ∧ (grdOneH0 (l := l) N).relIndex (grdOneH N) = l ^ (2 * gN.toNat)

def DecompositionImageWellDefined : Prop :=
  UltralimitFunctionField.PicAll → ∀ (p l n g : ℕ), p.Prime → l.Prime → p ≠ l →
  ∀ (k₁ L A : Type) [Field k₁] [IsAlgClosed k₁] [CharP k₁ p] [Field L] [Algebra k₁ L] [Field A]
    [Algebra L A], (∃ s : Finset k₁, Algebra.IsAlgebraic (Subfield.closure (s : Set k₁)) k₁) →
  ∀ S : Fin n → HPlace k₁ L, HR.IsHyperbolicCurveData k₁ L A g S → HasCurveCyclicQuotientCounts k₁ L A l g S →
  ∀ O : ValuationSubring k₁, GrdRankOne O → HR.InO k₁ L A l S O →
  ∀ N : IntermediateField L (twT k₁ L A l (Set.range S)), FiniteDimensional L N →
  ∀ W W' : ValuationSubring (twT k₁ L A l (Set.range S)), TowerValuationLiesOver O W → TowerValuationLiesOver O W' →
    W.comap N.val.toRingHom = W'.comap N.val.toRingHom →
    (grdOneD W ⊓ grdOneH N) ⊔ grdOneH0 (l := l) N = (grdOneD W' ⊓ grdOneH N) ⊔ grdOneH0 (l := l) N

def LayerTwoFieldBound : Prop :=
  UltralimitFunctionField.PicAll → ∀ (p l n g : ℕ), p.Prime → l.Prime → p ≠ l →
  ∀ (k₁ L A : Type) [Field k₁] [IsAlgClosed k₁] [CharP k₁ p] [Field L] [Algebra k₁ L] [Field A]
    [Algebra L A], (∃ s : Finset k₁, Algebra.IsAlgebraic (Subfield.closure (s : Set k₁)) k₁) →
  ∀ S : Fin n → HPlace k₁ L, HR.IsHyperbolicCurveData k₁ L A g S → HasCurveCyclicQuotientCounts k₁ L A l g S →
  ∀ O : ValuationSubring k₁, GrdRankOne O → HR.InO k₁ L A l S O →
  ∀ N : IntermediateField L (twT k₁ L A l (Set.range S)), FiniteDimensional L N → ∀ gN : ℤ, grdOneGen (k₁ := k₁) N gN →
  ∀ (m : ℕ) (w : Fin m → ValuationSubring N) (gs : Fin m → ℤ), Function.Injective w →
    (∀ i, 1 ≤ gs i ∧ grdOneGood (grdOneIota (k₁ := k₁) N) O (w i) (gs i)) →
    (∀ (v : ValuationSubring N) (gv : ℤ), 1 ≤ gv → grdOneGood (grdOneIota (k₁ := k₁) N) O v gv →
      ∃ i, w i = v) →
    ∃ be : ℕ, ∑ i, gs i + be ≤ gN ∧
      (grdOneH0 (l := l) N ⊔ ⨆ (W : ValuationSubring (twT k₁ L A l (Set.range S)))
      (_ : ∃ gW : ℤ, 1 ≤ gW ∧ grdOneGood (grdOneIota (k₁ := k₁) N) O (W.comap N.val.toRingHom) gW),
      grdOneD W ⊓ grdOneH N).relIndex (grdOneH N) ≤ l ^ be

theorem valuationLiesOverAlong_of_restriction {k₁ L A : Type} [Field k₁] [Field L] [Algebra k₁ L] [Field A] [Algebra L A]
    {l n : ℕ} {S : Fin n → HPlace k₁ L} {O : ValuationSubring k₁}
    {N : IntermediateField L (twT k₁ L A l (Set.range S))} {W : ValuationSubring (twT k₁ L A l (Set.range S))}
    (h : valuationLiesOverAlong (grdOneIota (k₁ := k₁) N) O (W.comap N.val.toRingHom)) : TowerValuationLiesOver O W :=
  fun c => h c

theorem ringOverBase_comm {k₁ L A : Type} [Field k₁] [Field L] [Algebra k₁ L] [Field A] [Algebra L A]
    {l n : ℕ} {S : Fin n → HPlace k₁ L} (N : IntermediateField L (twT k₁ L A l (Set.range S))) :
    ∀ a ∈ grdOneH N, ∀ b ∈ grdOneH N, a * b * a⁻¹ * b⁻¹ ∈ grdOneH0 (l := l) N := by
  intro a ha b hb
  apply Subgroup.le_topologicalClosure
  apply Subgroup.subset_closure
  exact Or.inl (Or.inr ⟨a, ha, b, hb, rfl⟩)

end G
end PadicSections
