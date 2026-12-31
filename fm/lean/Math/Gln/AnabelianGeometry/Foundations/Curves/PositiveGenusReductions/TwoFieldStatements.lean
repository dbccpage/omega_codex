import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.GoodReductionRankOne.UniqueGoodRingStatements

noncomputable section

namespace PadicSections
namespace G

open B

def grdOne2R4HeartStmts_K {k₁ L A : Type} [Field k₁] [Field L] [Algebra k₁ L] [Field A] [Algebra L A]
    {l n : ℕ} {S : Fin n → HPlace k₁ L} (O : ValuationSubring k₁)
    (N : IntermediateField L (twT k₁ L A l (Set.range S))) : Subgroup (towerGaloisGroup₂ k₁ L A l (Set.range S)) :=
  grdOneH0 (l := l) N ⊔ ⨆ (W : ValuationSubring (twT k₁ L A l (Set.range S)))
    (_ : ∃ gW : ℤ, 1 ≤ gW ∧ grdOneGood (grdOneIota (k₁ := k₁) N) O (W.comap N.val.toRingHom) gW),
    grdOneD W ⊓ grdOneH N

def FreeActionTwoFieldBound : Prop :=
  ∀ (p l : ℕ), p.Prime → l.Prime →
  ∀ (k₁ F F' : Type) [Field k₁] [IsAlgClosed k₁] [CharP k₁ p] [Field F] [Algebra k₁ F] [Field F']
    [Algebra F F'], (∃ s : Finset k₁, Algebra.IsAlgebraic (Subfield.closure (s : Set k₁)) k₁) →
    IsFunField k₁ F → FiniteDimensional F F' → IsGalois F F' →
    ∀ O : ValuationSubring k₁, GrdRankOne O →
    (∀ σ : F' ≃ₐ[F] F', σ ≠ 1 → ∀ u : ValuationSubring F',
      valuationLiesOverAlong ((algebraMap F F').comp (algebraMap k₁ F)) O u → u.comap σ.toAlgHom.toRingHom ≠ u) →
    ∀ m : ℕ, Nat.card ((F' ≃ₐ[F] F') →* Multiplicative (ZMod l)) = l ^ m →
    ∀ g : ℤ, IsGenus k₁ F g →
    ∀ (k : ℕ) (w : Fin k → ValuationSubring F) (gs : Fin k → ℤ), Function.Injective w →
      (∀ i, 1 ≤ gs i ∧ grdOneGood (algebraMap k₁ F) O (w i) (gs i)) →
      (m : ℤ) + ∑ i, gs i ≤ g

def DecompositionClosureFixedField : Prop :=
  UltralimitFunctionField.PicAll → ∀ (p l n g : ℕ), p.Prime → l.Prime → p ≠ l →
  ∀ (k₁ L A : Type) [Field k₁] [IsAlgClosed k₁] [CharP k₁ p] [Field L] [Algebra k₁ L] [Field A]
    [Algebra L A], (∃ s : Finset k₁, Algebra.IsAlgebraic (Subfield.closure (s : Set k₁)) k₁) →
  ∀ S : Fin n → HPlace k₁ L, HR.IsHyperbolicCurveData k₁ L A g S → HasCurveCyclicQuotientCounts k₁ L A l g S →
  ∀ O : ValuationSubring k₁, GrdRankOne O → HR.InO k₁ L A l S O →
  ∀ N : IntermediateField L (twT k₁ L A l (Set.range S)), FiniteDimensional L N →
    letI := (grdOneIota (k₁ := k₁) N).toAlgebra
    IsFunField k₁ N ∧ ∃ m : ℕ, (grdOne2R4HeartStmts_K (l := l) O N).relIndex (grdOneH N) = l ^ m ∧
      ∃ (F' : Type) (_ : Field F') (_ : Algebra N F'), FiniteDimensional N F' ∧ IsGalois N F' ∧
        Nat.card ((F' ≃ₐ[N] F') →* Multiplicative (ZMod l)) = l ^ m ∧
        ∀ σ : F' ≃ₐ[N] F', σ ≠ 1 → ∀ u : ValuationSubring F',
          valuationLiesOverAlong ((algebraMap N F').comp (grdOneIota (k₁ := k₁) N)) O u →
          u.comap σ.toAlgHom.toRingHom ≠ u

end G
end PadicSections
