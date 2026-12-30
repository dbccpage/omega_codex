import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.KummerGenus.HurwitzGeneratorsAndChain

noncomputable section

namespace PadicSections
namespace G

open B

def KummerCoverGeneratorsDegree : Prop :=
  UltralimitFunctionField.PicAll → ∀ (p l n g : ℕ), p.Prime → l.Prime → p ≠ l →
  ∀ (k₁ L A : Type) [Field k₁] [IsAlgClosed k₁] [CharP k₁ p] [Field L] [Algebra k₁ L] [Field A]
    [Algebra L A], (∃ s : Finset k₁, Algebra.IsAlgebraic (Subfield.closure (s : Set k₁)) k₁) →
  ∀ S : Fin n → HPlace k₁ L, HR.IsHyperbolicCurveData k₁ L A g S → HasCurveCyclicQuotientCounts k₁ L A l g S →
  ∀ O : ValuationSubring k₁, GrdRankOne O → HR.InO k₁ L A l S O →
  ∀ N : IntermediateField L (twT k₁ L A l (Set.range S)), FiniteDimensional L N → ∀ gN : ℤ, grdOneGen (k₁ := k₁) N gN →
    ∃ (y : Fin (2 * gN.toNat) → twT k₁ L A l (Set.range S)) (f : Fin (2 * gN.toNat) → Nˣ),
      (∀ i, y i ^ l = ((f i : N) : twT k₁ L A l (Set.range S))) ∧
      (∀ i, HasDivisibleDivisor (k₁ := k₁) l N (f i)) ∧
      N.relfinrank (kummerLayer N y (2 * gN.toNat)) = l ^ (2 * gN.toNat) ∧
      kummerLayer N y (2 * gN.toNat) = IntermediateField.fixedField (grdOneH0 (l := l) N)

def UnramifiedKummerChainDegree : Prop :=
  ∀ (p l : ℕ), p.Prime → l.Prime → p ≠ l →
  ∀ (k₁ L M : Type) [Field k₁] [IsAlgClosed k₁] [CharP k₁ p] [Field L] [Algebra k₁ L] [Field M]
    [Algebra L M], IsFunField k₁ L → ∀ N : IntermediateField L M, FiniteDimensional L N →
  ∀ (m : ℕ) (y : Fin m → M) (f : Fin m → Nˣ), (∀ i, y i ^ l = ((f i : N) : M)) →
    (∀ i, HasDivisibleDivisor (k₁ := k₁) l N (f i)) →
    N.relfinrank (kummerLayer N y m) = l ^ m →
    ∀ i < m, IsUnramifiedKummerStep (k₁ := k₁) l (kummerLayer N y i) (kummerLayer N y (i + 1))

theorem unramifiedLayerKummerChain_of_generatorsDegree (hG : KummerCoverGeneratorsDegree) (hC : UnramifiedKummerChainDegree) :
    UnramifiedLayerKummerChain := by
  intro hPic p l n g hp hl hpl k₁ L A _ _ _ _ _ _ _ hs S hCu hGr O hO hIn N hN gN hgN
  obtain ⟨y, f, hy, hd, hdeg, htop⟩ :=
    hG hPic p l n g hp hl hpl k₁ L A hs S hCu hGr O hO hIn N hN gN hgN
  refine ⟨kummerLayer N y, ?_, htop, hC p l hp hl hpl k₁ L _ hCu.1 N hN _ y f hy hd hdeg⟩
  simp [kummerLayer]

theorem unramifiedLayerHurwitz_of_generatorsDegree_of_chainDegree (hG : KummerCoverGeneratorsDegree) (hC : UnramifiedKummerChainDegree) :
    UnramifiedLayerHurwitz :=
  unramifiedLayerHurwitz_of_kummer_chain (unramifiedLayerKummerChain_of_generatorsDegree hG hC)

end G
end PadicSections
