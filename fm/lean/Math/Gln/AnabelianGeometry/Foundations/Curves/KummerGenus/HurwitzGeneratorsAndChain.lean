import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.KummerGenus.GenusFromChain

noncomputable section

namespace PadicSections
namespace G

open B

def kummerLayer {L M : Type} [Field L] [Field M] [Algebra L M] (N : IntermediateField L M) {m : ℕ}
    (y : Fin m → M) (i : ℕ) : IntermediateField L M :=
  N ⊔ IntermediateField.adjoin L (y '' {j | (j : ℕ) < i})

def HasDivisibleDivisor {k₁ L M : Type} [Field k₁] [Field L] [Algebra k₁ L] [Field M] [Algebra L M]
    (l : ℕ) (E : IntermediateField L M) (f : Eˣ) : Prop :=
  letI := (grdOneIota (k₁ := k₁) E).toAlgebra
  ∃ D : HDiv k₁ E, IsDivOf k₁ E (f : E) D ∧ ∀ V, (l : ℤ) ∣ D V

def KummerCoverGenerators : Prop :=
  UltralimitFunctionField.PicAll → ∀ (p l n g : ℕ), p.Prime → l.Prime → p ≠ l →
  ∀ (k₁ L A : Type) [Field k₁] [IsAlgClosed k₁] [CharP k₁ p] [Field L] [Algebra k₁ L] [Field A]
    [Algebra L A], (∃ s : Finset k₁, Algebra.IsAlgebraic (Subfield.closure (s : Set k₁)) k₁) →
  ∀ S : Fin n → HPlace k₁ L, HR.IsHyperbolicCurveData k₁ L A g S → HasCurveCyclicQuotientCounts k₁ L A l g S →
  ∀ O : ValuationSubring k₁, GrdRankOne O → HR.InO k₁ L A l S O →
  ∀ N : IntermediateField L (twT k₁ L A l (Set.range S)), FiniteDimensional L N → ∀ gN : ℤ, grdOneGen (k₁ := k₁) N gN →
    ∃ (y : Fin (2 * gN.toNat) → twT k₁ L A l (Set.range S)) (f : Fin (2 * gN.toNat) → Nˣ),
      (∀ i, y i ^ l = ((f i : N) : twT k₁ L A l (Set.range S))) ∧
      (∀ i, HasDivisibleDivisor (k₁ := k₁) l N (f i)) ∧
      (∀ c : Fin (2 * gN.toNat) → ℕ, (∏ i, f i ^ c i) ∈ twPow N l → ∀ i, l ∣ c i) ∧
      kummerLayer N y (2 * gN.toNat) = IntermediateField.fixedField (grdOneH0 (l := l) N)

def UnramifiedKummerChain : Prop :=
  ∀ (p l : ℕ), p.Prime → l.Prime → p ≠ l →
  ∀ (k₁ L M : Type) [Field k₁] [IsAlgClosed k₁] [CharP k₁ p] [Field L] [Algebra k₁ L] [Field M]
    [Algebra L M] (N : IntermediateField L M), IsLayerFunctionField (k₁ := k₁) N →
  ∀ (m : ℕ) (y : Fin m → M) (f : Fin m → Nˣ), (∀ i, y i ^ l = ((f i : N) : M)) →
    (∀ i, HasDivisibleDivisor (k₁ := k₁) l N (f i)) →
    (∀ c : Fin m → ℕ, (∏ i, f i ^ c i) ∈ twPow N l → ∀ i, l ∣ c i) →
    ∀ i < m, IsUnramifiedKummerStep (k₁ := k₁) l (kummerLayer N y i) (kummerLayer N y (i + 1))

theorem unramifiedLayerKummerChain_of_generators (hG : KummerCoverGenerators) (hC : UnramifiedKummerChain) :
    UnramifiedLayerKummerChain := by
  intro hPic p l n g hp hl hpl k₁ L A _ _ _ _ _ _ _ hs S hCu hGr O hO hIn N hN gN hgN
  obtain ⟨y, f, hy, hd, hind, htop⟩ :=
    hG hPic p l n g hp hl hpl k₁ L A hs S hCu hGr O hO hIn N hN gN hgN
  have hFN : IsLayerFunctionField (k₁ := k₁) N := by
    letI := (grdOneIota (k₁ := k₁) N).toAlgebra
    haveI : IsScalarTower k₁ L N := IsScalarTower.of_algebraMap_eq' rfl
    exact isFunField_of_finiteDimensional₅ (k := k₁) (F := L) hCu.1
  refine ⟨kummerLayer N y, ?_, htop, hC p l hp hl hpl k₁ L _ N hFN _ y f hy hd hind⟩
  simp [kummerLayer]

theorem unramifiedLayerHurwitz_of_generators_of_chain (hG : KummerCoverGenerators) (hC : UnramifiedKummerChain) : UnramifiedLayerHurwitz :=
  unramifiedLayerHurwitz_of_kummer_chain (unramifiedLayerKummerChain_of_generators hG hC)

end G
end PadicSections
