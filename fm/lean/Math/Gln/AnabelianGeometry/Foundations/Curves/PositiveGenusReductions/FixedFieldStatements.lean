import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.PositiveGenusReductions.TwoFieldStatements
import Gln.AnabelianGeometry.Foundations.Curves.PositiveGenusReductions.Statements

noncomputable section

namespace PadicSections
namespace G

open B

def LayerIsFunFieldWithGenus : Prop :=
  UltralimitFunctionField.PicAll → ∀ (p l n g : ℕ), p.Prime → l.Prime → p ≠ l →
  ∀ (k₁ L A : Type) [Field k₁] [IsAlgClosed k₁] [CharP k₁ p] [Field L] [Algebra k₁ L] [Field A]
    [Algebra L A], (∃ s : Finset k₁, Algebra.IsAlgebraic (Subfield.closure (s : Set k₁)) k₁) →
  ∀ S : Fin n → HPlace k₁ L, HR.IsHyperbolicCurveData k₁ L A g S → HasCurveCyclicQuotientCounts k₁ L A l g S →
  ∀ O : ValuationSubring k₁, GrdRankOne O → HR.InO k₁ L A l S O →
  ∀ N : IntermediateField L (twT k₁ L A l (Set.range S)), FiniteDimensional L N →
    letI := (grdOneIota (k₁ := k₁) N).toAlgebra
    IsFunField k₁ N ∧ ∃ gN : ℤ, IsGenus k₁ N gN

def DecompositionClosureGalois : Prop :=
  UltralimitFunctionField.PicAll → ∀ (p l n g : ℕ), p.Prime → l.Prime → p ≠ l →
  ∀ (k₁ L A : Type) [Field k₁] [IsAlgClosed k₁] [CharP k₁ p] [Field L] [Algebra k₁ L] [Field A]
    [Algebra L A], (∃ s : Finset k₁, Algebra.IsAlgebraic (Subfield.closure (s : Set k₁)) k₁) →
  ∀ S : Fin n → HPlace k₁ L, HR.IsHyperbolicCurveData k₁ L A g S → HasCurveCyclicQuotientCounts k₁ L A l g S →
  ∀ O : ValuationSubring k₁, GrdRankOne O → HR.InO k₁ L A l S O →
  ∀ N : IntermediateField L (twT k₁ L A l (Set.range S)), FiniteDimensional L N →
  ∀ m : ℕ, (grdOne2R4HeartStmts_K (l := l) O N).relIndex (grdOneH N) = l ^ m →
    ∃ h : N ≤ IntermediateField.fixedField (grdOne2R4HeartStmts_K (l := l) O N),
      FiniteDimensional N (IntermediateField.extendScalars h) ∧
      IsGalois N (IntermediateField.extendScalars h) ∧
      Nat.card ((IntermediateField.extendScalars h ≃ₐ[N] IntermediateField.extendScalars h) →*
        Multiplicative (ZMod l)) = l ^ m

def FixedFieldGaloisActsFreelyOnRings : Prop :=
  UltralimitFunctionField.PicAll → ∀ (p l n g : ℕ), p.Prime → l.Prime → p ≠ l →
  ∀ (k₁ L A : Type) [Field k₁] [IsAlgClosed k₁] [CharP k₁ p] [Field L] [Algebra k₁ L] [Field A]
    [Algebra L A], (∃ s : Finset k₁, Algebra.IsAlgebraic (Subfield.closure (s : Set k₁)) k₁) →
  ∀ S : Fin n → HPlace k₁ L, HR.IsHyperbolicCurveData k₁ L A g S → HasCurveCyclicQuotientCounts k₁ L A l g S →
  ∀ O : ValuationSubring k₁, GrdRankOne O → HR.InO k₁ L A l S O →
  ∀ N : IntermediateField L (twT k₁ L A l (Set.range S)), FiniteDimensional L N →
  ∀ h : N ≤ IntermediateField.fixedField (grdOne2R4HeartStmts_K (l := l) O N),
  ∀ σ : IntermediateField.extendScalars h ≃ₐ[N] IntermediateField.extendScalars h, σ ≠ 1 →
  ∀ u : ValuationSubring (IntermediateField.extendScalars h),
    valuationLiesOverAlong ((algebraMap N (IntermediateField.extendScalars h)).comp (grdOneIota (k₁ := k₁) N)) O u →
    u.comap σ.toAlgHom.toRingHom ≠ u

theorem grdOne2R4HeartFixCut_fix (hFun : LayerIsFunFieldWithGenus) (hCnt : UnramifiedKernelIndex)
    (hGal : DecompositionClosureGalois) (hPicZeroTorsionFree : FixedFieldGaloisActsFreelyOnRings) : DecompositionClosureFixedField := by
  intro hPic p l n g hp hl hpl k₁ L A _ _ _ _ _ _ _ hs S hC hG O hO hIn N hN
  letI := (grdOneIota (k₁ := k₁) N).toAlgebra
  obtain ⟨hF, gN, hgN⟩ := hFun hPic p l n g hp hl hpl k₁ L A hs S hC hG O hO hIn N hN
  obtain ⟨h0, hidx⟩ := hCnt hPic p l n g hp hl hpl k₁ L A hs S hC hG O hO hIn N hN gN hgN
  have hdvd : (grdOne2R4HeartStmts_K (l := l) O N).relIndex (grdOneH N) ∣
      (grdOneH0 (l := l) N).relIndex (grdOneH N) :=
    Subgroup.relIndex_dvd_of_le_left (grdOneH N) le_sup_left
  rw [hidx] at hdvd
  obtain ⟨m, -, hm⟩ := (Nat.dvd_prime_pow hl).1 hdvd
  obtain ⟨h, hfd, hgal, hcard⟩ := hGal hPic p l n g hp hl hpl k₁ L A hs S hC hG O hO hIn N hN m hm
  exact ⟨hF, m, hm, IntermediateField.extendScalars h, inferInstance, inferInstance, hfd, hgal, hcard,
    hPicZeroTorsionFree hPic p l n g hp hl hpl k₁ L A hs S hC hG O hO hIn N hN h⟩

end G
end PadicSections
