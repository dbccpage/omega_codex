import Mathlib
import Gln.AnabelianGeometry.Foundations.ClassFieldTheory.PPartGrowth.SeparableStatements
import Gln.AnabelianGeometry.Foundations.ClassFieldTheory.HeckeCharacterBound.EmptyModulus

noncomputable section

open scoped Classical

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots

def PicTorsionInjConstExt : Prop :=
  ∀ (p : ℕ), p.Prime →
  ∀ (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K], B.IsFunField ka K →
  ∀ (f : ℕ) (K1 : IntermediateField K (HE.Cl K)), IsConstantExtensionOfDegree ka K1 f → FiniteDimensional K K1 →
    (∀ z ∈ K1, z ∈ constantExtensionSubfield p K) →
  ∀ (ka1 : Type) [Field ka1] [Finite ka1] [CharP ka1 p] [Algebra ka1 K1], B.IsFunField ka1 K1 →
    letI := SubfieldInclusionAlgebra (constantExtensionSubfield_k p K)
    ∃ j : B.Pic0Tors ka1 K1 p → B.Pic0Tors (ClosureConstantField (K := K) p) (constantExtensionSubfield p K) p, Function.Injective j

theorem cFP2L2_of (hB : Base) (hF : FunctionFieldDivisorFiniteness) (hI : PicTorsionInjConstExt) : OrderPHeckeCountBoundSep := by
  intro l p _ hp hlp ka K _ _ _ _ _ hK f K1 hCE hfd hKN ka1 _ _ _ _ hK1 hPf
  letI := SubfieldInclusionAlgebra (constantExtensionSubfield_k p K)
  have hB1 := hB ka1 K1 hK1
  have hF1 := hF ka1 K1 hK1
  obtain ⟨hfin, hc⟩ := UnramifiedHeckeCount.count0 hB1 hF1 l p hp.pos
  haveI := finite_pic0_of_baseP_of_finP hB1 hF1
  have hq : Nat.card (PicZeroModN ka1 K1 p) = Nat.card (B.Pic0Tors ka1 K1 p) := by
    rw [card_pic0Tors_eq_card_ker_zsmul]; exact card_quotient_range_zsmul_eq_card_ker (p : ℤ)
  obtain ⟨j, hj⟩ := hI p hp ka K hK f K1 hCE hfd hKN ka1 hK1
  refine ⟨hfin, hc.trans ?_⟩
  rw [hq]
  exact Nat.mul_le_mul_left p (Nat.card_le_card_of_injective j hj)

end FunctionFieldLFunctionRoots
end G
end PadicSections
