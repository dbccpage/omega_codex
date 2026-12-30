import Gln.AnabelianGeometry.Foundations.Algebra.WittLift.Statements
import Gln.AnabelianGeometry.Foundations.LocalFields.TeichmullerRing.ResiduePart02
import Gln.AnabelianGeometry.Foundations.LocalFields.TeichmullerRing.ResiduePart01
import Gln.AnabelianGeometry.Foundations.LocalFields.TeichmullerRing.SmallElementsDivisible

noncomputable section

namespace PadicSections
namespace G
namespace TeichmullerRingResidueProof

open KummerReductionSourceData WittFunctionFieldModel

theorem teichmullerRingResidue_holds : PadicSections.G.TeichmullerLiftProperties.WRes := by
  intro p _ k _ _ _ om hadd q hq
  obtain ⟨π, h1, h2⟩ := WResA.resid om hadd q hq
  refine ⟨π, h1, ?_⟩
  intro w hw
  have hlt := h2 w hw
  let _ := Fintype.ofFinite k
  obtain ⟨f, -, hf⟩ := FiniteField.card k p
  have hqf : q = p ^ (f : ℕ) := by rw [hq, Nat.card_eq_fintype_card, hf]
  have hq2 : 2 ≤ q := by
    have := Fintype.one_lt_card (α := k)
    rw [hq, Nat.card_eq_fintype_card]; omega
  obtain ⟨ε, hε, hsm⟩ := WResN.small_div om q hq2
  have hit : ∀ n : ℕ, ∃ v : TeichmullerWittSubring k om q, w ^ (q ^ n) = w + (p : TeichmullerWittSubring k om q) * v := by
    intro n
    induction n with
    | zero => exact ⟨0, by simp⟩
    | succ n ih =>
      obtain ⟨v, hv⟩ := ih
      obtain ⟨u, hu⟩ := WResF.fp_all om q f hqf (w ^ (q ^ n))
      refine ⟨v + u, ?_⟩
      rw [pow_succ, pow_mul, hu, hv]; ring
  obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one hε hlt
  have hmq : m ≤ q ^ m := (Nat.lt_pow_self (by omega)).le
  have hsmall : ‖((w ^ (q ^ m) : TeichmullerWittSubring k om q) : PadicAlgCl p)‖ < ε := by
    rw [SubmonoidClass.coe_pow, norm_pow]
    exact lt_of_le_of_lt (pow_le_pow_of_le_one (norm_nonneg _) hlt.le hmq) hm
  obtain ⟨u, hu⟩ := hsm _ hsmall
  obtain ⟨v, hv⟩ := hit m
  exact ⟨u - v, by rw [mul_sub, ← hu, hv]; ring⟩

end TeichmullerRingResidueProof
end G
end PadicSections
