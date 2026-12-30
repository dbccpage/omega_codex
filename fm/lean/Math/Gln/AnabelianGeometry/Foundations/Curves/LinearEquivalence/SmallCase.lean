import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.LinearEquivalence.Statements

namespace PadicSections
namespace G

open B

theorem lrh_eq_zero_of_two_mul_lt (l : ℕ) (i : ℤ) (h0 : 0 ≤ i) (h : 2 * i < l) : Lrh l i = 0 := by
  unfold Lrh
  apply Int.ediv_eq_zero_of_lt <;> omega

theorem placeBijectionPreservesReduced_holds : PlaceBijectionPreservesReduced := by
  intro k F k' F' _ _ _ _ _ _ β X hX V
  simp only [Finsupp.domCongr_apply, Finsupp.equivMapDomain_apply]
  exact hX _

theorem normalFormFirstRoundedSum_holds : NormalFormFirstRoundedSum := by
  intro l k F _ _ _ hl3 hlo N D
  unfold DisjointReducedDivisorNormalForm.M
  have hs : ∑ c ∈ Finset.range l, Lrh l (((1 : ℕ) : ℤ) * c) • N.E c = 0 := by
    apply Finset.sum_eq_zero
    intro c hc
    rcases Nat.lt_or_ge (2 * c) l with h | h
    · rw [lrh_eq_zero_of_two_mul_lt l _ (by positivity) (by push_cast; omega), zero_smul]
    · have : l < 2 * c := by omega
      rw [N.range c (Or.inr this), smul_zero]
  rw [hs, add_zero]
  simp

theorem normalFormCoprimeCoefficient_holds : NormalFormCoprimeCoefficient := by
  intro l k F _ _ _ hl hl3 N D h1
  obtain ⟨V, hV⟩ : ∃ V, N.E 1 V ≠ 0 := by
    by_contra hc
    simp only [not_exists, not_not] at hc
    exact h1 (Finsupp.ext hc)
  refine ⟨V, ?_⟩
  have hsum : N.sum V = N.E 1 V := by
    unfold DisjointReducedDivisorNormalForm.sum
    rw [Finsupp.finsetSum_apply, Finset.sum_eq_single 1]
    · simp
    · intro c _ hc
      rw [Finsupp.smul_apply, N.disj 1 c V (Ne.symm hc) hV, smul_zero]
    · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h
  rw [Finsupp.add_apply, hsum, Finsupp.smul_apply, smul_eq_mul]
  intro hd
  have hd' : (l : ℤ) ∣ N.E 1 V := by
    have := dvd_sub hd (dvd_mul_right (l : ℤ) (D V))
    simpa using this
  rcases N.red 1 V with h | h | h
  · rw [h] at hd'; have := Int.eq_one_of_dvd_one (by positivity) hd'; omega
  · rw [h] at hd'
    have := Int.eq_one_of_dvd_one (by positivity) ((dvd_neg).mp hd'); omega
  · exact hV h

end G
end PadicSections
