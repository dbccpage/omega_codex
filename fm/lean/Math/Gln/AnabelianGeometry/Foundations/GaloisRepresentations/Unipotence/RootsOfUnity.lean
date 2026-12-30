import Mathlib
import Gln.AnabelianGeometry.Foundations.LFunctions.RootExponent.PrincipalUnits
import Gln.AnabelianGeometry.Foundations.LFunctions.SquareCongruence.NormBounds

noncomputable section

namespace PadicSections
namespace G
namespace PuncturedLineFrobeniusOrbits

variable {l : ℕ} [Fact l.Prime]

theorem norm_pow_sub_one_le_of_norm_eq_one₃ (a : PadicAlgCl l) (ha : ‖a‖ = 1) (m : ℕ) : ‖a ^ m - 1‖ ≤ ‖a - 1‖ := by
  rw [← geom_sum_mul, norm_mul]
  refine mul_le_of_le_one_left (norm_nonneg _) ?_
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one ?_
  intro k _
  rw [norm_pow, ha, one_pow]

theorem eq_one_of_pow_eq_one_of_norm_sub_one_lt₆ (b : PadicAlgCl l) (n : ℕ) (hn : ¬ l ∣ n) (hb : b ^ n = 1)
    (hb1 : ‖b - 1‖ < 1) : b = 1 := by
  have hbn : ‖b‖ = 1 := FunctionFieldLFunctionRoots.padicAlgCl_norm_eq_one_of_norm_sub_one_lt₂ l hb1
  have hn1 : ‖(n : PadicAlgCl l)‖ = 1 := by
    have e : (n : PadicAlgCl l) = algebraMap ℚ_[l] (PadicAlgCl l) (n : ℚ_[l]) := by simp
    rw [e, norm_algebraMap', Padic.norm_natCast_eq_one_iff]
    exact (Nat.Prime.coprime_iff_not_dvd (Fact.out : l.Prime)).2 hn
  have hS : ∑ k ∈ Finset.range n, b ^ k = (n : PadicAlgCl l) + ∑ k ∈ Finset.range n, (b ^ k - 1) := by
    rw [Finset.sum_sub_distrib]; simp
  have hR : ‖∑ k ∈ Finset.range n, (b ^ k - 1)‖ < 1 := by
    refine lt_of_le_of_lt (IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (norm_nonneg _)
      fun k _ => norm_pow_sub_one_le_of_norm_eq_one₃ b hbn k) hb1
  have hS1 : ‖∑ k ∈ Finset.range n, b ^ k‖ = 1 := by
    rw [hS, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (by rw [hn1]; exact hR.ne'), hn1]
    exact max_eq_left hR.le
  have h0 : (∑ k ∈ Finset.range n, b ^ k) * (b - 1) = 0 := by rw [geom_sum_mul, hb, sub_self]
  rcases mul_eq_zero.1 h0 with h | h
  · rw [h, norm_zero] at hS1; exact absurd hS1 zero_ne_one
  · exact sub_eq_zero.1 h

theorem eq_one_of_pow_prime_of_norm_lt (c : PadicAlgCl l) (hc : c ^ l = 1) (hc1 : ‖c - 1‖ < ‖(l : PadicAlgCl l)‖) :
    c = 1 := by
  have hq := (Fact.out : l.Prime)
  have hl1 : ‖(l : PadicAlgCl l)‖ < 1 := FunctionFieldLFunctionRoots.ellAdicAlgClosure_norm_prime_lt_one l
  have hl0 : 0 < ‖(l : PadicAlgCl l)‖ := FunctionFieldLFunctionRoots.ellAdicAlgClosure_norm_prime_pos l
  by_contra hne
  set y := c - 1 with hy
  have hy0 : 0 < ‖y‖ := norm_pos_iff.2 (sub_ne_zero.2 hne)
  have hy1 : ‖y‖ < 1 := hc1.trans hl1
  obtain ⟨r, hr⟩ : ∃ r, l = r + 2 := ⟨l - 2, by have := hq.two_le; omega⟩
  have hexp := FunctionFieldLFunctionRoots.add_one_pow_sub_one_sub_pow_eq_sum_choose y r
  rw [hy, sub_add_cancel, ← hr, hc, sub_self, zero_sub] at hexp
  rw [Finset.sum_range_succ'] at hexp
  simp only [zero_add, pow_one, Nat.choose_one_right] at hexp
  have hmain : y * (l : PadicAlgCl l) = -(c - 1) ^ l -
      ∑ k ∈ Finset.range r, (c - 1) ^ (k + 1 + 1) * (l.choose (k + 1 + 1) : PadicAlgCl l) := by
    rw [hy]; linear_combination -hexp
  have norms_le_uniformBound : ‖y * (l : PadicAlgCl l)‖ = ‖y‖ * ‖(l : PadicAlgCl l)‖ := norm_mul _ _
  have hsmall : ‖-(c - 1) ^ l -
      ∑ k ∈ Finset.range r, (c - 1) ^ (k + 1 + 1) * (l.choose (k + 1 + 1) : PadicAlgCl l)‖ <
      ‖y‖ * ‖(l : PadicAlgCl l)‖ := by
    have hy2 : ‖y‖ ^ 2 < ‖y‖ * ‖(l : PadicAlgCl l)‖ := by
      rw [sq]; exact mul_lt_mul_of_pos_left hc1 hy0
    rw [sub_eq_add_neg]
    refine lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _) (max_lt ?_ ?_)
    · rw [norm_neg, ← hy, norm_pow]
      refine lt_of_le_of_lt ?_ hy2
      exact pow_le_pow_of_le_one (norm_nonneg _) hy1.le (by omega)
    · rw [norm_neg]
      refine lt_of_le_of_lt (IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg
        (by positivity) fun k hk => ?_) hy2
      rw [norm_mul, norm_pow, ← hy]
      calc ‖y‖ ^ (k + 1 + 1) * ‖((l.choose (k + 1 + 1) : ℕ) : PadicAlgCl l)‖ ≤ ‖y‖ ^ (k + 1 + 1) * 1 :=
            mul_le_mul_of_nonneg_left (IsUltrametricDist.norm_natCast_le_one _ _) (by positivity)
        _ ≤ ‖y‖ ^ 2 := by
            rw [mul_one]; exact pow_le_pow_of_le_one (norm_nonneg _) hy1.le (by omega)
  rw [← hmain, norms_le_uniformBound] at hsmall
  exact lt_irrefl _ hsmall

end PuncturedLineFrobeniusOrbits
end G
end PadicSections
