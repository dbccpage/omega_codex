import Mathlib
import Gln.AnabelianGeometry.Foundations.WildCovers.ImplicitFunction.Lemmas

open Filter Topology

namespace PadicSections
namespace Y

open PadicSections.B

variable {q : ℕ} [Fact q.Prime]

open Polynomial

theorem exists_norm_coeff_comp_X_add_C_le {ρ : ℝ} (hρ : 0 ≤ ρ) (R : ℂ_[q][X]) {s : ℂ_[q]} (hs : ‖s‖ ≤ ρ) (N : ℕ) :
    ∃ k, N ≤ k ∧ ‖(R.comp (X + C s)).coeff N‖ * ρ ^ N ≤ ‖R.coeff k‖ * ρ ^ k := by
  have e : (R.comp (X + C s)).coeff N =
      ∑ e ∈ R.support, R.coeff e * (s ^ (e - N) * (e.choose N : ℂ_[q])) := by
    rw [comp_eq_sum_left, Polynomial.sum_def, finsetSum_coeff]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [coeff_C_mul, coeff_X_add_C_pow]
  rcases R.support.eq_empty_or_nonempty with h | h
  · refine ⟨N, le_rfl, ?_⟩
    rw [e, h, Finset.sum_empty, norm_zero, zero_mul]
    exact mul_nonneg (norm_nonneg _) (pow_nonneg hρ _)
  obtain ⟨k, -, hk⟩ := IsUltrametricDist.exists_norm_finsetSum_le_of_nonempty h
    (fun e => R.coeff e * (s ^ (e - N) * (e.choose N : ℂ_[q])))
  rw [← e] at hk
  rcases le_or_gt N k with hNk | hNk
  · refine ⟨k, hNk, ?_⟩
    refine (mul_le_mul_of_nonneg_right hk (pow_nonneg hρ _)).trans ?_
    rw [norm_mul, norm_mul, norm_pow]
    have h1 := IsUltrametricDist.norm_natCast_le_one ℂ_[q] (k.choose N)
    calc ‖R.coeff k‖ * (‖s‖ ^ (k - N) * ‖(k.choose N : ℂ_[q])‖) * ρ ^ N
        ≤ ‖R.coeff k‖ * (ρ ^ (k - N) * 1) * ρ ^ N := by gcongr
      _ = _ := by rw [mul_one, mul_assoc, ← pow_add, Nat.sub_add_cancel hNk]
  · refine ⟨N, le_rfl, ?_⟩
    have : ‖(R.comp (X + C s)).coeff N‖ ≤ 0 := by
      simpa [Nat.choose_eq_zero_of_lt hNk] using hk
    calc _ ≤ 0 * ρ ^ N := mul_le_mul_of_nonneg_right this (pow_nonneg hρ _)
      _ ≤ _ := by rw [zero_mul]; exact mul_nonneg (norm_nonneg _) (pow_nonneg hρ _)

theorem exists_root_near_of_norm_eval_le {ρ σ : ℝ} (hσ : 0 ≤ σ) (hσρ : σ ≤ ρ) {P : ℂ_[q][X]} (hP : P ≠ 0)
    {s : ℂ_[q]} (hs : ‖s‖ ≤ ρ) (n : ℕ) (hn : 1 ≤ n)
    (hQ : ‖P.eval s‖ ≤ ‖(P.comp (X + C s)).coeff n‖ * σ ^ n) :
    ∃ r : ℂ_[q], P.IsRoot r ∧ ‖r - s‖ ≤ σ ∧ ‖r‖ ≤ ρ := by
  have hQ0 : P.comp (X + C s) ≠ 0 := by
    intro h0
    apply hP
    have := congrArg (fun R => R.comp (X - C s)) h0
    simpa [comp_assoc] using this
  have hD : ¬ ConstantTermDominates σ (P.comp (X + C s)) := by
    intro hD
    have := hD n hn
    rw [coeff_zero_eq_eval_zero, eval_comp] at this
    simp at this
    linarith
  obtain ⟨y, hy, hyσ⟩ := exists_root_norm_le_of_not_constantTermDominates hσ hQ0 hD
  refine ⟨y + s, ?_, by simpa using hyσ, ?_⟩
  · simpa [IsRoot, eval_comp] using hy
  · exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (hyσ.trans hσρ) hs)

end Y
end PadicSections
