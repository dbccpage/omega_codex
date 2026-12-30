import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
noncomputable section
namespace Grand.Ample

def hat : ℝ → ℝ := (⟨1, 2, one_pos, one_lt_two⟩ : ContDiffBump (0 : ℝ))

theorem hat_nonneg (x) : 0 ≤ hat x := ContDiffBump.nonneg _
theorem hat_le (x) : hat x ≤ 1 := ContDiffBump.le_one _
theorem hat_eq_one {x} (h0 : 0 ≤ x) (h : x ≤ 1) : hat x = 1 := ContDiffBump.one_of_mem_closedBall _ (by simpa [abs_of_nonneg h0])
theorem hat_eq_zero {x} (h : 2 ≤ x) : hat x = 0 := ContDiffBump.zero_of_le_dist _ (by simpa using h.trans (le_abs_self x))
@[simp] theorem hat_zero : hat 0 = 1 := hat_eq_one le_rfl zero_le_one
@[fun_prop] theorem contDiff_hat {k : ℕ∞} : ContDiff ℝ k hat := ContDiffBump.contDiff _
@[fun_prop] theorem continuous_hat : Continuous hat := ContDiffBump.continuous _

end Grand.Ample
