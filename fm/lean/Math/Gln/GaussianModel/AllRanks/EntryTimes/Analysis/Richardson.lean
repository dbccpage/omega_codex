import Mathlib

namespace Grand.Entry

open Finset SchwartzMap
open scoped ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem abs_fwdDiff_iter_le (K : ℕ) {f : E → ℝ} (hf : ContDiff ℝ ∞ f) {M : ℝ} (h : ∀ y, ‖iteratedFDeriv ℝ K f y‖ ≤ M) (x y : E) :
    |(fwdDiff x)^[K] f y| ≤ M * ‖x‖ ^ K := by
  induction K generalizing f M with
  | zero => simpa using h y
  | succ K ih =>
    have hx : ContDiff ℝ ∞ fun y => f (y + x) := hf.comp (by fun_prop)
    rw [Function.iterate_succ_apply, pow_succ', ← mul_assoc]
    refine ih (hx.sub hf) fun y => ?_
    rw [show (fun y => f (y + x) - f y) = (fun y => f (y + x)) - f from rfl,
      iteratedFDeriv_sub_apply (hx.of_le (mod_cast le_top)).contDiffAt (hf.of_le (mod_cast le_top)).contDiffAt, iteratedFDeriv_comp_add_right]
    simpa using convex_univ.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (f := iteratedFDeriv ℝ K f) (C := M) (x := y) (y := y + x)
      (fun a _ => hf.differentiable_iteratedFDeriv (mod_cast WithTop.coe_lt_top K) a)
      (fun a _ => by rw [norm_fderiv_iteratedFDeriv]; exact h a) trivial trivial

def extra (K i : ℕ) : ℝ := (-1) ^ i * (K + 1).choose (i + 1)

omit [NormedSpace ℝ E] in
theorem abs_sum_extra (K : ℕ) (f : E → ℝ) (x : E) :
    |∑ i ∈ range (K + 1), extra K i * f ((i + 1) • x) - f 0| = |(fwdDiff x)^[K + 1] f 0| := by
  suffices (fwdDiff x)^[K + 1] f 0 = (-1) ^ K * (∑ i ∈ range (K + 1), extra K i * f ((i + 1) • x) - f 0) by
    rw [this, abs_mul]; simp
  rw [fwdDiff_iter_eq_sum_shift, sum_range_succ', mul_sub, mul_sum, sub_eq_add_neg]
  congr 1
  · refine sum_congr rfl fun i hi => ?_
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (Nat.lt_succ_iff.1 (mem_range.1 hi))
    rw [show i + j + 1 - (i + 1) = j by omega]
    rcases neg_one_pow_eq_or ℝ i with h | h <;> simp [extra, pow_add, h, mul_assoc]
  · simp [pow_succ]

theorem sum_extra (K : ℕ) : ∑ i ∈ range (K + 1), extra K i = 1 := by
  have := abs_fwdDiff_iter_le (K + 1) (f := fun _ : ℝ => 1) contDiff_const (M := 0) (by simp [iteratedFDeriv_const_of_ne]) 0 0
  rw [← abs_sum_extra] at this
  simpa [sub_eq_zero] using this

theorem extrapolate (K : ℕ) (f : 𝓢(E, ℝ)) (x : E) :
    |∑ i ∈ range (K + 1), extra K i * f (((i : ℝ) + 1) • x) - f 0| ≤ SchwartzMap.seminorm ℝ 0 (K + 1) f * ‖x‖ ^ (K + 1) := by
  have := abs_fwdDiff_iter_le (K + 1) (f.smooth ⊤) (f.norm_iteratedFDeriv_le_seminorm ℝ (K + 1)) x 0
  rw [← abs_sum_extra] at this
  simpa only [← Nat.cast_smul_eq_nsmul ℝ, Nat.cast_succ] using this

end Grand.Entry
