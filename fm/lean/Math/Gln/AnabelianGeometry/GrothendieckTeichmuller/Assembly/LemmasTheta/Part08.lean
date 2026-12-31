import Mathlib.Analysis.Complex.Basic
import Mathlib.Algebra.Polynomial.Eval.Degree
noncomputable section
open Polynomial
namespace PadicSections.GrothendieckTeichmullerTheory.ArcsAndPlanesLemmas

theorem norm_eval_sub_coeff_mul_pow_le (p : ℂ[X]) (n : ℕ) (hp : p.natDegree ≤ n) : ∃ A : ℝ, 0 ≤ A ∧
    ∀ t : ℂ, 1 ≤ ‖t‖ → ‖p.eval t - p.coeff n * t ^ n‖ ≤ A * ‖t‖ ^ (n - 1) := by
  refine ⟨∑ i ∈ Finset.range n, ‖p.coeff i‖, Finset.sum_nonneg fun _ _ => norm_nonneg _, ?_⟩
  intro t ht
  rw [eval_eq_sum_range' (Nat.lt_succ_of_le hp), Finset.sum_range_succ, add_sub_cancel_right,
    Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i hi => ?_)
  rw [norm_mul, norm_pow]
  refine mul_le_mul_of_nonneg_left (pow_le_pow_right₀ ht ?_) (norm_nonneg _)
  have := Finset.mem_range.1 hi
  omega

end PadicSections.GrothendieckTeichmullerTheory.ArcsAndPlanesLemmas
