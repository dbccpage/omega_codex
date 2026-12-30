import Mathlib

noncomputable section

open Polynomial

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots

variable {F : Type*} [NormedField F] [IsUltrametricDist F]

theorem norm_sum_lt_one_of_forall_norm_lt_one {ι : Type*} (s : Finset ι) (f : ι → F) (h : ∀ i ∈ s, ‖f i‖ < 1) :
    ‖∑ i ∈ s, f i‖ < 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _)
      (max_lt (h a (Finset.mem_insert_self a s)) (ih fun i hi => h i (Finset.mem_insert_of_mem hi)))

theorem one_le_norm_root_of_coeff_zero_eq_one {P : F[X]} (h0 : P.coeff 0 = 1) (hc : ∀ i, ‖P.coeff i‖ ≤ 1)
    {r : F} (hr : P.eval r = 0) : 1 ≤ ‖r‖ := by
  by_contra hlt
  rw [not_le] at hlt
  rw [eval_eq_sum_range, Finset.sum_range_succ', pow_zero, mul_one, h0] at hr
  have hs : ‖∑ i ∈ Finset.range P.natDegree, P.coeff (i + 1) * r ^ (i + 1)‖ < 1 := by
    refine norm_sum_lt_one_of_forall_norm_lt_one _ _ fun i _ => ?_
    rw [norm_mul, norm_pow]
    calc ‖P.coeff (i + 1)‖ * ‖r‖ ^ (i + 1) ≤ 1 * ‖r‖ ^ (i + 1) :=
          mul_le_mul_of_nonneg_right (hc _) (by positivity)
      _ < 1 := by
          rw [one_mul]
          exact pow_lt_one₀ (norm_nonneg _) hlt (Nat.succ_ne_zero i)
  have he : ∑ i ∈ Finset.range P.natDegree, P.coeff (i + 1) * r ^ (i + 1) = -1 :=
    eq_neg_of_add_eq_zero_left hr
  rw [he, norm_neg, norm_one] at hs
  exact lt_irrefl _ hs

end FunctionFieldLFunctionRoots
end G
end PadicSections
