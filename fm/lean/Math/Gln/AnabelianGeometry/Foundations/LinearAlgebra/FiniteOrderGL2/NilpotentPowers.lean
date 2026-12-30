import Mathlib

namespace PadicSections
namespace G
open Matrix Polynomial

variable {K : Type} [Field K]

theorem exists_add_eq_and_mul_eq_of_isAlgClosed [IsAlgClosed K] [CharZero K] (t d : K) :
    ∃ a b : K, a + b = t ∧ a * b = d := by
  obtain ⟨s, hs⟩ := IsAlgClosed.exists_pow_nat_eq (discrim 1 (-t) d) (n := 2) (by norm_num)
  obtain ⟨a, ha⟩ := exists_quadratic_eq_zero (K := K) (a := (1 : K)) (b := -t) (c := d) one_ne_zero
    ⟨s, by rw [← hs]; ring⟩
  refine ⟨a, t - a, by ring, ?_⟩
  linear_combination -ha

theorem smul_one_add_pow_succ_of_mul_self_eq_zero (a : K) (N : Matrix (Fin 2) (Fin 2) K) (hN : N * N = 0) (k : ℕ) :
    (a • (1 : Matrix (Fin 2) (Fin 2) K) + N) ^ (k + 1) =
      a ^ (k + 1) • (1 : Matrix (Fin 2) (Fin 2) K) + ((k + 1 : K) * a ^ k) • N := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, ih]
    simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, hN,
      smul_zero, add_zero]
    push_cast
    module

end G
end PadicSections
