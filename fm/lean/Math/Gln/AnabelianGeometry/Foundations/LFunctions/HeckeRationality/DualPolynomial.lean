import Mathlib
import Gln.AnabelianGeometry.Foundations.LFunctions.HeckeRationality.InverseRootFactorization

noncomputable section

open Polynomial

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots

variable {F : Type*} [Field F]

theorem prod_sub_eq_sum_coeff_reverse_mul_pow {P : F[X]} {B : Multiset F} (hP : P = (B.map fun b => 1 - C b * X).prod)
    {c : ℕ} (hB : B.card = c) (hd : P.natDegree ≤ c) {s : F} (hs : s ≠ 0) :
    (B.map fun b => s - b).prod = ∑ i ∈ Finset.range (c + 1), P.coeff (c - i) * s ^ i := by
  have h1 : (B.map fun b => s - b).prod = s ^ c * P.eval s⁻¹ := by
    have hm : (B.map fun b => s - b) = B.map fun b => s * (1 - b * s⁻¹) :=
      Multiset.map_congr rfl fun b _ => by field_simp
    rw [hm, Multiset.prod_map_mul, Multiset.map_const', Multiset.prod_replicate, hB, hP,
      eval_multiset_prod, Multiset.map_map]
    congr 2
    refine Multiset.map_congr rfl fun b _ => ?_
    simp
  rw [h1, eval_eq_sum_range' (Nat.lt_succ_of_le hd), Finset.mul_sum]
  rw [← Finset.sum_range_reflect]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hj' : j ≤ c := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
  have hc : c + 1 - 1 - j = c - j := by omega
  rw [hc, inv_pow]
  have hsc : s ^ c = s ^ j * s ^ (c - j) := by rw [← pow_add, Nat.add_sub_cancel' hj']
  rw [hsc]
  field_simp

theorem dual_polynomial_eq_C_mul_prod_C_mul_X_sub_C [Infinite F] {P Q : F[X]} {B : Multiset F}
    (hP : P = (B.map fun b => 1 - C b * X).prod) {c : ℕ} (hB : B.card = c) (hd : P.natDegree ≤ c)
    (hdQ : Q.natDegree ≤ c) {q κ : F} (hq : q ≠ 0)
    (hQ : ∀ i ≤ c, Q.coeff i = κ * q ^ i * P.coeff (c - i)) :
    Q = C κ * (B.map fun b => C q * X - C b).prod := by
  apply eq_of_infinite_eval_eq
  refine Set.Infinite.mono (s := {t : F | t ≠ 0}) (fun t ht => ?_) ?_
  · simp only [Set.mem_ofPred_eq] at ht ⊢
    rw [eval_mul, eval_C, eval_multiset_prod, Multiset.map_map]
    have hm : (B.map ((fun p : F[X] => p.eval t) ∘ fun b => C q * X - C b)) =
        B.map fun b => q * t - b := Multiset.map_congr rfl fun b _ => by simp
    rw [hm, prod_sub_eq_sum_coeff_reverse_mul_pow hP hB hd (mul_ne_zero hq ht), Finset.mul_sum,
      eval_eq_sum_range' (Nat.lt_succ_of_le hdQ)]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [hQ i (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi))]
    ring
  · have : {t : F | t ≠ 0} = Set.univ \ {0} := by ext; simp
    rw [this]
    exact Set.infinite_univ.sdiff (Set.finite_singleton 0)

end FunctionFieldLFunctionRoots
end G
end PadicSections
