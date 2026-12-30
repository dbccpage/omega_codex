import Mathlib
import Gln.AnabelianGeometry.Foundations.Algebra.PolynomialContraction.Defs

noncomputable section

namespace PadicSections
namespace G
namespace Hzk

open Polynomial

variable {R : Type} [CommRing R]

theorem contractLetter_top_mem_spanXXSq {q : ℕ} (c : R) (hq : 2 ≤ q) {P : R[X]} (hP : P.natDegree ≤ 2) :
    ContractLetter q (q - 1) (q - 1) (q - 1) c P ∈ SpanXXSq R := by
  unfold ContractLetter
  have h0 : (X ^ (q - 1) * (X - C 1) ^ (q - 1) * (X - C c) ^ (q - 1) * P).coeff 0 = 0 := by
    rw [mul_coeff_zero, mul_coeff_zero, mul_coeff_zero, coeff_X_pow]
    simp only [ite_mul, one_mul, zero_mul]
    rw [if_neg (by omega)]
  rw [contract_eq_of_natDegree_lt_three_mul (by omega) h0]
  · exact C_mul_X_add_C_mul_X_sq_mem_spanXXSq _ _
  · refine natDegree_mul_le.trans_lt ?_
    have := natDegree_X_pow_mul_X_sub_C_pow_mul_le q (q - 1) (q - 1) (q - 1) c
    omega

theorem monic_and_natDegree_cubic_pow [Nontrivial R] (q : ℕ) (c : R) :
    (X ^ (q - 1) * (X - C 1) ^ (q - 1) * (X - C c) ^ (q - 1) : R[X]).Monic ∧
    (X ^ (q - 1) * (X - C 1) ^ (q - 1) * (X - C c) ^ (q - 1) : R[X]).natDegree = 3 * (q - 1) := by
  have m1 : (X ^ (q - 1) : R[X]).Monic := monic_X_pow _
  have m2 : ((X - C 1) ^ (q - 1) : R[X]).Monic := (monic_X_sub_C _).pow _
  have m3 : ((X - C c) ^ (q - 1) : R[X]).Monic := (monic_X_sub_C _).pow _
  refine ⟨(m1.mul m2).mul m3, ?_⟩
  rw [(m1.mul m2).natDegree_mul m3, m1.natDegree_mul m2, natDegree_X_pow,
    (monic_X_sub_C _).natDegree_pow, (monic_X_sub_C _).natDegree_pow, natDegree_X_sub_C, natDegree_X_sub_C]
  ring

theorem cubicOperator_X_cube_sub_mem [Nontrivial R] {q : ℕ} (c : R) (hq : 2 ≤ q) :
    ContractLetter q (q - 1) (q - 1) (q - 1) c (X ^ 3) - X ^ 3 ∈ SpanXXSq R := by
  obtain ⟨hm, hd⟩ := monic_and_natDegree_cubic_pow q c
  set H : R[X] := X ^ (q - 1) * (X - C 1) ^ (q - 1) * (X - C c) ^ (q - 1) with hH
  have hq0 : q ≠ 0 := by omega
  refine mem_spanXXSq_iff.2 ⟨(H * X ^ 3).coeff q, (H * X ^ 3).coeff (2 * q), ?_⟩
  unfold ContractLetter
  rw [← hH]
  ext n
  rw [coeff_sub, coeff_contract hq0, coeff_add, coeff_C_mul, coeff_C_mul, coeff_X_pow, coeff_X, coeff_X_pow]
  rcases Nat.lt_or_ge n 4 with hn | hn
  · interval_cases n
    · rw [zero_mul, coeff_mul_X_pow', if_neg (by omega)]
      simp
    · simp
    · simp
    · rw [coeff_mul_X_pow', if_pos (by omega)]
      have : 3 * q - 3 = H.natDegree := by rw [hd]; omega
      rw [this, hm.coeff_natDegree]
      simp
  · have hz : (H * X ^ 3).coeff (n * q) = 0 := by
      rw [coeff_mul_X_pow', if_pos (by nlinarith)]
      apply coeff_eq_zero_of_natDegree_lt
      rw [hd]
      have : 4 * q ≤ n * q := Nat.mul_le_mul_right q hn
      omega
    rw [hz, if_neg (by omega), if_neg (by omega), if_neg (by omega)]
    simp

end Hzk
end G
end PadicSections
