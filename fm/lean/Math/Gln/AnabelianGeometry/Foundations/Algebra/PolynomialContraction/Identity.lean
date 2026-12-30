import Mathlib
import Gln.AnabelianGeometry.Foundations.Algebra.PolynomialContraction.Defs

noncomputable section

namespace PadicSections
namespace G
namespace Hzk

open Polynomial

variable {R : Type} [CommRing R] {q : ℕ} {c : R}

theorem eval_one_contractLetter (h : CoefficientRingHypotheses R q c) (a e : ℕ) (x : R[X]) :
    eval 1 (ContractLetter q a (q - 1) e c x) = ((-1) ^ (q - 1) * (1 - c) ^ e) * eval 1 x := by
  unfold ContractLetter
  have hr : X ^ a * (X - C 1) ^ (q - 1) * (X - C c) ^ e * x =
      (X - C 1) ^ (q - 1) * (X ^ a * (X - C c) ^ e * x) := by ring
  rw [hr, eval_contract_X_sub_C_pow_mul (by linarith [h.q3]) 1 h.fr1]
  simp only [eval_mul, eval_pow, eval_X, eval_sub, eval_C, one_pow, one_mul]
  ring

theorem eval_c_contractLetter (h : CoefficientRingHypotheses R q c) (a b : ℕ) (x : R[X]) :
    eval c (ContractLetter q a b (q - 1) c x) = ((-c) ^ (q - 1) * (c ^ a * (c - 1) ^ b)) * eval c x := by
  unfold ContractLetter
  have hr : X ^ a * (X - C 1) ^ b * (X - C c) ^ (q - 1) * x =
      (X - C c) ^ (q - 1) * (X ^ a * (X - C 1) ^ b * x) := by ring
  rw [hr, eval_contract_X_sub_C_pow_mul (by linarith [h.q3]) c h.auxCountIdentity]
  simp only [eval_mul, eval_pow, eval_X, eval_sub, eval_C]
  ring

theorem exists_eq_C_mul_of_mem_spanXXSq_of_eval_eq_zero {w : R} (hw : IsUnit w) {x : R[X]} (hx : x ∈ SpanXXSq R) (h0 : eval w x = 0) :
    ∃ r, x = C r * (X * (X - C w)) := by
  obtain ⟨α, β, rfl⟩ := mem_spanXXSq_iff.1 hx
  have h1 : w * (α + β * w) = 0 := by
    simp only [eval_add, eval_mul, eval_C, eval_X, eval_pow] at h0
    linear_combination h0
  have h2 : α = -(β * w) := by
    have := hw.mul_right_eq_zero.1 h1
    linear_combination this
  refine ⟨β, ?_⟩
  rw [h2]
  simp only [map_neg, map_mul]
  ring

theorem coeff_two_C_mul_X_mul_X_sub_C (a w : R) : (C a * (X * (X - C w))).coeff 2 = a := by
  have : C a * (X * (X - C w)) = C a * X ^ 2 - C (a * w) * X := by
    simp only [map_mul]; ring
  rw [this, coeff_sub, coeff_C_mul, coeff_C_mul, coeff_X_pow, coeff_X]
  simp

theorem contractLetter_X_mul_X_sub_C (h : CoefficientRingHypotheses R q c) :
    ContractLetter q (q - 1) 1 (q - 1) c (X * (X - C c)) = C (-1) * (X * (X - C c)) := by
  have hq := h.q3
  have hfr := h.auxCountIdentity
  obtain ⟨n, rfl⟩ : ∃ n, q = n + 1 := ⟨q - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  unfold ContractLetter
  have hr : X ^ n * (X - C 1) ^ 1 * (X - C c) ^ n * (X * (X - C c)) =
      (X - C 1) * expand R (n + 1) (X * (X - C c)) := by
    rw [map_mul, expand_X, map_sub, expand_X, expand_C, ← hfr]; ring
  rw [hr, contract_mul_expand (by omega), contract_eq_C_of_natDegree_lt (by omega)]
  · simp
  · exact (natDegree_X_sub_C_le _).trans_lt (by omega)

theorem contractLetter_X_mul_X_sub_one (h : CoefficientRingHypotheses R q c) :
    ContractLetter q (q - 1) (q - 1) 1 c (X * (X - C 1)) = C (-c) * (X * (X - C 1)) := by
  have hq := h.q3
  have hfr := h.fr1
  obtain ⟨n, rfl⟩ : ∃ n, q = n + 1 := ⟨q - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  unfold ContractLetter
  have hr : X ^ n * (X - C 1) ^ n * (X - C c) ^ 1 * (X * (X - C 1)) =
      (X - C c) * expand R (n + 1) (X * (X - C 1)) := by
    rw [map_mul, expand_X, map_sub, expand_X, expand_C, ← hfr]; ring
  rw [hr, contract_mul_expand (by omega), contract_eq_C_of_natDegree_lt (by omega)]
  · simp
  · exact (natDegree_X_sub_C_le _).trans_lt (by omega)

theorem contract_pow_mul_eq_self_of_mem_spanXXSq {w : R} (hq : 2 ≤ q) (hw : (X - C w) ^ q = X ^ q - C w) (hr : (-w) ^ (q - 1) = 1)
    {x : R[X]} (hx : x ∈ SpanXXSq R) :
    contract q (X ^ (q - 1) * (X - C w) ^ (q - 1) * x) = x := by
  obtain ⟨α, β, rfl⟩ := mem_spanXXSq_iff.1 hx
  obtain ⟨n, rfl⟩ : ∃ n, q = n + 1 := ⟨q - 1, by omega⟩
  simp only [Nat.add_sub_cancel] at hr ⊢
  have hs : X ^ n * (X - C w) ^ n * (C α * X + C β * X ^ 2) =
      (C (α + β * w) * (X - C w) ^ n) * expand R (n + 1) X +
        C β * expand R (n + 1) (X * (X - C w)) := by
    rw [map_mul, expand_X, map_sub, expand_X, expand_C, ← hw, map_add, map_mul]; ring
  have hdeg : (C (α + β * w) * (X - C w) ^ n).natDegree < n + 1 := by
    refine (natDegree_C_mul_le _ _).trans_lt ((natDegree_pow_le_of_le _ (natDegree_X_sub_C_le _)).trans_lt ?_)
    omega
  rw [hs, contract_add (by omega), contract_mul_expand (by omega), contract_mul_expand (by omega),
    contract_C, contract_eq_C_of_natDegree_lt (by omega) hdeg, coeff_C_mul, coeff_zero_eq_eval_zero]
  simp only [eval_pow, eval_sub, eval_X, eval_C, zero_sub, hr, mul_one, map_add, map_mul]
  ring

end Hzk
end G
end PadicSections
