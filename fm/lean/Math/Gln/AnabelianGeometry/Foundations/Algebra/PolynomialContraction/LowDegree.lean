import Mathlib

noncomputable section

namespace PadicSections
namespace G
namespace Hzk

open Polynomial

variable {R : Type} [CommRing R] {q : ℕ}

theorem contract_eq_C_of_natDegree_lt (hq : q ≠ 0) {B : R[X]} (hB : B.natDegree < q) :
    contract q B = C (B.coeff 0) := by
  ext n
  rw [coeff_contract hq, coeff_C]
  rcases n with _ | n
  · simp
  · simp only [Nat.succ_ne_zero, if_false]
    apply coeff_eq_zero_of_natDegree_lt
    nlinarith

theorem eval_contract_X_sub_C_pow_mul (hq : 2 ≤ q) (w : R) (hw : (X - C w) ^ q = X ^ q - C w) (G : R[X]) :
    eval w (contract q ((X - C w) ^ (q - 1) * G)) = (-w) ^ (q - 1) * eval w G := by
  have hq0 : q ≠ 0 := by omega
  obtain ⟨G₁, hG⟩ := X_sub_C_dvd_sub_C_eval (p := G) (a := w)
  have hGe : G = C (eval w G) + (X - C w) * G₁ := by rw [← hG]; ring
  have hexp : expand R q (X - C w) = X ^ q - C w := by simp
  have hsplit : (X - C w) ^ (q - 1) * G =
      C (eval w G) * (X - C w) ^ (q - 1) + G₁ * expand R q (X - C w) := by
    rw [hexp, ← hw]
    conv_lhs => rw [hGe]
    have : (X - C w) ^ q = (X - C w) ^ (q - 1) * (X - C w) := by
      rw [← pow_succ]; congr 1; omega
    rw [this]; ring
  have hdeg : (C (eval w G) * (X - C w) ^ (q - 1)).natDegree < q := by
    refine lt_of_le_of_lt (natDegree_C_mul_le _ _) ?_
    refine lt_of_le_of_lt (natDegree_pow_le) ?_
    have := natDegree_X_sub_C_le (R := R) w
    calc (q - 1) * (X - C w).natDegree ≤ (q - 1) * 1 := Nat.mul_le_mul_left _ this
      _ < q := by omega
  rw [hsplit, contract_add hq0, contract_mul_expand hq0, contract_eq_C_of_natDegree_lt hq0 hdeg]
  simp only [eval_add, eval_C, eval_mul, eval_sub, eval_X, sub_self, mul_zero, add_zero,
    coeff_zero_eq_eval_zero, eval_pow]
  ring

theorem contract_eq_of_natDegree_lt_three_mul (hq : q ≠ 0) {F : R[X]} (h0 : F.coeff 0 = 0) (hd : F.natDegree < 3 * q) :
    contract q F = C (F.coeff q) * X + C (F.coeff (2 * q)) * X ^ 2 := by
  ext n
  rw [coeff_contract hq]
  simp only [coeff_add, coeff_C_mul, coeff_X_pow, coeff_X]
  rcases n with _ | _ | _ | n
  · simp [h0]
  · simp
  · simp [mul_comm]
  · have hz : F.coeff ((n + 1 + 1 + 1) * q) = 0 := coeff_eq_zero_of_natDegree_lt (by nlinarith)
    rw [hz]
    split_ifs <;> first | omega | simp

theorem contract_eq_of_natDegree_lt_two_mul (hq : q ≠ 0) {F : R[X]} (h0 : F.coeff 0 = 0) (hd : F.natDegree < 2 * q) :
    contract q F = C (F.coeff q) * X := by
  ext n
  rw [coeff_contract hq]
  simp only [coeff_C_mul, coeff_X]
  rcases n with _ | _ | n
  · simp [h0]
  · simp
  · have hz : F.coeff ((n + 1 + 1) * q) = 0 := coeff_eq_zero_of_natDegree_lt (by nlinarith)
    rw [hz]
    split_ifs <;> first | omega | simp

end Hzk
end G
end PadicSections
