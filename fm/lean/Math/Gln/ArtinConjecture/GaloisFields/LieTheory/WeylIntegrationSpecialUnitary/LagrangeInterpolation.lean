import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Data.Complex.Basic
set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open Polynomial
noncomputable section
namespace ArtinGaloisProofs.SpecialUnitaryWeylMoments

theorem coeff_one_add_X_sq_pow (e : ℕ) : ((1 + X ^ 2 : ℂ[X]) ^ e).coeff 0 = 1 ∧ ((1 + X ^ 2 : ℂ[X]) ^ e).coeff 1 = 0 ∧
    ((1 + X ^ 2 : ℂ[X]) ^ e).coeff 2 = e := by
  induction e with
  | zero => simp [coeff_one]
  | succ e ih =>
    obtain ⟨h0, h1, h2⟩ := ih
    rw [pow_succ, mul_add, mul_one]
    refine ⟨?_, ?_, ?_⟩ <;> simp [coeff_add, coeff_mul_X_pow', h0, h1, h2] <;> push_cast <;> ring

def term (i l e : ℕ) : ℂ[X] := (C 2 * X) ^ i * (C 2 * X ^ 2) ^ l * (1 + X ^ 2) ^ e

theorem term_eq (i l e : ℕ) : term i l e = C (2 ^ (i + l)) * (X ^ (i + 2 * l) * (1 + X ^ 2) ^ e) := by
  simp only [term, mul_pow, ← C_pow, pow_add, pow_mul, C_mul]; ring

theorem term_coeff0 (i l e : ℕ) : (term i l e).coeff 0 = if i = 0 ∧ l = 0 then 1 else 0 := by
  rw [term_eq, coeff_C_mul, coeff_X_pow_mul']
  by_cases h : i = 0 ∧ l = 0
  · obtain ⟨rfl, rfl⟩ := h; simp [(coeff_one_add_X_sq_pow e).1]
  · rw [if_neg (by omega), if_neg h, mul_zero]

theorem term_coeff2 (i l e : ℕ) : (term i l e).coeff 2 =
    if i = 0 ∧ l = 0 then (e : ℂ) else if i = 2 ∧ l = 0 then 4 else if i = 0 ∧ l = 1 then 2 else 0 := by
  rw [term_eq, coeff_C_mul, coeff_X_pow_mul']
  obtain ⟨h0, h1, h2⟩ := coeff_one_add_X_sq_pow e
  by_cases ha : i = 0 ∧ l = 0
  · obtain ⟨rfl, rfl⟩ := ha; simp [h2]
  by_cases hb : i = 2 ∧ l = 0
  · obtain ⟨rfl, rfl⟩ := hb; simp [h0] <;> norm_num
  by_cases hc : i = 0 ∧ l = 1
  · obtain ⟨rfl, rfl⟩ := hc; simp [h0] <;> norm_num
  by_cases hd : i = 1 ∧ l = 0
  · obtain ⟨rfl, rfl⟩ := hd; simp [h1, ha, hb, hc]
  rw [if_neg (by omega), if_neg ha, if_neg hb, if_neg hc, mul_zero]

theorem term_natDegree (i l e : ℕ) : (term i l e).natDegree ≤ i + 2 * l + 2 * e := by
  rw [term_eq]
  refine (natDegree_C_mul_le _ _).trans ?_
  refine (natDegree_mul_le).trans ?_
  refine add_le_add (natDegree_X_pow_le _) ((natDegree_pow_le).trans ?_)
  have : (1 + X ^ 2 : ℂ[X]).natDegree ≤ 2 := (natDegree_add_le _ _).trans (by simp)
  nlinarith

theorem lagrange_exists_linearFunctional_eq_sum_eval_nat (ℓ : ℂ[X] →ₗ[ℂ] ℂ) (D : ℕ) : ∃ w : Fin (D + 1) → ℂ, ∀ p : ℂ[X], p.natDegree ≤ D →
    ℓ p = ∑ i, w i * p.eval ((i : ℕ) : ℂ) := by
  refine ⟨fun i => ℓ (Lagrange.basis Finset.univ (fun j : Fin (D + 1) => ((j : ℕ) : ℂ)) i), fun p hp => ?_⟩
  have hinj : Set.InjOn (fun j : Fin (D + 1) => ((j : ℕ) : ℂ)) (Finset.univ : Finset (Fin (D + 1))) := by
    intro a _ b _ h; simp only at h; exact Fin.ext (by exact_mod_cast h)
  have hdeg : p.degree < (Finset.univ : Finset (Fin (D + 1))).card := by
    rw [Finset.card_univ, Fintype.card_fin]
    exact lt_of_le_of_lt (degree_le_natDegree) (by exact_mod_cast Nat.lt_succ_of_le hp)
  conv_lhs => rw [Lagrange.eq_interpolate hinj hdeg]
  rw [Lagrange.interpolate_apply, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← smul_eq_C_mul, map_smul, smul_eq_mul, mul_comm]
end ArtinGaloisProofs.SpecialUnitaryWeylMoments
