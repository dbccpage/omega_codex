import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.CurveModels.GenericPoint

namespace PadicSections.G.LtHsA
open Polynomial

variable {κ : Type} [Field κ]

noncomputable def HassePolynomial (κ : Type) [Field κ] (h : ℕ) : κ[X] :=
  ∑ j ∈ Finset.range (h + 1), C ((-1) ^ h * ((h.choose j : ℕ) : κ) ^ 2) * X ^ j

theorem eval_hassePolynomial (h : ℕ) (a : κ) :
    (HassePolynomial κ h).eval a = ((X * (X - 1) * (X - C a)) ^ h).coeff (2 * h) := by
  rw [mul_pow, mul_pow, mul_assoc, coeff_X_pow_mul', if_pos (by omega), show 2 * h - h = h by omega,
    coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  have e1 : (X - 1 : κ[X]) = X + C (-1) := by rw [map_neg, map_one, sub_eq_add_neg]
  have e2 : (X - C a : κ[X]) = X + C (-a) := by rw [map_neg, sub_eq_add_neg]
  rw [e1, e2]
  simp only [HassePolynomial, eval_finsetSum, eval_mul, eval_C, eval_X_pow]
  apply Finset.sum_congr rfl
  intro j hj
  have hj' : j ≤ h := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  rw [coeff_X_add_C_pow, coeff_X_add_C_pow, Nat.sub_sub_self hj', Nat.choose_symm hj', neg_pow a j]
  have e3 : ((-1 : κ)) ^ h = (-1) ^ (h - j) * (-1) ^ j := by rw [← pow_add, Nat.sub_add_cancel hj']
  rw [e3]; ring

theorem coeffH (h : ℕ) : (HassePolynomial κ h).coeff h = (-1) ^ h := by
  simp only [HassePolynomial, finsetSum_coeff, coeff_C_mul, coeff_X_pow]
  rw [Finset.sum_eq_single h]
  · simp
  · intro j _ hj; rw [if_neg (Ne.symm hj), mul_zero]
  · intro hh; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self h)) hh

theorem evalH0 (h : ℕ) : (HassePolynomial κ h).eval 0 = (-1) ^ h := by
  rw [← coeff_zero_eq_eval_zero]
  simp only [HassePolynomial, finsetSum_coeff, coeff_C_mul, coeff_X_pow]
  rw [Finset.sum_eq_single 0]
  · simp
  · intro j _ hj; rw [if_neg (Ne.symm hj), mul_zero]
  · intro hh; exact absurd (Finset.mem_range.mpr (Nat.succ_pos h)) hh

theorem degree_hassePolynomial_ne_zero (h : ℕ) (hh : 1 ≤ h) : (HassePolynomial κ h).degree ≠ 0 := by
  intro hd
  have hn : (HassePolynomial κ h).natDegree = 0 := natDegree_eq_of_degree_eq_some hd
  have := coeff_eq_zero_of_natDegree_lt (p := HassePolynomial κ h) (n := h) (by omega)
  rw [coeffH] at this
  exact pow_ne_zero h (neg_ne_zero.mpr one_ne_zero) this

theorem sub_one_pow (p : ℕ) [hp : Fact p.Prime] [CharP κ p] :
    (X - 1 : κ[X]) ^ (p - 1) = ∑ i ∈ Finset.range p, X ^ i := by
  have h1 : (X - 1 : κ[X]) * (X - 1) ^ (p - 1) = (X - 1) * ∑ i ∈ Finset.range p, X ^ i := by
    rw [← pow_succ', Nat.sub_add_cancel hp.out.one_lt.le, sub_pow_char, one_pow, mul_geom_sum]
  have hne : (X - 1 : κ[X]) ≠ 0 := by simpa using X_sub_C_ne_zero (1 : κ)
  exact mul_left_cancel₀ hne h1

theorem root [IsAlgClosed κ] (p : ℕ) [hp : Fact p.Prime] [CharP κ p] (h2 : p ≠ 2) :
    ∃ a : κ, PadicSections.G.LocalCurveModels.IsLegendreParameter a ∧ ((X * (X - 1) * (X - C a)) ^ ((p - 1) / 2)).coeff (p - 1) = 0 := by
  obtain ⟨k, hk⟩ := (hp.out.eq_two_or_odd').resolve_left h2
  have hp3 := hp.out.two_le
  have hh : (p - 1) / 2 = k := by omega
  have hpk : p - 1 = 2 * k := by omega
  have hk1 : 1 ≤ k := by omega
  rw [hh, hpk]
  obtain ⟨a, ha⟩ := IsAlgClosed.exists_root (HassePolynomial κ k) (degree_hassePolynomial_ne_zero k hk1)
  have ha' : (HassePolynomial κ k).eval a = 0 := ha
  refine ⟨a, ⟨?_, ?_, ?_⟩, by rw [← eval_hassePolynomial]; exact ha'⟩
  · intro h0
    have : ((2 : ℕ) : κ) = 0 := by exact_mod_cast h0
    have hd := (CharP.cast_eq_zero_iff κ p 2).mp this
    have := Nat.le_of_dvd (by norm_num) hd
    omega
  · rintro rfl
    rw [evalH0] at ha'
    exact pow_ne_zero k (neg_ne_zero.mpr one_ne_zero) ha'
  · rintro rfl
    rw [eval_hassePolynomial, map_one] at ha'
    have e : (X * (X - 1) * (X - 1) : κ[X]) ^ k = X ^ k * (X - 1) ^ (2 * k) := by
      rw [mul_assoc, mul_pow, ← sq, ← pow_mul]
    rw [e, coeff_X_pow_mul', if_pos (by omega), show 2 * k - k = k by omega, ← hpk,
      sub_one_pow p, finsetSum_coeff] at ha'
    simp only [coeff_X_pow] at ha'
    rw [Finset.sum_ite_eq, if_pos (Finset.mem_range.mpr (by omega))] at ha'
    exact one_ne_zero ha'

end PadicSections.G.LtHsA
