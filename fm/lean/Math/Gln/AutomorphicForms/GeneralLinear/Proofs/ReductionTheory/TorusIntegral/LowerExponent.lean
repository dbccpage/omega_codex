import Mathlib

open Finset

noncomputable section
namespace GeneralLinearForms.Proofs₂.ReductionTorusIntegral

def PartialSumSucc (l : ℕ → ℝ) (j : ℕ) : ℝ := ∑ i ∈ range (j + 1), l i
def lam (l : ℕ → ℝ) (j : ℕ) : ℝ := if j = 0 then l 0 else l j - PartialSumSucc l j / (j + 1)
def mm (u : ℕ → ℝ) (j : ℕ) : ℝ := u 0 + ∑ i ∈ Ico 1 (j + 1), u i / i
def coordsOfReduced (u : ℕ → ℝ) (j : ℕ) : ℝ := if j = 0 then u 0 else u j + mm u j

theorem R1 (l : ℕ → ℝ) : ∀ q : ℕ, ∑ j ∈ range q, (2 * (j : ℝ) + 1 - q) * l j =
    ∑ j ∈ range q, (((j : ℝ) + 1) * l j - PartialSumSucc l j)
  | 0 => by simp
  | q + 1 => by
    have ih := R1 l q
    rw [sum_range_succ, sum_range_succ, ← ih]
    have hS : PartialSumSucc l q = ∑ j ∈ range q, l j + l q := by simp [PartialSumSucc, sum_range_succ]
    rw [hS]
    have : ∑ j ∈ range q, (2 * (j : ℝ) + 1 - ((q + 1 : ℕ) : ℝ)) * l j =
        ∑ j ∈ range q, (2 * (j : ℝ) + 1 - q) * l j - ∑ j ∈ range q, l j := by
      rw [← sum_sub_distrib]; refine sum_congr rfl fun j _ => ?_; push_cast; ring
    rw [this]; push_cast; ring

theorem mm_lam_eq_Sq_div (l : ℕ → ℝ) : ∀ j : ℕ, mm (lam l) j = PartialSumSucc l j / (j + 1)
  | 0 => by simp [mm, lam, PartialSumSucc]
  | j + 1 => by
    have ih := mm_lam_eq_Sq_div l j
    have e : mm (lam l) (j + 1) = mm (lam l) j + lam l (j + 1) / ((j + 1 : ℕ) : ℝ) := by
      simp only [mm]; rw [sum_Ico_succ_top (by omega)]; ring
    rw [e, ih]
    have hS : PartialSumSucc l (j + 1) = PartialSumSucc l j + l (j + 1) := by simp [PartialSumSucc, sum_range_succ]
    simp only [lam, if_neg (Nat.succ_ne_zero j), hS]
    push_cast
    field_simp
    ring

theorem Sq_coordsOfReduced_eq_mul_mm (u : ℕ → ℝ) : ∀ j : ℕ, PartialSumSucc (coordsOfReduced u) j = (j + 1) * mm u j
  | 0 => by simp [PartialSumSucc, coordsOfReduced, mm]
  | j + 1 => by
    have ih := Sq_coordsOfReduced_eq_mul_mm u j
    have e : mm u (j + 1) = mm u j + u (j + 1) / ((j + 1 : ℕ) : ℝ) := by
      simp only [mm]; rw [sum_Ico_succ_top (by omega)]; ring
    have hS : PartialSumSucc (coordsOfReduced u) (j + 1) = PartialSumSucc (coordsOfReduced u) j + coordsOfReduced u (j + 1) := by simp [PartialSumSucc, sum_range_succ]
    rw [hS, ih]
    simp only [coordsOfReduced, if_neg (Nat.succ_ne_zero j), e]
    push_cast
    field_simp
    ring

theorem low_exp (l : ℕ → ℝ) (q : ℕ) : ∑ j ∈ range q, (2 * (j : ℝ) + 1 - q) * l j =
    ∑ j ∈ Ico 1 q, ((j : ℝ) + 1) * lam l j := by
  rw [R1]
  rcases Nat.eq_zero_or_pos q with rfl | hq
  · simp
  rw [range_eq_Ico, sum_eq_sum_Ico_succ_bot hq]
  have h0 : ((((0 : ℕ) : ℝ) + 1) * l 0 - PartialSumSucc l 0) = 0 := by simp [PartialSumSucc]
  rw [h0, zero_add]
  refine sum_congr rfl fun j hj => ?_
  have hj0 : j ≠ 0 := by simp at hj; omega
  simp only [lam, if_neg hj0]
  field_simp

end GeneralLinearForms.Proofs₂.ReductionTorusIntegral
