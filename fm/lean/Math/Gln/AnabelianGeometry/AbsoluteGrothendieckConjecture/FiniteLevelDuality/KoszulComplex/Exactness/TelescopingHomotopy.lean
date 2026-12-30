import Mathlib

namespace AbsoluteGrothendieck.DualityKoszulLatticeNorm
open Finset

variable {A : Type*} [Ring A] {t : ℕ}

def initialProjectionProduct (π : Fin t → A) : ℕ → A
  | 0 => 1
  | n + 1 => if h : n < t then initialProjectionProduct π n * π ⟨n, h⟩ else initialProjectionProduct π n

variable (D s π : Fin t → A)

lemma initialProjectionProduct_comm (hcomm : ∀ i j, i ≠ j → D j * π i = π i * D j) :
    ∀ (n : ℕ) (j : Fin t), n ≤ j.val → D j * initialProjectionProduct π n = initialProjectionProduct π n * D j := by
  intro n
  induction n with
  | zero => intro j _; simp [initialProjectionProduct]
  | succ n ih =>
    intro j hj
    simp only [initialProjectionProduct]
    split_ifs with h
    · have hne : (⟨n, h⟩ : Fin t) ≠ j := by intro e; rw [← e] at hj; simp at hj
      rw [← mul_assoc, ih j (by omega), mul_assoc, hcomm _ _ hne, mul_assoc]
    · exact ih j (by omega)

lemma initialProjectionProduct_mul_eq_zero (hcomm : ∀ i j, i ≠ j → D j * π i = π i * D j)
    (hπD : ∀ i, π i * D i = 0) (hDπ : ∀ i, D i * π i = 0) :
    ∀ (n : ℕ) (j : Fin t), j.val < n → D j * initialProjectionProduct π n = 0 ∧ initialProjectionProduct π n * D j = 0 := by
  intro n
  induction n with
  | zero => intro j hj; omega
  | succ n ih =>
    intro j hj
    simp only [initialProjectionProduct]
    split_ifs with h
    · by_cases hjn : j.val < n
      · have hne : (⟨n, h⟩ : Fin t) ≠ j := by intro e; rw [← e] at hjn; simp at hjn
        refine ⟨by rw [← mul_assoc, (ih j hjn).1, zero_mul], ?_⟩
        rw [mul_assoc, ← hcomm _ _ hne, ← mul_assoc, (ih j hjn).2, zero_mul]
      · have hj' : j = ⟨n, h⟩ := by ext; simp; omega
        subst hj'
        refine ⟨?_, by rw [mul_assoc, hπD, mul_zero]⟩
        rw [← mul_assoc, initialProjectionProduct_comm D π hcomm n _ le_rfl, mul_assoc, hDπ, mul_zero]
    · exact ih j (by have := j.isLt; omega)

theorem telescoping_homotopy_eq_one_sub (hDs : ∀ i, D i * s i + s i * D i = 1 - π i)
    (hanti : ∀ i j, i ≠ j → D j * s i + s i * D j = 0)
    (hcomm : ∀ i j, i ≠ j → D j * π i = π i * D j)
    (hπD : ∀ i, π i * D i = 0) (hDπ : ∀ i, D i * π i = 0) :
    (∑ j, D j) * (∑ i, initialProjectionProduct π i.val * s i) + (∑ i, initialProjectionProduct π i.val * s i) * (∑ j, D j) =
      1 - initialProjectionProduct π t := by
  have e1 : (∑ j, D j) * (∑ i, initialProjectionProduct π i.val * s i) = ∑ i, ∑ j, D j * (initialProjectionProduct π i.val * s i) := by
    rw [Finset.sum_mul]; simp only [Finset.mul_sum]; exact Finset.sum_comm
  have e2 : (∑ i, initialProjectionProduct π i.val * s i) * (∑ j, D j) = ∑ i, ∑ j, initialProjectionProduct π i.val * s i * D j := by
    rw [Finset.sum_mul]; simp only [Finset.mul_sum]
  rw [e1, e2, ← Finset.sum_add_distrib]
  simp only [← Finset.sum_add_distrib]
  have key : ∀ i : Fin t, ∑ j, (D j * (initialProjectionProduct π i.val * s i) + initialProjectionProduct π i.val * s i * D j) =
      initialProjectionProduct π i.val - initialProjectionProduct π (i.val + 1) := by
    intro i
    rw [Finset.sum_eq_single i]
    · rw [← mul_assoc, initialProjectionProduct_comm D π hcomm _ i le_rfl, mul_assoc, mul_assoc, ← mul_add, hDs,
        mul_sub, mul_one]
      simp [initialProjectionProduct, i.isLt]
    · intro j _ hji
      have ha : s i * D j = -(D j * s i) := by
        have := hanti i j (Ne.symm hji); rw [add_comm] at this; exact eq_neg_of_add_eq_zero_left this
      rw [mul_assoc (initialProjectionProduct π i.val), ha, mul_neg, ← mul_assoc, ← mul_assoc]
      by_cases hij : i.val ≤ j.val
      · rw [initialProjectionProduct_comm D π hcomm _ j hij]; abel
      · have h := initialProjectionProduct_mul_eq_zero D π hcomm hπD hDπ i.val j (by omega)
        rw [h.1, h.2]; simp
    · intro h; exact absurd (Finset.mem_univ i) h
  rw [Finset.sum_congr rfl fun i _ => key i]
  rw [Fin.sum_univ_eq_sum_range (fun n => initialProjectionProduct π n - initialProjectionProduct π (n + 1)), Finset.sum_range_sub']
  simp [initialProjectionProduct]

end AbsoluteGrothendieck.DualityKoszulLatticeNorm
