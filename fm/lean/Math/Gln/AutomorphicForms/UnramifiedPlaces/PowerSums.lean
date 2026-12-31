import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecificLimits.Basic

namespace UnramifiedPlaces
open Finset Filter

variable {Λ : Type} [Fintype Λ] {l : Λ → ℂ}

theorem bounded_mul_sub {w : Λ → ℂ} (h : ∃ K, ∀ᶠ j : ℕ in atTop, ‖∑ a, w a * l a ^ j‖ ≤ K) (γ : ℂ) :
    ∃ K, ∀ᶠ j : ℕ in atTop, ‖∑ a, (l a - γ) * w a * l a ^ j‖ ≤ K := by
  obtain ⟨K, h⟩ := h
  refine ⟨K + ‖γ‖ * K, ?_⟩
  filter_upwards [h, (tendsto_add_atTop_nat 1).eventually h] with j x y
  have e : ∑ a, (l a - γ) * w a * l a ^ j = ∑ a, w a * l a ^ (j + 1) - γ * ∑ a, w a * l a ^ j := by
    rw [mul_sum, ← sum_sub_distrib]
    exact sum_congr rfl fun a _ => by ring
  rw [e]
  refine (norm_sub_le _ _).trans (add_le_add y ?_)
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left x (norm_nonneg _)

theorem bounded_prod_sub {K : ℝ} (h : ∀ᶠ j : ℕ in atTop, ‖∑ a, l a ^ j‖ ≤ K) (s : Finset Λ) :
    ∃ K, ∀ᶠ j : ℕ in atTop, ‖∑ a, (∏ k ∈ s, (l a - l k)) * l a ^ j‖ ≤ K := by
  induction s using Finset.cons_induction with
  | empty => exact ⟨K, by simpa only [prod_empty, one_mul] using h⟩
  | cons k s m ih => simpa only [prod_cons] using bounded_mul_sub ih (l k)

theorem norm_le_one_of_powerSums {K : ℝ} (h : ∀ᶠ j : ℕ in atTop, ‖∑ a, l a ^ j‖ ≤ K) (b : Λ) : ‖l b‖ ≤ 1 := by
  classical
  obtain ⟨K, h⟩ := bounded_prod_sub h (univ.filter fun k => l k ≠ l b)
  obtain ⟨c, hc⟩ : ∃ c, c = ∏ k ∈ univ.filter fun k => l k ≠ l b, (l b - l k) := ⟨_, rfl⟩
  have ne : c ≠ 0 := by
    rw [hc]
    exact prod_ne_zero_iff.2 fun k m => sub_ne_zero.2 (mem_filter.1 m).2.symm
  have term (j : ℕ) (a : Λ) : (∏ k ∈ univ.filter fun k => l k ≠ l b, (l a - l k)) * l a ^ j = if l a = l b then c * l b ^ j else 0 := by
    split_ifs with e
    · rw [e, hc]
    · rw [prod_eq_zero (i := a) (mem_filter.2 ⟨mem_univ _, e⟩) (sub_self _), zero_mul]
  have pos : 0 < (univ.filter fun a => l a = l b).card := card_pos.2 ⟨b, mem_filter.2 ⟨mem_univ _, rfl⟩⟩
  have total (j : ℕ) : ‖∑ a, (∏ k ∈ univ.filter fun k => l k ≠ l b, (l a - l k)) * l a ^ j‖ =
      (univ.filter fun a => l a = l b).card * ‖c‖ * ‖l b‖ ^ j := by
    rw [sum_congr rfl fun a _ => term j a, ← sum_filter, sum_const, nsmul_eq_mul, norm_mul, norm_mul, norm_pow, Complex.norm_natCast, mul_assoc]
  by_contra lt
  have z : (0 : ℝ) < (univ.filter fun a => l a = l b).card * ‖c‖ := mul_pos (Nat.cast_pos.2 pos) (norm_pos_iff.2 ne)
  have big := ((tendsto_pow_atTop_atTop_of_one_lt (not_le.1 lt)).const_mul_atTop z).eventually_gt_atTop K
  obtain ⟨j, x, y⟩ := (h.and big).exists
  rw [total] at x
  exact y.not_ge x

theorem norm_eq_one_of_powerSums {K : ℝ} (h : ∀ᶠ j : ℕ in atTop, ‖∑ a, l a ^ j‖ ≤ K) (prod : ‖∏ a, l a‖ = 1) (a : Λ) : ‖l a‖ = 1 := by
  classical
  refine (norm_le_one_of_powerSums h a).antisymm ?_
  rw [norm_prod, ← mul_prod_erase univ (fun a => ‖l a‖) (mem_univ a)] at prod
  have le : ∏ k ∈ univ.erase a, ‖l k‖ ≤ 1 := prod_le_one₀ (fun k _ => norm_nonneg _) fun k _ => norm_le_one_of_powerSums h k
  exact prod.ge.trans (mul_le_of_le_one_right (norm_nonneg _) le)

end UnramifiedPlaces
