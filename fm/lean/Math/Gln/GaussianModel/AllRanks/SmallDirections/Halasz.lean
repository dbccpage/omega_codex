import Mathlib

namespace Grand.Scalar

open Finset
open ZMod (stdAddChar)
open scoped BigOperators Pointwise

theorem halasz_sets {ε : ℝ} (e : 0 < ε) : ∃ m, ∀ (p : ℕ) [Fact p.Prime] (f : ZMod p → ℝ), (∀ j, f j ∈ Set.Icc 0 1) → f 0 = 1 →
    (∀ j k, 1 - f (j + k) ≤ 2 * (1 - f j + (1 - f k))) → (∃ j, f j < 3 / 4) → ∑ j ∈ {0}ᶜ, f j ^ (m + 1) ≤ ε * ∑ j ∈ {0}ᶜ, f j := by
  obtain ⟨k, big⟩ := pow_unbounded_of_one_lt (4 / ε) (one_lt_two (α := ℝ))
  obtain ⟨m, small⟩ := exists_pow_lt_of_lt_one (half_pos e) (show 1 - (1 / 4 : ℝ) ^ (k + 1) < 1 by simp)
  refine ⟨m, fun p _ f u z add ⟨j, low⟩ => ?_⟩
  let S (k : ℕ) : Finset (ZMod p) := {j | 1 - f j ≤ (1 / 4) ^ (k + 1)}
  have mem {k j} : j ∈ S k ↔ 1 - f j ≤ (1 / 4) ^ (k + 1) := mem_filter_univ j
  have zero (k) : 0 ∈ S k := mem.2 (by simp [z])
  have grow (k) : 2 ^ k * #((S k).erase 0) ≤ #((S 0).erase 0) := by
    induction k with
    | zero => simp
    | succ k h =>
      have a := ZMod.cauchy_davenport Fact.out ⟨0, zero (k + 1)⟩ ⟨0, zero (k + 1)⟩
      have b : #(S (k + 1) + S (k + 1)) ≤ #(S k) := card_le_card (add_subset_iff.2 fun i a j b => mem.2 (by
        grw [add, mem.1 a, mem.1 b]; exact le_of_eq (by ring)))
      have c : #(S k) < p := by
        refine (card_lt_univ_of_notMem (x := j) fun a => ?_).trans_eq (ZMod.card p)
        linarith [mem.1 a, pow_le_of_le_one (a := (1 / 4 : ℝ)) (by norm_num) (by norm_num) k.add_one_ne_zero]
      grw [← h, pow_succ, mul_assoc]; gcongr; rw [card_erase_of_mem (zero _), card_erase_of_mem (zero _)]; omega
  have a : #((S 0).erase 0) • (3 / 4 : ℝ) ≤ ∑ j ∈ {0}ᶜ, f j :=
    (card_nsmul_le_sum _ f _ fun j m => by linarith [mem.1 (mem_of_mem_erase m)]).trans (sum_le_sum_of_subset_of_nonneg (by simp) fun j _ _ => (u j).1)
  have b (j) : f j ^ (m + 1) ≤ (if j ∈ S k then 1 else 0) + ε / 2 * f j := by
    have := (u j).1
    split_ifs with h
    · exact le_add_of_le_of_nonneg (pow_le_one₀ this (u j).2) (by positivity)
    · grw [zero_add, ← small, pow_succ]; gcongr; linarith [not_le.1 (mem.not.1 h)]
  grw [sum_le_sum fun j _ => b j, sum_add_distrib, sum_boole, ← mul_sum, show filter (· ∈ S k) {0}ᶜ = (S k).erase 0 by ext; simp]
  have c : 4 / ε * #((S k).erase 0) ≤ #((S 0).erase 0) := by grw [big]; exact_mod_cast grow k
  rw [div_mul_eq_mul_div, div_le_iff₀ e] at c; rw [nsmul_eq_mul] at a
  nlinarith [Nat.cast_nonneg (α := ℝ) #((S k).erase 0)]

theorem halasz_character_sum_le {ε : ℝ} (e : 0 < ε) : ∃ m, ∀ (p : ℕ) [Fact p.Prime] {β : Type} (s : Finset β) (x : β → ZMod p), s.Nonempty → (∀ c, 3 * #{i ∈ s | x i = c} ≤ 2 * #s) →
    ∑ j ∈ {(0 : ZMod p)}ᶜ, ‖𝔼 i ∈ s, stdAddChar (j * x i)‖ ^ (m + 1) ≤ ε * ∑ j ∈ {(0 : ZMod p)}ᶜ, ‖𝔼 i ∈ s, stdAddChar (j * x i)‖ ^ 2 := by
  obtain ⟨m, h⟩ := halasz_sets e
  refine ⟨2 * m + 1, fun p _ β s x ne few => ?_⟩
  simp only [show 2 * m + 1 + 1 = 2 * (m + 1) by ring, pow_mul]
  have eq (j) : ‖𝔼 i ∈ s, stdAddChar (j * x i)‖ ^ 2 = 𝔼 k ∈ s, 𝔼 i ∈ s, (stdAddChar (j * (x i - x k))).re := by
    simp only [← Complex.re_expect, mul_sub]
    simp only [sub_eq_add_neg, AddChar.map_add_eq_mul, AddChar.map_neg_eq_conj, ← mul_expect, ← expect_mul]
    rw [← Complex.ofReal_re (_ ^ 2), Complex.ofReal_pow, ← Complex.mul_conj']
    simp only [expect_eq_sum_div_card, map_div₀, map_sum, map_natCast]
  refine h p _ (fun j => ⟨by positivity, pow_le_one₀ (norm_nonneg _) ((RCLike.norm_expect_le (K := ℂ)).trans (expect_le ne (by simp)))⟩)
    (by simp [expect_const ne]) (fun j k => ?_) ?_
  · have l {z w : ℂ} (a : ‖z‖ = 1) (b : ‖w‖ = 1) : 1 - (z * w).re ≤ 2 * (1 - z.re + (1 - w.re)) := by
      have c := Complex.sq_norm_sub_sq_re z
      have d := Complex.sq_norm_sub_sq_re w
      rw [a] at c; rw [b] at d; rw [Complex.mul_re]; nlinarith [sq_nonneg (z.im - w.im), sq_nonneg (z.re + w.re - 2)]
    have := expect_le_expect (s := s) fun a _ => expect_le_expect (s := s) fun i _ =>
      l (stdAddChar.norm_apply (j * (x i - x a))) (stdAddChar.norm_apply (k * (x i - x a)))
    simp only [eq]; simpa only [add_mul, AddChar.map_add_eq_mul, expect_sub_distrib, expect_add_distrib, ← mul_expect, expect_const ne] using this
  have : ∑ j, ‖𝔼 i ∈ s, stdAddChar (j * x i)‖ ^ 2 ≤ ∑ _ : ZMod p, (2 / 3 : ℝ) := by
    simp only [eq, ← expect_sum_comm, ← Complex.re_sum, AddChar.sum_mulShift _ (ZMod.isPrimitive_stdAddChar p)]
    refine expect_le ne fun k _ => ?_
    have : (3 : ℝ) * #{i ∈ s | x i = x k} ≤ 2 * #s := mod_cast few _
    rw [expect_eq_sum_div_card, div_le_iff₀ (mod_cast ne.card_pos)]
    simp only [Complex.natCast_re, ← Nat.cast_sum, sub_eq_zero, ← sum_filter]
    simp; nlinarith [Nat.cast_nonneg (α := ℝ) p]
  obtain ⟨j, -, l⟩ := exists_le_of_sum_le univ_nonempty this
  exact ⟨j, by linarith⟩

end Grand.Scalar
