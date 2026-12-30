import Mathlib

namespace Grand.FarCycle
open Submodule Finset

variable {𝕂 K J α : Type*} [Field 𝕂] [CommRing K] [Algebra 𝕂 K] [Fintype J] {S : Submodule 𝕂 K}

theorem macaulay [Nonempty J] (f : α → K) (e : ℕ) {l : J → Multiset α} (h : ∀ v : J → α, (∀ j, v j ∈ l j) → span 𝕂 (Set.range (f ∘ v)) = S)
    (le : ∑ j, (l j).card ≤ e) : S ^ e ≤ ⨆ (j) (d) (_ : (l j).card + d = e), (𝕂 ∙ ((l j).map f).prod) * S ^ d := by
  classical
  induction e using Nat.strong_induction_on generalizing l with | _ e ih =>
  by_cases! z : ∃ j, l j = 0
  · exact le_iSup₂_of_le z.choose e (by simp [z.choose_spec, ← one_eq_span])
  choose v m using fun j => Multiset.exists_mem_of_ne_zero (z j)
  have lt j : ∑ i, (Function.update l j ((l j).erase (v j)) i).card < e := le.trans_lt' <| sum_lt_sum
    (fun i _ => by rw [Function.update_apply]; split <;> simp [*]) ⟨j, mem_univ j, by simpa only [Function.update_self] using Multiset.card_erase_lt_of_mem (m j)⟩
  obtain ⟨e, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero (lt (Classical.arbitrary _)).ne_bot
  have eq := h v m
  conv_lhs => rw [pow_succ']; arg 1; rw [← eq, span_range_eq_iSup]
  refine (iSup_mul ..).trans_le (iSup_le fun j => ?_)
  grw [ih e e.lt_succ_self (fun w k => h w fun i => by
    have := k i; rw [Function.update_apply] at this; split_ifs at this with e; exacts [by subst e; exact Multiset.mem_of_mem_erase this, this])
    (Nat.le_of_lt_succ (lt j))]
  simp only [Submodule.mul_iSup, iSup_le_iff]
  intro i d sum
  obtain rfl | n := eq_or_ne i j
  · rw [Function.update_self] at sum ⊢
    refine le_iSup₂_of_le i d (le_iSup_of_le (by have := Multiset.card_erase_add_one (m i); lia) ?_)
    rw [← mul_assoc, span_mul_span, Set.singleton_mul_singleton, Function.comp, Multiset.prod_map_erase (m i)]
  rw [Function.update_of_ne n] at sum ⊢
  refine le_iSup₂_of_le i (d + 1) (le_iSup_of_le (by lia) ?_)
  rw [mul_left_comm, pow_succ']; gcongr; exact eq ▸ span_mono (by simp)

theorem exists_multiset [DecidableEq α] {T : Finset α} {q : α → ℝ} (p : ∀ t, 0 ≤ q t) (one : ∑ t ∈ T, q t = 1) (D : ℕ) :
    ∃ l : Multiset α, l.card = D ∧ (∀ t ∈ l, t ∈ T ∧ q t ≠ 0) ∧ ∑ t ∈ T, |l.count t - D * q t| ≤ 2 * #T := by
  obtain ⟨u, m, z⟩ := exists_ne_zero_of_sum_ne_zero (one ▸ one_ne_zero)
  have lo t := Nat.floor_le (mul_nonneg D.cast_nonneg (p t))
  have hi t := (Nat.self_sub_floor_lt_one (D * q t)).le
  obtain ⟨d, e⟩ := Nat.exists_eq_add_of_le (show ∑ t ∈ T, ⌊D * q t⌋₊ ≤ D by rify; grw [sum_le_sum fun t _ => lo t, ← mul_sum, one, mul_one])
  refine ⟨∑ t ∈ T, .replicate ⌊D * q t⌋₊ t + .replicate d u, by simp [← e], fun t h => ?_, ?_⟩
  · simp only [Multiset.mem_add, Multiset.mem_sum, Multiset.mem_replicate] at h
    obtain ⟨_, m, n, rfl⟩ | ⟨-, rfl⟩ := h
    exacts [⟨m, fun h => n (by simp [h])⟩, ⟨m, z⟩]
  have a := sum_le_sum (s := T) fun t _ => hi t
  refine (sum_le_sum (g := fun t => 1 + if u = t then (d : ℝ) else 0) fun t m => ?_).trans ?_
  · simp [Multiset.count_sum', Multiset.count_replicate, m]; have := lo t; have := hi t; have := d.cast_nonneg (α := ℝ); grind
  rify at e
  simp [sum_add_distrib, m, ← mul_sum, one] at a ⊢; linarith

end Grand.FarCycle
