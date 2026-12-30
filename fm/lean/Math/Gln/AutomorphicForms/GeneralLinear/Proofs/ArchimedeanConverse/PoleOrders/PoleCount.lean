import Gln.AutomorphicForms.GeneralLinear.ArchimedeanConverse.ReducedGammaFactors

open Complex
open scoped Classical

namespace GeneralLinearForms.Proofs₂.ConversePoleCount
open GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.ArchimedeanConverse

theorem countP_or {α : Type} (a : Multiset α) (p q r : α → Prop) (h : ∀ x, p x → q x ∨ r x) : a.countP p ≤ a.countP q + a.countP r := by
  induction a using Multiset.induction_on with
  | empty => simp
  | cons x a ih =>
    simp only [Multiset.countP_cons]
    by_cases hp : p x
    · rcases h x hp with hq | hr
      · simp only [hp, hq, if_true]; split_ifs <;> omega
      · simp only [hp, hr, if_true]; split_ifs <;> omega
    · simp only [hp, if_false]; split_ifs <;> omega

theorem key (s : ℂ) (x : ℤ × ℂ) (h : ∃ j : ℕ, s + ((x.1 : ℂ) / 2 + x.2) = -j) :
    (∃ j : ℕ, s + (((|x.1| : ℤ) : ℂ) / 2 + x.2) = -j) ∨ ∃ j : ℕ, s + (((-x.1 : ℤ) : ℂ) / 2 + x.2) = 1 + j := by
  obtain ⟨j, hj⟩ := h
  rcases le_total 0 x.1 with h0 | h0
  · left; rw [abs_of_nonneg h0]; exact ⟨j, hj⟩
  · obtain ⟨l, hl⟩ : ∃ l : ℕ, x.1 = -(l : ℤ) := ⟨(-x.1).toNat, by omega⟩
    have e : s + (((l : ℤ) : ℂ) / 2 + x.2) = (l : ℂ) - j := by
      rw [hl] at hj; push_cast at hj ⊢; linear_combination hj
    rcases le_total l j with hlj | hlj
    · left
      rw [abs_of_nonpos h0, hl, neg_neg]
      refine ⟨j - l, ?_⟩
      rw [e, Nat.cast_sub hlj]; ring
    · rcases Nat.eq_or_lt_of_le hlj with heq | hlt
      · left
        rw [abs_of_nonpos h0, hl, neg_neg]
        refine ⟨0, ?_⟩
        rw [e, heq]; simp
      · right
        rw [hl, neg_neg]
        refine ⟨l - j - 1, ?_⟩
        rw [e, Nat.cast_sub (by omega), Nat.cast_sub hlj]; push_cast; ring

theorem main : SymmetricListPoleCountBound := by
  intro a s hS
  have e1 : ((pR a).filter fun p => ∃ j : ℕ, s + p = -j).card = a.countP fun x => ∃ j : ℕ, s + ((x.1 : ℂ) / 2 + x.2) = -j := by
    unfold pR; rw [Multiset.filter_map, Multiset.card_map, Multiset.countP_eq_card_filter]; rfl
  have e2 : pc a s = a.countP fun x => ∃ j : ℕ, s + (((|x.1| : ℤ) : ℂ) / 2 + x.2) = -j := by
    unfold pc lR; rw [Multiset.filter_map, Multiset.card_map, Multiset.countP_eq_card_filter]; rfl
  have e3 : ((pR a).filter fun p => ∃ j : ℕ, s + p = 1 + j).card = a.countP fun x => ∃ j : ℕ, s + (((-x.1 : ℤ) : ℂ) / 2 + x.2) = 1 + j := by
    conv_lhs => rw [← hS]
    unfold pR; rw [Multiset.map_map, Multiset.filter_map, Multiset.card_map, Multiset.countP_eq_card_filter]; rfl
  rw [e1, e2, e3]
  exact countP_or a _ _ _ (key s)

end GeneralLinearForms.Proofs₂.ConversePoleCount
