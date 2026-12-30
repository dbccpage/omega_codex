import Mathlib

namespace AbsoluteGrothendieck.LocalLinesDensityOne.DensityOnePoint
noncomputable section

theorem tr_step {n : ℕ} [NeZero n] (hn : 2 ≤ n) (h : ZMod n) (t : ℕ) (ht : h.val = t)
    (H : ∀ a b c : ZMod n, a.val + b.val + c.val = 2 * n → n < (h * a).val + (h * b).val + (h * c).val)
    (ht1 : 1 ≤ t) (j : ℕ) (hj1 : 1 ≤ j) (hjn : j + 2 ≤ n) (hj : (h * (j : ZMod n)).val = j * t) :
    (h * ((j + 1 : ℕ) : ZMod n)).val = (j + 1) * t := by
  have hlt : ∀ a : ZMod n, a.val < n := fun a => ZMod.val_lt a
  have v1 : (1 : ZMod n).val = 1 := by rw [ZMod.val_one_eq_one_mod, Nat.mod_eq_of_lt (by omega)]
  have vj : (j : ZMod n).val = j := by rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
  have vj1 : ((j + 1 : ℕ) : ZMod n).val = j + 1 := by rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
  have hj0 : (j : ZMod n) ≠ 0 := by intro e; rw [e, ZMod.val_zero] at vj; omega
  have hn1 : (1 : ZMod n) ≠ 0 := by intro e; rw [e, ZMod.val_zero] at v1; omega
  have vm1 : (-1 : ZMod n).val = n - 1 := by rw [ZMod.neg_val, if_neg hn1, v1]
  have vmj : (-(j : ZMod n)).val = n - j := by rw [ZMod.neg_val, if_neg hj0, vj]
  have hH := H (-1) (-(j : ZMod n)) ((j + 1 : ℕ) : ZMod n) (by rw [vm1, vmj, vj1]; omega)
  have ht0 : h ≠ 0 := by intro e; rw [e, ZMod.val_zero] at ht; omega
  have hhj0 : h * (j : ZMod n) ≠ 0 := by
    intro e; rw [e, ZMod.val_zero] at hj
    have := Nat.mul_pos (show 0 < j by omega) (show 0 < t by omega); omega
  rw [show h * -1 = -h by ring, show h * -(j : ZMod n) = -(h * j) by ring, ZMod.neg_val h, if_neg ht0, ht,
    ZMod.neg_val (h * (j : ZMod n)), if_neg hhj0, hj] at hH
  have e2 : h * ((j + 1 : ℕ) : ZMod n) = h * (j : ZMod n) + h := by push_cast; ring
  have hjt : j * t < n := hj ▸ hlt _
  have htn : t < n := ht ▸ hlt h
  rw [e2, ZMod.val_add, hj, ht] at hH ⊢
  rw [Nat.succ_mul]
  generalize j * t = s at hH hjt ⊢
  by_cases hs : s + t < n
  · exact Nat.mod_eq_of_lt hs
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hH
    omega

theorem unit_eq_one_of_lt_triple_val_sum (M : ℕ+) (h : ZMod M) (hu : IsUnit h)
    (H : ∀ a b c : ZMod M, a.val + b.val + c.val = 2 * (M : ℕ) → (M : ℕ) < (h * a).val + (h * b).val + (h * c).val) :
    h = 1 := by
  obtain ⟨n, hn⟩ : ∃ n : ℕ, n = (M : ℕ) := ⟨_, rfl⟩
  have hn0 : 0 < n := hn ▸ M.pos
  revert h
  rw [← hn]
  intro h hu H
  have : NeZero n := ⟨hn0.ne'⟩
  rcases (show n = 1 ∨ 2 ≤ n by omega) with h1 | h2
  · have : Subsingleton (ZMod n) := ZMod.subsingleton_iff.2 h1
    exact Subsingleton.elim _ _
  have : Fact (1 < n) := ⟨by omega⟩
  have v1 : (1 : ZMod n).val = 1 := ZMod.val_one n
  have ht0 : h.val ≠ 0 := fun e => hu.ne_zero ((ZMod.val_eq_zero h).1 e)
  refine ZMod.val_injective n ?_
  rw [v1]
  have key : ∀ j : ℕ, 1 ≤ j → j + 1 ≤ n → (h * (j : ZMod n)).val = j * h.val := by
    intro j hj
    induction j, hj using Nat.le_induction with
    | base => intro _; rw [Nat.cast_one, mul_one, one_mul]
    | succ j hj ih => intro hjn; exact tr_step h2 h h.val rfl H (by omega) j hj hjn (ih (by omega))
  have hk := key (n - 1) (by omega) (by omega)
  have hl : (n - 1) * h.val < n := hk ▸ ZMod.val_lt _
  by_contra hne
  have h2t : 2 ≤ h.val := by omega
  have := Nat.mul_le_mul_left (n - 1) h2t
  generalize (n - 1) * h.val = s at hl this
  omega

end
end AbsoluteGrothendieck.LocalLinesDensityOne.DensityOnePoint
