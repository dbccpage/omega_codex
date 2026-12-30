import Gln.AutomorphicForms.GeneralLinear.SpinorGroup.Statement

open Finset
open scoped Classical

noncomputable section
namespace GeneralLinearForms.Proofs₂.SpinorWalls
open GeneralLinearForms.SpinorDefinitions

def W (n : ℕ) (i : Fin n) : ℤ := 3 ^ (n - i.val)

theorem W_lt {n : ℕ} (a b : Fin n) : W n a < W n b ↔ b < a := by
  unfold W
  rw [pow_lt_pow_iff_right₀ (by norm_num : (1:ℤ) < 3), Fin.lt_def]
  have := a.isLt; have := b.isLt
  omega

theorem W_pos {n : ℕ} (a : Fin n) : 0 < W n a := by unfold W; positivity

theorem W_le {n : ℕ} (a : Fin n) : W n a ≤ 3 ^ n :=
  pow_le_pow_right₀ (by norm_num) (Nat.sub_le _ _)

theorem W_odd {n : ℕ} (a : Fin n) : Odd (W n a) := Odd.pow ⟨1, by norm_num⟩

theorem wall_eq {n : ℕ} {d : Bool} (i j : Fin n) (h) : wall (⟨(i, j), h⟩ : RadicalRoot d n) = W n i + W n j := rfl

theorem wt_f {n : ℕ} (τ : ℤ) (i : Fin n) : wt τ (i, false) = 2 * W n i - τ := by simp [wt, W]

theorem wt_t {n : ℕ} (τ : ℤ) (i : Fin n) : wt τ (i, true) = -(2 * W n i - τ) := by simp [wt, W]

theorem option_elim_none {α β : Type} (a : β) (f : α → β) : (none : Option α).elim a f = a := rfl

theorem option_elim_some {α β : Type} (c : α) (a : β) (f : α → β) : (some c).elim a f = f c := rfl

theorem key {a b c e : ℕ} (h1 : b ≤ a) (hac : a < c) : (3:ℤ) ^ a + 3 ^ b < 3 ^ c + 3 ^ e := by
  have : (3:ℤ) ^ b ≤ 3 ^ a := pow_le_pow_right₀ (by norm_num) h1
  have : (3:ℤ) ^ (a + 1) ≤ 3 ^ c := pow_le_pow_right₀ (by norm_num) hac
  have : (0:ℤ) < 3 ^ e := by positivity
  have : (0:ℤ) < 3 ^ a := by positivity
  have h3 : (3:ℤ) ^ (a + 1) = 3 ^ a * 3 := pow_succ 3 a
  linarith

theorem inj (n : ℕ) (d : Bool) : Function.Injective (wall : RadicalRoot d n → ℤ) := by
  rintro ⟨⟨i, j⟩, hα⟩ ⟨⟨k, l⟩, hβ⟩ h
  have h' : (3:ℤ) ^ (n - i.val) + 3 ^ (n - j.val) = 3 ^ (n - k.val) + 3 ^ (n - l.val) := h
  have le1 : i.val ≤ j.val := by
    rcases hα with hh | hh
    · exact Nat.le_of_lt (Fin.lt_def.mp hh)
    · exact le_of_eq (congrArg Fin.val hh.1)
  have le2 : k.val ≤ l.val := by
    rcases hβ with hh | hh
    · exact Nat.le_of_lt (Fin.lt_def.mp hh)
    · exact le_of_eq (congrArg Fin.val hh.1)
  have := i.isLt; have := j.isLt; have := k.isLt; have := l.isLt
  have e1 : n - i.val = n - k.val := by
    rcases lt_trichotomy (n - i.val) (n - k.val) with c | c | c
    · exact absurd h' (ne_of_lt (key (by omega) c))
    · exact c
    · exact absurd h'.symm (ne_of_lt (key (by omega) c))
  rw [e1, add_right_inj] at h'
  have e2 : n - j.val = n - l.val := by
    have := (pow_le_pow_iff_right₀ (by norm_num : (1:ℤ) < 3)).mp h'.le
    have := (pow_le_pow_iff_right₀ (by norm_num : (1:ℤ) < 3)).mp h'.ge
    omega
  have : i = k := Fin.ext (by omega)
  have : j = l := Fin.ext (by omega)
  subst_vars
  rfl

theorem cN_eq_card_filter_add_card_filter {n : ℕ} (d : Bool) (τ : ℤ) (i : Fin n) : cN d τ i =
    #(univ.filter fun m : Fin n => (i < m ∨ (i = m ∧ d = true)) ∧ W n i + W n m < τ) +
    #(univ.filter fun m : Fin n => m < i ∧ W n m + W n i < τ) := by
  unfold cN
  rw [← card_filter_add_card_filter_not (s := univ.filter fun β : RadicalRoot d n => wall β < τ ∧ (i = β.1.1 ∨ i = β.1.2))
    (fun β : RadicalRoot d n => β.1.1 = i)]
  congr 1
  · symm
    refine card_bij (fun m hm => ⟨(i, m), (mem_filter.mp hm).2.1⟩) ?_ ?_ ?_
    · intro m hm
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hm).2.2, Or.inl rfl⟩, rfl⟩
    · intro a ha b hb h
      simpa using congrArg (fun β : RadicalRoot d n => β.1.2) h
    · intro β hβ
      obtain ⟨hβ1, h1⟩ := mem_filter.mp hβ
      obtain ⟨-, hw, -⟩ := mem_filter.mp hβ1
      refine ⟨β.1.2, mem_filter.mpr ⟨mem_univ _, ?_, ?_⟩, Subtype.ext (Prod.ext h1.symm rfl)⟩
      · rcases β.2 with h | h
        · rw [← h1]; exact Or.inl h
        · rw [← h1]; exact Or.inr h
      · have : wall β = W n β.1.1 + W n β.1.2 := rfl
        rw [this, h1] at hw; exact hw
  · symm
    refine card_bij (fun m hm => ⟨(m, i), Or.inl (mem_filter.mp hm).2.1⟩) ?_ ?_ ?_
    · intro m hm
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hm).2.2, Or.inr rfl⟩,
        ne_of_lt (mem_filter.mp hm).2.1⟩
    · intro a ha b hb h
      simpa using congrArg (fun β : RadicalRoot d n => β.1.1) h
    · intro β hβ
      obtain ⟨hβ1, h1⟩ := mem_filter.mp hβ
      obtain ⟨-, hw, hi⟩ := mem_filter.mp hβ1
      have h2 : β.1.2 = i := by
        rcases hi with h | h
        · exact absurd h.symm h1
        · exact h.symm
      refine ⟨β.1.1, mem_filter.mpr ⟨mem_univ _, ?_, ?_⟩, Subtype.ext (Prod.ext rfl h2.symm)⟩
      · rcases β.2 with h | h
        · rw [← h2]; exact h
        · exact absurd (h.1.trans h2) h1
      · have : wall β = W n β.1.1 + W n β.1.2 := rfl
        rw [this, h2] at hw; exact hw

theorem card_or {n : ℕ} (d : Bool) (j : Fin n) :
    #(univ.filter fun m : Fin n => j < m ∨ (j = m ∧ d = true)) = n - 1 - j.val + d.toNat := by
  have := j.isLt
  cases d
  · have e : univ.filter (fun m : Fin n => j < m ∨ (j = m ∧ false = true)) = Ioi j := by
      ext m; simp
    rw [e, Fin.card_Ioi]; rfl
  · have e : univ.filter (fun m : Fin n => j < m ∨ (j = m ∧ true = true)) = Ici j := by
      ext m; simp [le_iff_lt_or_eq]
    rw [e, Fin.card_Ici, Bool.toNat_true]; omega

end GeneralLinearForms.Proofs₂.SpinorWalls
