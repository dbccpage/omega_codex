import Gln.ForMathlib.NumberTheory.Buildings.Defs

namespace Science.Buildings.AffineWeyl

variable {n : ℕ}

def refl (i : ZMod (n + 1)) (k : ℤ) : ℤ :=
  if (k : ZMod (n + 1)) = i then k + 1 else if (k : ZMod (n + 1)) = i + 1 then k - 1 else k

variable {i j : ZMod (n + 1)} {k : ℤ}

theorem one_ne (hn : 0 < n) (a : ZMod (n + 1)) : a + 1 ≠ a :=
  have : Fact (1 < n + 1) := ⟨by omega⟩
  by simp

theorem two_ne (hn : 0 < n) (hn' : n ≠ 1) (a : ZMod (n + 1)) : a + 1 + 1 ≠ a := fun h =>
  absurd (Nat.le_of_dvd two_pos ((ZMod.natCast_eq_zero_iff 2 (n + 1)).1
    (by push_cast; linear_combination h))) (by omega)

theorem refl_of_eq (h : (k : ZMod (n + 1)) = i) : refl i k = k + 1 := if_pos h

theorem refl_of_ne (h : (k : ZMod (n + 1)) ≠ i) (h' : (k : ZMod (n + 1)) ≠ i + 1) :
    refl i k = k := by rw [refl, if_neg h, if_neg h']

theorem refl_of_succ (hn : 0 < n) (h : (k : ZMod (n + 1)) = i + 1) : refl i k = k - 1 := by
  have := one_ne hn
  rw [refl, if_neg (by grind), if_pos h]

theorem refl_add_one (hn : 0 < n) (h : (k : ZMod (n + 1)) = i) : refl i (k + 1) = k := by
  rw [refl_of_succ hn (by simp [h]), add_sub_cancel_right]

theorem refl_sub_one (h : (k : ZMod (n + 1)) = i + 1) : refl i (k - 1) = k := by
  rw [refl_of_eq (by simp [h]), sub_add_cancel]

theorem refl_refl (hn : 0 < n) (i : ZMod (n + 1)) : Function.Involutive (refl i) := fun k => by
  by_cases h : (k : ZMod (n + 1)) = i
  · rw [refl_of_eq h, refl_add_one hn h]
  by_cases h' : (k : ZMod (n + 1)) = i + 1
  · rw [refl_of_succ hn h', refl_sub_one h']
  · rw [refl_of_ne h h', refl_of_ne h h']

theorem refl_add_period (i : ZMod (n + 1)) (k : ℤ) : refl i (k + (n + 1)) = refl i k + (n + 1) := by
  have : ((k + (n + 1) : ℤ) : ZMod (n + 1)) = k := by
    have := ZMod.natCast_self (n + 1)
    push_cast at this ⊢
    rw [this, add_zero]
  simp only [refl, this]
  split_ifs <;> ring

private theorem refl_comm (hn : 0 < n) (h : i ≠ j) (h₁ : j ≠ i + 1) (h₂ : i ≠ j + 1) (k : ℤ) :
    refl i (refl j k) = refl j (refl i k) := by
  have := one_ne hn
  simp only [refl]
  split_ifs <;> push_cast at * <;> grind

private theorem refl_braid (hn : 0 < n) (hn' : n ≠ 1) (i : ZMod (n + 1)) (k : ℤ) :
    refl i (refl (i + 1) (refl i k)) = refl (i + 1) (refl i (refl (i + 1) k)) := by
  have := one_ne hn
  have := two_ne hn hn'
  by_cases h₀ : (k : ZMod (n + 1)) = i
  · rw [refl_of_eq h₀, refl_of_eq (k := k + 1) (by simp [h₀]),
      refl_of_ne (k := k + 1 + 1) (by push_cast; grind) (by push_cast; grind),
      refl_of_ne (k := k) (by grind) (by grind), refl_of_eq h₀, refl_of_eq (by simp [h₀])]
  by_cases h₁ : (k : ZMod (n + 1)) = i + 1
  · rw [refl_of_succ hn h₁, refl_of_ne (k := k - 1) (by push_cast; grind) (by push_cast; grind),
      refl_sub_one h₁, refl_of_eq h₁,
      refl_of_ne (k := k + 1) (by push_cast; grind) (by push_cast; grind), refl_add_one hn h₁]
  by_cases h₂ : (k : ZMod (n + 1)) = i + 1 + 1
  · rw [refl_of_ne h₀ h₁, refl_of_succ hn h₂, refl_of_succ hn (k := k - 1) (by simp [h₂]),
      refl_of_ne (k := k - 1 - 1) (by push_cast; grind) (by push_cast; grind)]
  · simp only [refl_of_ne h₀ h₁, refl_of_ne h₁ h₂]

private theorem isLiftable (hn : 0 < n) :
    (affineA n).IsLiftable fun i => (refl_refl hn i).toPerm := fun i j => by
  have hr := refl_refl hn
  change _ ^ (if _ then _ else _) = _
  split_ifs with h h₁ h₂
  · ext k
    simp [h, hr j k]
  · simp
  · ext k
    rcases h₂ with rfl | rfl
    · simp [pow_succ, ← refl_braid hn h₁, hr i _, hr (i + 1) _]
    · simp [pow_succ, refl_braid hn h₁, hr j _, hr (j + 1) _]
  · ext k
    rw [not_or] at h₂
    simp [pow_succ, refl_comm hn h h₂.1 h₂.2, hr i _, hr j _]

variable {W : Type*} [Group W]

noncomputable def act (hn : 0 < n) (cs : CoxeterSystem (affineA n) W) : W →* Equiv.Perm ℤ :=
  cs.lift ⟨_, isLiftable hn⟩

def base (i : ZMod (n + 1)) (k : ℤ) : ℤ := (k - i.val - 1) / (n + 1)

end Science.Buildings.AffineWeyl
