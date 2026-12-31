import Mathlib

namespace AbsoluteGrothendieck.ResiduesAndForms.C.Odd

def bracket {M : ℕ} [NeZero M] (s : ZMod M) : ℚ :=
  if s = 0 then 1 else (s.val : ℚ) / M

def phi {M : ℕ} [NeZero M] (h : (ZMod M)ˣ) (s : ZMod M) : ℚ :=
  bracket ((h : ZMod M) * s) - bracket s

def odd_additive_step : Prop :=
  ∀ {M : ℕ} [NeZero M] (h : (ZMod M)ˣ) (hyp : ∀ a b : ZMod M, phi h a + phi h b + phi h (-a - b) = 0),
    phi h 0 = 0 ∧ (∀ s, phi h (-s) = -phi h s) ∧
      (∀ a b, phi h (a + b) = phi h a + phi h b) ∧ (∀ s, phi h s = 0) ∧
      (h : ZMod M) = 1

theorem odd_additive_hyp_witness (M : ℕ) [NeZero M] :
    ∀ a b : ZMod M, phi (1 : (ZMod M)ˣ) a + phi 1 b + phi 1 (-a - b) = 0 := by
  intro a b
  simp [phi]

def twoFive : (ZMod 5)ˣ := ⟨2, 3, by decide, by decide⟩

theorem odd_additive_hyp_fails_five :
    phi twoFive 1 + phi twoFive 2 + phi twoFive (-1 - 2) ≠ 0 := by
  have hu : (twoFive : ZMod 5) = 2 := rfl
  have e1 : (2 : ZMod 5) * 1 = 2 := by decide
  have e2 : (2 : ZMod 5) * 2 = 4 := by decide
  have e3 : (-1 - 2 : ZMod 5) = 2 := by decide
  have n1 : (1 : ZMod 5) ≠ 0 := by decide
  have n2 : (2 : ZMod 5) ≠ 0 := by decide
  have n4 : (4 : ZMod 5) ≠ 0 := by decide
  have v1 : (1 : ZMod 5).val = 1 := rfl
  have v2 : (2 : ZMod 5).val = 2 := rfl
  have v4 : (4 : ZMod 5).val = 4 := rfl
  simp only [phi, bracket, hu, e1, e2, e3, n1, n2, n4, if_false, v1, v2, v4]
  norm_num

end AbsoluteGrothendieck.ResiduesAndForms.C.Odd
