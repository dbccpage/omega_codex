import Init
namespace LivePfpCandidate
def supportProb (n : Nat) : Bool := !(n == 0)
theorem prob_mass_zero_sum_free : ∀ w0 w1 : Nat, w0 + w1 = 0 → w0 = 0 ∧ w1 = 0 := by
  intro w0 w1 h; exact Nat.add_eq_zero_iff.mp h
theorem prob_support_commutes : ∀ w0 w1 : Nat, supportProb (w0 + w1) = (supportProb w0 || supportProb w1) := by
  intro w0 w1; cases w0 <;> cases w1 <;> rfl
theorem signed_amplitude_cancels : ∃ a b : Int × Nat, a.1 ≠ 0 ∧ b.1 ≠ 0 ∧ a.2 = b.2 ∧ a.1 + b.1 = 0 := by
  refine ⟨(1, 4), (-1, 4), by decide, by decide, rfl, by decide⟩
end LivePfpCandidate