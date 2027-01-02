namespace Calibration

theorem euler41_refuted :
    ¬ (∀ n : Nat, 2 ≤ n^2 + n + 41 ∧
        ∀ a b : Nat, n^2 + n + 41 = a * b → a = 1 ∨ b = 1) := by
  intro h
  have neither : ¬ ((41 : Nat) = 1 ∨ (41 : Nat) = 1) := by decide
  exact neither ((h 40).2 41 41 (by decide))

end Calibration

#check Calibration.euler41_refuted
#print axioms Calibration.euler41_refuted
