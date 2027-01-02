namespace OmegaCodex

theorem calibration_refutation :
    ¬ (∀ n : Nat,
      2 ≤ n * n + n + 41 ∧
      ∀ d : Nat, (∃ k : Nat, n * n + n + 41 = d * k) →
        d = 1 ∨ d = n * n + n + 41) := by
  intro h
  have hd : ∃ k : Nat, 40 * 40 + 40 + 41 = 41 * k :=
    ⟨41, rfl⟩
  have hbad : (41 : Nat) = 1 ∨ (41 : Nat) = 1681 :=
    (h 40).2 41 hd
  have hn : ¬ ((41 : Nat) = 1 ∨ (41 : Nat) = 1681) := by
    decide
  exact hn hbad

end OmegaCodex

#check OmegaCodex.calibration_refutation
#print axioms OmegaCodex.calibration_refutation
