namespace FinitePrefixBudget

def spent (charge : Nat → Nat) : Nat → Nat
  | 0 => 0
  | k + 1 => spent charge k + charge k

theorem spending_prefix_invariant (budget charge : Nat → Nat) (horizon : Nat)
    (step : ∀ k, k < horizon → budget (k + 1) + charge k ≤ budget k) :
    ∀ k, k ≤ horizon → spent charge k + budget k ≤ budget 0 := by
  intro k
  induction k with
  | zero => intro _; simp [spent]
  | succ k ih =>
      intro within
      have prior := ih (Nat.le_trans (Nat.le_succ k) within)
      have current := step k (Nat.lt_of_lt_of_le (Nat.lt_succ_self k) within)
      calc
        spent charge (k + 1) + budget (k + 1) =
            spent charge k + (budget (k + 1) + charge k) := by
              simp only [spent, Nat.add_assoc, Nat.add_comm (charge k)]
        _ ≤ spent charge k + budget k := Nat.add_le_add_left current _
        _ ≤ budget 0 := prior

theorem interleaved_lift_event_bound (budget : Nat → Nat) (lift : Nat → Bool) (horizon : Nat)
    (monotone : ∀ k, k < horizon → budget (k + 1) ≤ budget k)
    (drop : ∀ k, k < horizon → lift k = true → budget (k + 1) < budget k) :
    spent (fun k => if lift k then 1 else 0) horizon + budget horizon ≤ budget 0 := by
  apply spending_prefix_invariant budget _ horizon _ horizon (Nat.le_refl _)
  intro k within
  cases marked : lift k with
  | false => simpa [marked] using monotone k within
  | true =>
      have charged : budget (k + 1) + 1 ≤ budget k := drop k within marked
      simpa [marked] using charged

#print axioms spending_prefix_invariant
#print axioms interleaved_lift_event_bound

end FinitePrefixBudget
