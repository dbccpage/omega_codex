import Mathlib.Data.Nat.Basic

-- Target 4: No unproductive infinite run wrapper theorem

def max_operations (B : ℕ) (c : ℕ) : ℕ := B / c

theorem bounded_operations (B c ops : ℕ) (hc : c > 0) (h_cost : ops * c ≤ B) :
  ops ≤ max_operations B c := by
  exact (Nat.le_div_iff_mul_le hc).mpr h_cost
