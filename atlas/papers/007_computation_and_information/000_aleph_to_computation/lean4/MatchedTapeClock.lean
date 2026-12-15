import Std

namespace ComputationReview.MatchedTapeClock

/-- The total weight of matched contents of each length, summed through a budget. -/
def through (layer : Nat → Int) : Nat → Int
  | 0 => layer 0
  | n + 1 => through layer n + layer (n + 1)

/-- A matched content symbol is emitted on both tape channels. Each input symbol is emitted once. -/
def emitted (layer : Nat → Int) (input ticks : Nat) : Int :=
  if ticks < input then 0 else through layer ((ticks - input) / 2)

theorem stable_iff (layer : Nat → Int) (budget : Nat) :
    (∀ k, budget ≤ k → through layer k = through layer budget) ↔
      ∀ k, budget < k → layer k = 0 := by
  constructor
  · intro stable k hk
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
    have prev := stable j (by omega)
    have next := stable (j + 1) (by omega)
    change through layer j + layer j.succ = through layer budget at next
    rw [prev] at next
    exact Int.add_left_cancel (next.trans (Int.add_zero _).symm)
  · intro bounded k hk
    induction k with
    | zero =>
      obtain rfl : budget = 0 := by omega
      rfl
    | succ j ih =>
      by_cases h : budget ≤ j
      · rw [through, ih h, bounded (j + 1) (by omega), Int.add_zero]
      · obtain rfl : budget = j + 1 := by omega
        rfl

private theorem through_spike (s k : Nat) :
    through (fun j => if j = s then 1 else 0) k = (if s ≤ k then 1 else 0) := by
  induction k with
  | zero => simp [through]; split <;> split <;> omega
  | succ k ih =>
    rw [through, ih]
    split <;> split <;> split <;> omega

/-- Exact emission budget, uniformly over integer weights supported through the stated length. -/
theorem sufficient_ticks_iff (budget input ticks : Nat) :
    (∀ layer : Nat → Int, (∀ k, budget < k → layer k = 0) →
      emitted layer input ticks = through layer budget) ↔ 2 * budget + input ≤ ticks := by
  constructor
  · intro allLayers
    specialize allLayers (fun j => if j = budget then 1 else 0)
      (fun j hj => if_neg (by omega))
    simp only [emitted, through_spike, Nat.le_refl, if_true] at allLayers
    split at allLayers
    · contradiction
    · split at allLayers <;> omega
  · intro enough layer bounded
    rw [emitted, if_neg (by omega)]
    exact (stable_iff layer budget).2 bounded _ (by omega)

end ComputationReview.MatchedTapeClock
