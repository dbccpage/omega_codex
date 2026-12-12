/-!
Absorbed from `fm/lean/AnomalonCosmos/WitnessedDifference/H3AccountFourth.lean` at `4d1e6e58264779eabeadda9fa27fa1a9e8c8d2f4`.
Declarations keep their statements. Imports of retired modules name the current owner.
-/

/-!
# Fourth seed: two-term closed form and the bra-once image

Pin: `dbccpage/H3V7N5QF` commit `e38945d146faaa2c60dcae96cb6b6c6c5123bf38`.
Sources: `paper/fourth/paper.md`, `lean4/Fourth/Answers.lean`, `lean4/Fourth/Rename.lean`,
`lean4/Fourth/State.lean`, `lean4/Fourth/Step.lean`.

Task: count the ordered two-term writings of round `r`, and the free writings after bra-once.
Comparison class: indices `i ≤ r`, sent to `(1 + i, r - i)`, and their canonical unordered pairs.
Cost measure: the number of writings. Ordered count is `r + 1`.
The two free counts sum to `r + 2`. Bra-once pairs both sit at least at 1.
The sum of ordered counts through round 100 is `5151`.
Core Lean only. Mathlib stays out. Each proof is closed.
-/

set_option autoImplicit false

namespace WitnessedDifference.H3AccountFourth

def canon (a b : Nat) : Nat × Nat :=
  if a ≤ b then (a, b) else (b, a)

def orderedCount (r : Nat) : Nat := r + 1

def freeCount (r : Nat) : Nat := (r + 1) / 2 + 1

def freeBra (r : Nat) : Nat := r / 2 + 1

theorem ordered_index (r : Nat) : (List.range (r + 1)).length = orderedCount r := by
  simp [orderedCount]

theorem closed_form_sum (r : Nat) : freeCount r + freeBra r = r + 2 := by
  unfold freeCount freeBra
  have hmod := Nat.mod_two_eq_zero_or_one r
  cases hmod with
  | inl he =>
    have hdiv : r = 2 * (r / 2) := by
      have hd := Nat.div_add_mod r 2
      rw [he] at hd
      omega
    have hone : (r + 1) / 2 = r / 2 := by
      rw [hdiv]
      omega
    rw [hone]
    omega
  | inr ho =>
    have hdiv : r = 2 * (r / 2) + 1 := by
      have hd := Nat.div_add_mod r 2
      rw [ho] at hd
      omega
    have hone : (r + 1) / 2 = r / 2 + 1 := by
      rw [hdiv]
      omega
    rw [hone]
    omega

theorem bra_once_positive (r i : Nat) (_hi : i ≤ r) :
    1 ≤ (canon (1 + i) ((r - i) + 1)).1 ∧ 1 ≤ (canon (1 + i) ((r - i) + 1)).2 := by
  unfold canon
  by_cases h : 1 + i ≤ (r - i) + 1
  · rw [if_pos h]
    exact ⟨Nat.le_add_right 1 i, Nat.le_add_left 1 (r - i)⟩
  · rw [if_neg h]
    exact ⟨Nat.le_add_left 1 (r - i), Nat.le_add_right 1 i⟩

theorem free_touches_zero (r : Nat) : (canon (1 + r) 0).1 = 0 := by
  have hle : ¬ 1 + r ≤ 0 := by omega
  simp [canon, hle]

def sumSucc : Nat → Nat
  | 0 => 0
  | n + 1 => sumSucc n + (n + 1)

theorem sumSucc_double : ∀ n, 2 * sumSucc n = n * (n + 1)
  | 0 => rfl
  | n + 1 => by
    rw [sumSucc, Nat.mul_add, sumSucc_double n]
    have h : n * (n + 1) + 2 * (n + 1) = (n + 2) * (n + 1) := by
      rw [← Nat.add_mul]
    rw [h]
    exact Nat.mul_comm (n + 2) (n + 1)

theorem fourth_results_through_100 : sumSucc 101 = 5151 := by
  have h := sumSucc_double 101
  have h2 : (101 : Nat) * 102 = 2 * 5151 := by decide
  omega

end WitnessedDifference.H3AccountFourth
