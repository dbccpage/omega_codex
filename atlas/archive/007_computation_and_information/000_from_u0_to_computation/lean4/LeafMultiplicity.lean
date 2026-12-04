import Std

namespace ComputationReview.LeafMultiplicity

/-- Every occurrence in the input list is one assignment being counted. -/
def tally (p : α → Bool) : List α → Nat
  | [] => 0
  | x :: xs => (if p x then 1 else 0) + tally p xs

theorem overlap_identity (xs : List α) (left right : α → Bool) :
    tally left xs + tally right xs =
      tally (fun x => left x || right x) xs + tally (fun x => left x && right x) xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases hl : left x <;> cases hr : right x <;> simp [tally, hl, hr] <;> omega

theorem sum_exact_iff (xs : List α) (left right : α → Bool) :
    tally left xs + tally right xs = tally (fun x => left x || right x) xs ↔
      tally (fun x => left x && right x) xs = 0 := by
  have := overlap_identity xs left right
  omega

theorem guarded_partition (xs : List α) (parent heart : α → Bool) :
    tally (fun x => parent x && heart x) xs + tally (fun x => parent x && !heart x) xs =
      tally parent xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases hp : parent x <;> cases hh : heart x <;> simp [tally, hp, hh] <;> omega

theorem singleton_tests (parent left right : α → Bool) :
    (∀ xs : List α, tally left xs + tally right xs = tally parent xs) ↔
      ∀ x, parent x = (left x || right x) ∧ (left x && right x) = false := by
  constructor
  · intro all x
    have single := all [x]
    cases hp : parent x <;> cases hl : left x <;> cases hr : right x <;>
      simp [tally, hp, hl, hr] at single ⊢
  · intro exactOn xs
    induction xs with
    | nil => rfl
    | cons x xs ih =>
      have spec := exactOn x
      cases hp : parent x <;> cases hl : left x <;> cases hr : right x <;>
        simp [tally, hp, hl, hr] at spec ⊢ <;> omega

theorem equal_totals_can_hide_a_missing_assignment :
    tally id [false, true] + tally id [false, true] = tally (fun _ => true) [false, true] ∧
    tally id [false] + tally id [false] ≠ tally (fun _ => true) [false] := by decide

/-- Signed sum of subsets of at most budget elements among the violated clauses.
    At the next clause, omitting it keeps the sign and including it reverses the sign. -/
def signedSubsets : Nat → Nat → Int
  | 0, _ => 1
  | _ + 1, 0 => 1
  | v + 1, w + 1 => signedSubsets v (w + 1) - signedSubsets v w

theorem full_layer (v w : Nat) (enough : v ≤ w) :
    signedSubsets v w = (if v = 0 then 1 else 0) := by
  induction v generalizing w with
  | zero => rfl
  | succ v ih =>
    cases w with
    | zero => omega
    | succ w => simp [signedSubsets, ih w (by omega), ih (w + 1) (by omega)]

private theorem first_missed_layer (w : Nat) : signedSubsets (w+1) w ≠ 0 := by
  induction w with
  | zero => decide
  | succ w ih =>
    change signedSubsets (w+1) (w+1) - signedSubsets (w+1) w ≠ 0
    rw [full_layer _ _ (Nat.le_refl _)]
    simp only [Nat.add_one_ne_zero, if_false]
    omega

/-- Uniformly recovering the satisfaction bit through v=limit requires budget ≥ limit. -/
theorem layer_budget_iff (limit budget : Nat) :
    (∀ v, v ≤ limit → signedSubsets v budget = (if v = 0 then 1 else 0)) ↔ limit ≤ budget := by
  constructor
  · intro h
    by_cases enough : limit ≤ budget
    · exact enough
    · have read := h (budget + 1) (by omega)
      simp only [Nat.add_one_ne_zero, if_false] at read
      exact False.elim (first_missed_layer budget read)
  · intro bound v hv
    exact full_layer v budget (Nat.le_trans hv bound)

end ComputationReview.LeafMultiplicity
