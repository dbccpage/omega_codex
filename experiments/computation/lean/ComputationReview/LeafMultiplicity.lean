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

end ComputationReview.LeafMultiplicity
