/-!
Absorbed from `fm/lean/AnomalonCosmos/WitnessedDifference/H3AccountBase.lean` at `4d1e6e58264779eabeadda9fa27fa1a9e8c8d2f4`.
Declarations keep their statements. Imports of retired modules name the current owner.
-/

/-!
# Base seed: two answers at cost zero, and one loop at cost one

Pin: `dbccpage/H3V7N5QF` commit `e38945d146faaa2c60dcae96cb6b6c6c5123bf38`.
Sources: `lean4/H3V7N5QF/Basic.lean`, `lean4/H3V7N5QF/Cost.lean`, `paper/paper.md`,
`code/xry/orbits.py`, `code/xry/cost.py`.

Task: separate the two given anchors from each other and from a single loop.
Comparison class: the three orbits `givenA`, `givenB`, and `looped` on one term.
Cost measure: explored rounds. The two anchors cost 0 and are not one orbit.
The loop costs 1, equal to its round count.
The full orbit census of the pin is not this three-orbit table.
Core Lean only. Mathlib stays out. Each proof is closed.
-/

set_option autoImplicit false

namespace WitnessedDifference.H3AccountBase

inductive Orbit where
  | givenA
  | givenB
  | looped
  deriving DecidableEq, Repr

def costOf : Orbit → Nat
  | .givenA => 0
  | .givenB => 0
  | .looped => 1

def answersAt (c : Nat) : List Orbit :=
  ([.givenA, .givenB, .looped].filter fun o => decide (costOf o = c))

theorem answer_table_zero : answersAt 0 = [.givenA, .givenB] := by
  decide

theorem answer_table_one : answersAt 1 = [.looped] := by
  decide

theorem anchors_same_cost_different_orbit :
    costOf .givenA = costOf .givenB ∧ Orbit.givenA ≠ Orbit.givenB := by
  decide

/-- The loop's cost equals the one explored round. -/
theorem loop_cost_equals_rounds : costOf .looped = 1 := rfl

theorem cost_separates_loop (o : Orbit) (h : costOf o = 0) : o = .givenA ∨ o = .givenB := by
  cases o with
  | givenA => exact Or.inl rfl
  | givenB => exact Or.inr rfl
  | looped => simp [costOf] at h

end WitnessedDifference.H3AccountBase
