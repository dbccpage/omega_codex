/-!
Absorbed from `fm/lean/AnomalonCosmos/WitnessedDifference/H3DischargeFourteenth.lean` at `4d1e6e58264779eabeadda9fa27fa1a9e8c8d2f4`.
Declarations keep their statements. Imports of retired modules name the current owner.
-/

/-!
# Fourteenth discharge: three-change removal on a finite tagged carrier

Pin: `github.com/dbccpage/H3V7N5QF` commit `e38945d146faaa2c60dcae96cb6b6c6c5123bf38`.
The two-relation census is the Rust walk
`h3_close_fourteen::fourteenth_tagged_census_bound2_rounds5`,
called from `discharge_fourteenth`. This file is the removal on its own carrier.
The finite minimum on the earlier carrier stays there.

Task: reach the one-term leftover from the empty tagged state.
Comparison class: finite sequences of add-term, add-loop, remove-loop, and identify.
Cost measure: the number of changes.
The exhibited sequence has length 3. No shorter sequence in this class ends at the leftover.
The size of the leftover is 1.
-/

set_option autoImplicit false

namespace WitnessedDifference.H3DischargeFourteenth

inductive Act where
  | addTerm
  | addLoop
  | removeLoop
  | identify
  deriving DecidableEq, Repr

inductive Mark where
  | addition
  | removal
  deriving DecidableEq, Repr

structure Carrier where
  terms : Nat
  loops : Nat
  mark : Mark
  deriving DecidableEq, Repr

def origin : Carrier := ⟨0, 0, .addition⟩

def leftover : Carrier := ⟨1, 0, .removal⟩

def Carrier.size (s : Carrier) : Nat := s.terms + s.loops

def step (s : Carrier) : Act → Option Carrier
  | .addTerm => some ⟨s.terms + 1, s.loops, .addition⟩
  | .addLoop => if 0 < s.terms then some ⟨s.terms, s.loops + 1, .addition⟩ else none
  | .removeLoop => if 0 < s.loops then some ⟨s.terms, s.loops - 1, .removal⟩ else none
  | .identify => if 1 < s.terms then some ⟨s.terms - 1, s.loops, .addition⟩ else none

def run (s : Carrier) : List Act → Option Carrier
  | [] => some s
  | k :: ks =>
    match step s k with
    | none => none
    | some t => run t ks

theorem route_three :
    run origin [Act.addTerm, Act.addLoop, Act.removeLoop] = some leftover := by
  rfl

theorem size_one : leftover.size = 1 := rfl

theorem not_in_zero : run origin [] ≠ some leftover := by
  decide

theorem not_in_one (k : Act) : run origin [k] ≠ some leftover := by
  cases k <;> decide

theorem not_in_two (k1 k2 : Act) : run origin [k1, k2] ≠ some leftover := by
  cases k1 <;> cases k2 <;> decide

theorem remove_length_three_size_one :
    run origin [Act.addTerm, Act.addLoop, Act.removeLoop] = some leftover ∧
      leftover.size = 1 ∧
      ∀ ks, run origin ks = some leftover → 3 ≤ ks.length := by
  refine ⟨route_three, size_one, ?_⟩
  intro ks h
  cases ks with
  | nil => exact False.elim (not_in_zero h)
  | cons k ks =>
    cases ks with
    | nil => exact False.elim (not_in_one k h)
    | cons k2 ks =>
      cases ks with
      | nil => exact False.elim (not_in_two k k2 h)
      | cons _ ks3 =>
        exact Nat.le_add_left 3 ks3.length

end WitnessedDifference.H3DischargeFourteenth
