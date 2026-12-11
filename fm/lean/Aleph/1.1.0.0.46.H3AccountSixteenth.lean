/-!
Absorbed from `fm/lean/AnomalonCosmos/WitnessedDifference/H3AccountSixteenth.lean` at `4d1e6e58264779eabeadda9fa27fa1a9e8c8d2f4`.
Declarations keep their statements. Imports of retired modules name the current owner.
-/

/-!
# Sixteenth seed: the totals map on the one-term fragment

Pin: `dbccpage/H3V7N5QF` commit `e38945d146faaa2c60dcae96cb6b6c6c5123bf38`.
Sources: `paper/sixteenth/paper.md`, `lean4/Sixteenth/Step.lean`, `lean4/Sixteenth/Cost.lean`.

Task: send a one-term record to its r count, s count, and recorded pairs,
and show that identification keeps those three and loses one term.
Comparison class: the four one-term states whose potential is at most 2.
Cost measure: recorded pairs, and the one term identification drops.
This fragment has 4 results and `4 * 4 = 16` pairs.
The search of 27889 pairs stays the Rust census `carrying_census`.
Core Lean only. Mathlib stays out. Each proof is closed.
-/

set_option autoImplicit false

namespace WitnessedDifference.H3AccountSixteenth

structure Totals where
  n : Nat
  rCount : Nat
  sCount : Nat
  recorded : Nat
  deriving DecidableEq, Repr

def identify (t : Totals) : Totals := { t with n := t.n - 1 }

theorem identify_keeps (t : Totals) (hn : 0 < t.n) :
    (identify t).rCount = t.rCount ∧ (identify t).sCount = t.sCount ∧
      (identify t).recorded = t.recorded ∧ (identify t).n + 1 = t.n := by
  simp [identify]
  omega

inductive One where
  | empty
  | term
  | loop
  | pair
  deriving DecidableEq, Repr

def oneN : One → Nat
  | .empty => 0
  | _ => 1

def onePot : One → Nat
  | .empty => 0
  | .term => 1
  | .loop => 2
  | .pair => 2

def totals : One → Totals
  | .empty => ⟨0, 0, 0, 0⟩
  | .term => ⟨1, 0, 0, 0⟩
  | .loop => ⟨1, 1, 0, 1⟩
  | .pair => ⟨1, 1, 1, 2⟩

theorem one_term_bounds (s : One) : oneN s ≤ 1 ∧ onePot s ≤ 2 := by
  cases s <;> decide

def fragment : List One := [.empty, .term, .loop, .pair]

theorem one_term_four : fragment.length = 4 := rfl

theorem one_term_pairs : fragment.length * fragment.length = 16 := by
  simp [one_term_four]

theorem totals_loop : totals .loop = ⟨1, 1, 0, 1⟩ := rfl

theorem totals_pair : totals .pair = ⟨1, 1, 1, 2⟩ := rfl

theorem identify_pair :
    identify (totals .pair) = ⟨0, 1, 1, 2⟩ := rfl

end WitnessedDifference.H3AccountSixteenth
