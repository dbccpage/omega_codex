/-!
Absorbed from `fm/lean/AnomalonCosmos/WitnessedDifference/H3DischargeSixteenth.lean` at `4d1e6e58264779eabeadda9fa27fa1a9e8c8d2f4`.
Declarations keep their statements. Imports of retired modules name the current owner.
-/

/-!
# Sixteenth discharge: potential on four one-term states

Pin: `dbccpage/H3V7N5QF` commit `e38945d146faaa2c60dcae96cb6b6c6c5123bf38`.
Sources: `paper/sixteenth/paper.md`, `lean4/Sixteenth/Step.lean`, `lean4/Sixteenth/Cost.lean`.
The four states and the totals match `H3AccountSixteenth`.

Task: send a one-term record to its r count, s count, and recorded pairs,
and record that identification keeps those three and loses one term.
Comparison class: the four one-term states empty, term, loop, and pair, whose potential is at most 2.
Cost measure: recorded pairs, and the one term identification drops.
This fragment has 4 results and 16 pairs.
The 27889-pair statement is not this census. That wording stays open as OWE-26.
Reach for every record state is not stated here.
Core Lean only. No Mathlib.
-/

set_option autoImplicit false

namespace WitnessedDifference.H3DischargeSixteenth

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
  refine ⟨rfl, rfl, rfl, ?_⟩
  match h : t.n with
  | 0 =>
    exact False.elim (Nat.not_lt_zero 0 (h ▸ hn))
  | Nat.succ n =>
    have hnId : (identify t).n = t.n - 1 := rfl
    rw [hnId, h, Nat.succ_sub_one]

inductive One where
  | empty
  | term
  | loop
  | pair
  deriving DecidableEq, Repr

def oneN : One → Nat
  | .empty => 0
  | .term => 1
  | .loop => 1
  | .pair => 1

def onePot : One → Nat
  | .empty => 0
  | .term => 1
  | .loop => 2
  | .pair => 2

theorem potential_empty : onePot One.empty = 0 := rfl

theorem potential_term : onePot One.term = 1 := rfl

theorem potential_loop : onePot One.loop = 2 := rfl

theorem potential_pair : onePot One.pair = 2 := rfl

theorem one_term_bounds (s : One) : oneN s ≤ 1 ∧ onePot s ≤ 2 := by
  cases s with
  | empty =>
    exact ⟨@Nat.le.step 0 0 (@Nat.le.refl 0), @Nat.le.step 0 1 (@Nat.le.step 0 0 (@Nat.le.refl 0))⟩
  | term =>
    exact ⟨@Nat.le.refl 1, @Nat.le.step 1 1 (@Nat.le.refl 1)⟩
  | loop =>
    exact ⟨@Nat.le.refl 1, @Nat.le.refl 2⟩
  | pair =>
    exact ⟨@Nat.le.refl 1, @Nat.le.refl 2⟩

def totals : One → Totals
  | .empty => ⟨0, 0, 0, 0⟩
  | .term => ⟨1, 0, 0, 0⟩
  | .loop => ⟨1, 1, 0, 1⟩
  | .pair => ⟨1, 1, 1, 2⟩

theorem totals_empty : totals One.empty = ⟨0, 0, 0, 0⟩ := rfl

theorem totals_term : totals One.term = ⟨1, 0, 0, 0⟩ := rfl

theorem totals_loop : totals One.loop = ⟨1, 1, 0, 1⟩ := rfl

theorem totals_pair : totals One.pair = ⟨1, 1, 1, 2⟩ := rfl

theorem identify_pair : identify (totals One.pair) = ⟨0, 1, 1, 2⟩ := rfl

def fragment : List One := [One.empty, One.term, One.loop, One.pair]

theorem one_term_four : fragment.length = 4 := rfl

theorem one_term_pairs : fragment.length * fragment.length = 16 := rfl

/-- Sixteen recorded pairs on the four states. The 27889-pair statement is not this census. -/
theorem open_pair_wording_is_not_this_census :
    fragment.length * fragment.length = 16 ∧ fragment.length * fragment.length ≠ 27889 := by
  refine ⟨one_term_pairs, ?_⟩
  intro h
  have h16 : (16 : Nat) ≠ 27889 := by decide
  exact False.elim (h16 h)

end WitnessedDifference.H3DischargeSixteenth
