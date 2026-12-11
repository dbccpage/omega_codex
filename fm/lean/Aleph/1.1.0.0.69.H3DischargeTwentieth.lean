/-!
Absorbed from `fm/lean/AnomalonCosmos/WitnessedDifference/H3DischargeTwentieth.lean` at `4d1e6e58264779eabeadda9fa27fa1a9e8c8d2f4`.
Declarations keep their statements. Imports of retired modules name the current owner.
-/

/-!
# Twentieth discharge: two orders of three additions meet

Pin: `dbccpage/H3V7N5QF` commit `e38945d146faaa2c60dcae96cb6b6c6c5123bf38`.
Sources: `paper/twentieth/paper.md`, `lean4/Twentieth/Order.lean`, `code/twentieth/order.py`.

Task: record the common end state and the common `addedCount` of two orders of the
same three additions, and compare `addedCount` with the round on the
removal-then-identification path.
Comparison class: from the given state (terms 0 and 1, assertion `0 r 1`), the two
orders of add-term 2, add-term 3, and add assertion `1 r 0`; and the path that
removes `0 r 1` and then identifies the two terms.
Cost measure: the round, which counts moves. `addedCount` is
`(terms + assertions) - (2 + 1)`, a second measure.
The assertion in the triple mentions only terms already present, so either order
is an addition sequence. The 3-term 12-round listing census is not this statement.
Core Lean only. No Mathlib and no declared axiom.
-/

set_option autoImplicit false

namespace WitnessedDifference.H3DischargeTwentieth

structure St where
  t0 : Bool
  t1 : Bool
  t2 : Bool
  t3 : Bool
  a01 : Bool
  a10 : Bool
  deriving DecidableEq, Repr

def given : St :=
  { t0 := true, t1 := true, t2 := false, t3 := false, a01 := true, a10 := false }

def termCount (s : St) : Nat :=
  (if s.t0 then 1 else 0) + (if s.t1 then 1 else 0) +
    (if s.t2 then 1 else 0) + (if s.t3 then 1 else 0)

def assertionCount (s : St) : Nat :=
  (if s.a01 then 1 else 0) + (if s.a10 then 1 else 0)

def addedCount (s : St) : Int :=
  (termCount s + assertionCount s : Int) - ((2 + 1 : Nat) : Int)

inductive Move where
  | addTerm2
  | addTerm3
  | addA10
  | removeArb
  | identify
  deriving DecidableEq, Repr

def apply (s : St) : Move → St
  | .addTerm2 => { s with t2 := true }
  | .addTerm3 => { s with t3 := true }
  | .addA10 => { s with a10 := true }
  | .removeArb => { s with a01 := false }
  | .identify =>
      { s with
        t0 := s.t0 || s.t1
        t1 := false
        a01 := false
        a10 := false }

def run (s : St) : List Move → St
  | [] => s
  | m :: ms => run (apply s m) ms

def cleared : St := apply given Move.removeArb

def oneTerm : St := apply cleared Move.identify

def addedEnd : St :=
  { t0 := true, t1 := true, t2 := true, t3 := true, a01 := true, a10 := true }

def orderA : List Move := [Move.addTerm2, Move.addTerm3, Move.addA10]

def orderB : List Move := [Move.addA10, Move.addTerm3, Move.addTerm2]

theorem added_cleared : addedCount cleared = -1 := by
  decide

theorem added_oneTerm : addedCount oneTerm = -2 := by
  decide

theorem additions_diverge :
    addedCount oneTerm < addedCount cleared ∧
      run given [Move.removeArb] = cleared ∧
      run given [Move.removeArb, Move.identify] = oneTerm ∧
      [Move.removeArb].length = 1 ∧
      [Move.removeArb, Move.identify].length = 2 := by
  decide

theorem order_invariance :
    run given orderA = addedEnd ∧
      run given orderB = addedEnd ∧
      addedCount (run given orderA) = addedCount (run given orderB) ∧
      addedCount addedEnd = 3 := by
  decide

theorem added_count_both_orders :
    addedCount (run given orderA) = 3 ∧ addedCount (run given orderB) = 3 := by
  decide

end WitnessedDifference.H3DischargeTwentieth
