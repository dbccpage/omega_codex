/-!
Absorbed from `fm/lean/AnomalonCosmos/WitnessedDifference/H3AccountTwentieth.lean` at `4d1e6e58264779eabeadda9fa27fa1a9e8c8d2f4`.
Declarations keep their statements. Imports of retired modules name the current owner.
-/

/-!
# Twentieth seed: additions and the round diverge

Pin: `dbccpage/H3V7N5QF` commit `e38945d146faaa2c60dcae96cb6b6c6c5123bf38`.
Sources: `paper/twentieth/paper.md`, `lean4/Twentieth/Order.lean`
(`addedCount`, `added_cleared`, `added_oneTerm`, `additions_diverge`, `reach_cleared`).

Task: compare the number of terms and assertions added, against the number of changes,
for the state reached by deleting `arb` and for the one-term state reached after that.
Comparison class: removal of `(0, 1)` and then identification of the two terms, starting from `arb`.
Cost measure: the round, which counts changes. `addedCount` is a different measure.
Deleting `arb` takes 1 change and adds `-1`. The one-term state takes 2 changes and adds `-2`.
Fewer additions, and more changes. The order-invariance census is not this theorem.
Core Lean only. No Mathlib, no proof placeholder, no declared postulate.
-/

set_option autoImplicit false

namespace WitnessedDifference.H3AccountTwentieth

structure St where
  n : Nat
  assertions : Nat
  deriving DecidableEq, Repr

def givenA : St := ⟨2, 1⟩
def cleared : St := ⟨2, 0⟩
def oneTerm : St := ⟨1, 0⟩

def addedCount (s : St) : Int :=
  (s.n + s.assertions : Int) - ((givenA.n + givenA.assertions : Nat) : Int)

inductive Kind where
  | removeArb
  | identify
  deriving DecidableEq, Repr

def step (s : St) : Kind → Option St
  | .removeArb => if s = givenA then some cleared else none
  | .identify => if s = cleared then some oneTerm else none

def run (s : St) : List Kind → Option St
  | [] => some s
  | k :: ks =>
    match step s k with
    | none => none
    | some t => run t ks

theorem added_cleared : addedCount cleared = -1 := by
  simp [addedCount, cleared, givenA]

theorem added_oneTerm : addedCount oneTerm = -2 := by
  simp [addedCount, oneTerm, givenA]

theorem reach_cleared : run givenA [Kind.removeArb] = some cleared := by
  simp [run, step, givenA, cleared]

theorem reach_oneTerm : run givenA [Kind.removeArb, Kind.identify] = some oneTerm := by
  simp [run, step, givenA, cleared, oneTerm]

theorem additions_diverge :
    addedCount oneTerm < addedCount cleared ∧
      run givenA [Kind.removeArb] = some cleared ∧
      run givenA [Kind.removeArb, Kind.identify] = some oneTerm := by
  refine ⟨?_, reach_cleared, reach_oneTerm⟩
  simp [added_oneTerm, added_cleared]

end WitnessedDifference.H3AccountTwentieth
