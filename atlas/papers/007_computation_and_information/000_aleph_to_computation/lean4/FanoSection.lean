import Computation.FanoRetractionAndMatchgates

namespace ComputationReview.FanoSection

open OmegaCodex.Computation.WitnessedDifferenceErasure
open OmegaCodex.Computation.FanoRetractionAndMatchgates

/-- Occupied bits say that a hidden port agrees with the recorded pole. -/
theorem legal_iff_at_most_one (a u v w z : Bool) :
    six a a a u v w z = true ↔ ([u, v, w, z].count a ≤ 1) := by
  cases a <;> cases u <;> cases v <;> cases w <;> cases z <;> decide

def signTally (a neg : Bool) : Nat :=
  sumBoolNat fun u => sumBoolNat fun v => sumBoolNat fun w => sumBoolNat fun z =>
    if six a a a u v w z && (negativeExchange a u v == neg) then 1 else 0

theorem signs_at_each_pole (a : Bool) :
    signTally a false = 2 ∧ signTally a true = 3 := by cases a <;> decide

/-- This records the unique exceptional port or the absence of one. -/
def exceptional (a u v w z : Bool) : Fin 5 :=
  if u == a then 1 else if v == a then 2 else if w == a then 3 else if z == a then 4 else 0

def ports (a : Bool) (k : Fin 5) : List Bool :=
  ([1, 2, 3, 4] : List (Fin 5)).map fun i => if i == k then a else !a

theorem restore_ports (a u v w z : Bool) (legal : six a a a u v w z = true) :
    ports a (exceptional a u v w z) = [u, v, w, z] := by
  revert legal
  cases a <;> cases u <;> cases v <;> cases w <;> cases z <;> decide

theorem all_five_codes_used (a : Bool) : ∀ k : Fin 5, ∃ u v w z : Bool,
    six a a a u v w z = true ∧ exceptional a u v w z = k := by
  cases a <;> decide

end ComputationReview.FanoSection
