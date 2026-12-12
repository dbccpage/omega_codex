/-!
Absorbed from `fm/lean/AnomalonCosmos/WitnessedDifference/H3DischargeTwentysecond.lean` at `4d1e6e58264779eabeadda9fa27fa1a9e8c8d2f4`.
Declarations keep their statements. Imports of retired modules name the current owner.
-/

/-!
# Twenty-second discharge: absolute excess on one finite list

Pin: `dbccpage/H3V7N5QF` commit `e38945d146faaa2c60dcae96cb6b6c6c5123bf38`.
Sources read: `lean4_core/Twentysecond/Merge.lean`, `lean4_core/Twentysecond/Undo.lean`,
`lean4_core/Twentysecond/Record.lean`, `lean4_core/Twentysecond/Seventh.lean`.

`Record.lean` defines `recorded` as the pair `(G.n, (plain G.A).length)`.
That pair is not a triple, so this home records `(n, posExcess, negExcess)`.
`Seventh.lean` states `phi (ofR M) = M.n + M.P.length`.
Background, DER-88: the cost is `n` plus the sum of absolute excess.

Task: evaluate that cost on one finite excess list, add two parts, undo that merge,
record the triple, and compare with the seventh `n + m`.
Comparison class: the list `[(2, 0), (0, 1)]` and the two parts that merge to it, at `n = 2`.
Cost measure: `n` plus the sum of absolute excess. Absolute excess of a slot is the
difference of its two counts.
Bound: on this list the cost is 5, and `n = 2` is at most that cost.
The seventh `n + m` on the positive count is 4, which is not this cost.
-/

set_option autoImplicit false

namespace WitnessedDifference.H3DischargeTwentysecond

def absSlot (s : Nat × Nat) : Nat := (s.1 - s.2) + (s.2 - s.1)

def absSum : List (Nat × Nat) → Nat
  | [] => 0
  | s :: t => absSlot s + absSum t

def cost (n : Nat) (e : List (Nat × Nat)) : Nat := n + absSum e

theorem cost_formula (n : Nat) (e : List (Nat × Nat)) : cost n e = n + absSum e := rfl

def exampleExcess : List (Nat × Nat) := [(2, 0), (0, 1)]

theorem cost_formula_on_example : absSum exampleExcess = 3 ∧ cost 2 exampleExcess = 5 :=
  And.intro rfl rfl

theorem cost_at_least_terms (n : Nat) (e : List (Nat × Nat)) : n ≤ cost n e :=
  Nat.le_add_right n (absSum e)

def partLeft : List (Nat × Nat) := [(1, 0), (0, 0)]

def partRight : List (Nat × Nat) := [(1, 0), (0, 1)]

def mergeSlots : List (Nat × Nat) → List (Nat × Nat) → List (Nat × Nat)
  | a :: as, b :: bs => (a.1 + b.1, a.2 + b.2) :: mergeSlots as bs
  | _, _ => []

theorem merge_adds_excesses : mergeSlots partLeft partRight = exampleExcess := rfl

def signed (s : Nat × Nat) : Int := (s.1 : Int) - (s.2 : Int)

def slotSigned : List (Nat × Nat) → Nat → Int
  | [], _ => 0
  | s :: _, 0 => signed s
  | _ :: t, i + 1 => slotSigned t i

theorem merge_adds_signed :
    slotSigned (mergeSlots partLeft partRight) 0 =
        slotSigned partLeft 0 + slotSigned partRight 0 ∧
      slotSigned (mergeSlots partLeft partRight) 1 =
        slotSigned partLeft 1 + slotSigned partRight 1 := by
  decide

def undoSlots : List (Nat × Nat) → List (Nat × Nat) → List (Nat × Nat)
  | a :: as, b :: bs => (a.1 - b.1, a.2 - b.2) :: undoSlots as bs
  | _, _ => []

theorem undo_returns_parts :
    undoSlots (mergeSlots partLeft partRight) partLeft = partRight := rfl

structure RecTriple where
  n : Nat
  posExcess : Nat
  negExcess : Nat

def sumPos : List (Nat × Nat) → Nat
  | [] => 0
  | s :: t => (s.1 - s.2) + sumPos t

def sumNeg : List (Nat × Nat) → Nat
  | [] => 0
  | s :: t => (s.2 - s.1) + sumNeg t

def recordOf (n : Nat) (e : List (Nat × Nat)) : RecTriple :=
  { n := n, posExcess := sumPos e, negExcess := sumNeg e }

theorem record_of_example :
    recordOf 2 exampleExcess = { n := 2, posExcess := 2, negExcess := 1 } := rfl

def posCount : List (Nat × Nat) → Nat
  | [] => 0
  | s :: t => s.1 + posCount t

def seventhNm (n m : Nat) : Nat := n + m

theorem seventh_cost_not_nm_when_excess_nonzero :
    sumNeg exampleExcess = 1 ∧
      cost 2 exampleExcess = 5 ∧
        seventhNm 2 (posCount exampleExcess) = 4 ∧
          cost 2 exampleExcess ≠ seventhNm 2 (posCount exampleExcess) := by
  decide

end WitnessedDifference.H3DischargeTwentysecond
