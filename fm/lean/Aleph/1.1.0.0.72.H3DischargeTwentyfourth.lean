/-!
Absorbed from `fm/lean/AnomalonCosmos/WitnessedDifference/H3DischargeTwentyfourth.lean` at `4d1e6e58264779eabeadda9fa27fa1a9e8c8d2f4`.
Declarations keep their statements. Imports of retired modules name the current owner.
-/

/-!
# Twenty-fourth file remainder: one filled-mark list

Pin: `github.com/dbccpage/H3V7N5QF` commit `e38945d146faaa2c60dcae96cb6b6c6c5123bf38`.
Headlines read: `lean4_core/Twentyfourth/Map.lean`, `Record.lean`, `Rename.lean`, `Swap.lean`.
Reading C-I3 is the finite account on DER-9302. This file does not restate it.
Filled-mark cost and told-iff stay on DER-148. They are not restated.

Layer: formal distinction. One list of marks, one swap of terms 0 and 1,
and two concrete states that share a record triple.
-/

set_option autoImplicit false

namespace WitnessedDifference.H3DischargeTwentyfourth

inductive Rel where
  | r
  | s

def relIs : Rel → Rel → Bool
  | Rel.r, Rel.r => true
  | Rel.s, Rel.s => true
  | _, _ => false

structure Atom where
  q : Rel
  x : Nat
  y : Nat

def swap01 : Nat → Nat
  | 0 => 1
  | 1 => 0
  | n + 2 => n + 2

def imageAt (s : List Bool) (i : Nat) : Bool :=
  s.getD i false

def swapHead : List Bool → List Bool
  | a :: b :: rest => b :: a :: rest
  | s => s

def filledCount : List Bool → Nat
  | [] => 0
  | b :: t => (if b then 1 else 0) + filledCount t

def countQ (q : Rel) : List Atom → Nat
  | [] => 0
  | a :: t => (if relIs a.q q then 1 else 0) + countQ q t

def countLoop (q : Rel) (x : Nat) : List Atom → Nat
  | [] => 0
  | a :: t =>
    (if relIs a.q q && a.x == x && a.y == x then 1 else 0) + countLoop q x t

/-- Filled, and the loop counts in the two relations agree. -/
def balanceBit (ms : List Bool) (A : List Atom) (x : Nat) : Bool :=
  imageAt ms x && countLoop Rel.r x A == countLoop Rel.s x A

def recordOf (n : Nat) (A : List Atom) : Nat × Nat × Nat :=
  (n, countQ Rel.r A, countQ Rel.s A)

/-- One state. Term 0 is filled. Term 1 is not. No atoms, so each balance bit is the mark. -/
def oneState : List Bool := [true, false]

def noAtoms : List Atom := []

def renamedState : List Bool := swapHead oneState

/-- `a b; ara` with term 0 filled. -/
def loopAtoms : List Atom := [⟨Rel.r, 0, 0⟩]

def marksLoop : List Bool := [true, false]

/-- `a b; arb` with both terms filled. -/
def pairAtoms : List Atom := [⟨Rel.r, 0, 1⟩]

def marksPair : List Bool := [true, true]

/-- Map. The swap of names 0 and 1 sends the filled mark at 0 to the renamed mark. -/
theorem map_one_swap :
    imageAt oneState 0 = true ∧
    swap01 0 = 1 ∧
    imageAt renamedState 0 = imageAt oneState (swap01 0) ∧
    imageAt renamedState 1 = imageAt oneState (swap01 1) ∧
    imageAt renamedState (swap01 0) = imageAt oneState 0 :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- Record. Two filled states share `(2, 1, 0)`. The balance bits differ. -/
theorem record_two_filled :
    recordOf 2 loopAtoms = (2, 1, 0) ∧
    recordOf 2 pairAtoms = (2, 1, 0) ∧
    balanceBit marksLoop loopAtoms 0 = false ∧
    balanceBit marksLoop loopAtoms 1 = false ∧
    balanceBit marksPair pairAtoms 0 = true ∧
    balanceBit marksPair pairAtoms 1 = true :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Rename. Length and filled count are unchanged under that swap. -/
theorem rename_keeps_count :
    renamedState.length = oneState.length ∧
    filledCount renamedState = filledCount oneState ∧
    filledCount oneState = 1 ∧
    oneState.length = 2 :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- Swap. On this state, swapping terms 0 and 1 twice returns the list. -/
theorem swap_twice_id :
    swapHead (swapHead oneState) = oneState ∧
    swap01 (swap01 0) = 0 ∧
    swap01 (swap01 1) = 1 :=
  ⟨rfl, rfl, rfl⟩

/-- Swap. The balance bit of each term is the bit at its image, not a flipped bit. -/
theorem swap_keeps_balance_bit :
    balanceBit renamedState noAtoms (swap01 0) = balanceBit oneState noAtoms 0 ∧
    balanceBit renamedState noAtoms (swap01 1) = balanceBit oneState noAtoms 1 ∧
    balanceBit oneState noAtoms 0 = true ∧
    balanceBit oneState noAtoms 1 = false :=
  ⟨rfl, rfl, rfl, rfl⟩

end WitnessedDifference.H3DischargeTwentyfourth
