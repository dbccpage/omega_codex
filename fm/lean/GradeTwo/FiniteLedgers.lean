import Std

namespace GradeTwo.FiniteLedgers

abbrev Point := Int × Int
def charge (a b : Point) : Int := 2 * (a.1*b.2 - a.2*b.1)
def advance (c : Int) (a b : Point) : Point := ((2-c)*b.1-a.1, (2-c)*b.2-a.2)

theorem stationary_charge (c : Int) (a b : Point) :
    charge b (advance c a b) = charge a b := by
  apply congrArg (2 * ·)
  change b.1 * ((2-c)*b.2-a.2) - b.2 * ((2-c)*b.1-a.1) = _
  rw [Int.mul_sub, Int.mul_sub, ← Int.mul_assoc, ← Int.mul_assoc]
  rw [show b.1 * (2-c) * b.2 = b.2 * (2-c) * b.1 by ac_rfl,
    Int.mul_comm b.1 a.2, Int.mul_comm b.2 a.1]
  omega

theorem unrestricted_charge_moves :
    charge (1,0) (0,1) ≠ charge (0,1) (1,0) := by decide

def grid : List Point := [-2,-1,0,1,2].flatMap fun x : Int => [-2,-1,0,1,2].map fun y => (x,y)

def movingFrom (q : List Point) (a : Point) : Nat :=
  (q.map fun b => q.countP fun d => charge a b != charge b d).sum

def sparse := grid.zipIdx.filterMap fun (p,i) => if i % 2 = 0 then some p else none

set_option maxRecDepth 32768 in
set_option maxHeartbeats 3000000 in
theorem ladder_counts :
    5 * grid.length ^ 2 * 3 = 9375 ∧
    ((grid.filter fun a => 2*a.1*a.2 != 0).length * grid.length) = 400 ∧
    5 * grid.length ^ 2 = 3125 ∧ sparse.length ^ 3 = 2197 ∧
    (sparse.map (movingFrom sparse)).sum = 1528 := by decide

/- At the separation base there are two data, no forms, and one required pair.
Only a unary form paid with its own instance survives cost-two pruning. -/
inductive Event where
  | datum | form | inst (arg : Nat)
  deriving DecidableEq
structure State where
  dataCount : Nat := 2
  formCount : Nat := 0
  instances : List Nat := []
  deriving DecidableEq

def step (s : State) : Event → Option State
  | .datum => some {s with dataCount := s.dataCount+1}
  | .form => some {s with formCount := s.formCount+1}
  | .inst d => if s.formCount = 0 || d ≥ s.dataCount then none
    else some {s with instances := d :: s.instances}

def run (events : List Event) : Option State := events.foldlM step {}
def separates (events : List Event) : Bool :=
  match run events with
  | none => false
  | some s => s.instances.contains 0 != s.instances.contains 1

def candidates : List (List Event) :=
  [[], [.datum], [.form]] ++ (List.range 2).map fun d => [.form,.inst d]

def price (events : List Event) : Nat := events.length + events.length

theorem stage_five_costs :
    candidates.filter separates = [[.form,.inst 0],[.form,.inst 1]] ∧
    (candidates.map price).sum = 12 ∧
    ((candidates.filter separates).map price) = [4,4] ∧
    run [.inst 0] = none := by decide

end GradeTwo.FiniteLedgers
