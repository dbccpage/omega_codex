namespace Myasi

inductive Move where
  | discharge
  | build
  | enlarge
  | refuse
  deriving DecidableEq, Repr

structure Demand where
  previous : Nat
  discharged : Nat
  born : Nat
  discharged_subset : discharged ≤ previous

def nextCount (a : Demand) : Nat :=
  a.previous - a.discharged + a.born

theorem nextCount_eq (a : Demand) : nextCount a = a.previous - a.discharged + a.born := rfl

def sampleDemand : Demand where
  previous := 3
  discharged := 1
  born := 1
  discharged_subset := by decide

theorem sampleNext : nextCount sampleDemand = 3 := by decide

theorem noDecoder {X R A : Type} (q : X → R) (f : X → A) (x y : X)
    (same : q x = q y) (diff : f x ≠ f y) :
    ¬ ∃ dec : R → A, ∀ z, dec (q z) = f z := by
  intro h
  obtain ⟨dec, hdec⟩ := h
  apply diff
  have hx : dec (q x) = f x := hdec x
  have hy : dec (q y) = f y := hdec y
  rw [← hx, same, hy]

def obs : Unit → Bool := fun _ => true

theorem identityKeepsObstruction : obs () = true ∧ obs (id ()) = true := by
  decide

def twoPointBoundary : Int × Int := (-1, 1)

theorem twoPointNotZero : twoPointBoundary ≠ (0, 0) := by decide

def triangleBoundary (c : Int × Int × Int) : Int × Int × Int :=
  let (x, y, w) := c
  (-x + w, x - y, y - w)

theorem triangleBoundaryCancels : triangleBoundary (1, 1, 1) = (0, 0, 0) := rfl

theorem triangleCycleNotZero : ((1, 1, 1) : Int × Int × Int) ≠ (0, 0, 0) := by decide

def componentsAfterLoop (c : Nat) : Nat := c

def componentsAfterEdge (c : Nat) : Nat := c - 1

theorem loopPreserves (c : Nat) : componentsAfterLoop c = c := rfl

theorem edgeLowers (c : Nat) (h : 0 < c) : componentsAfterEdge c < c :=
  Nat.sub_lt h (Nat.succ_pos 0)

theorem reportGroundedBound (n steps : Nat) (h : steps < n) : steps ≤ n - 1 :=
  Nat.le_sub_one_of_lt h

theorem zeroKRejected : ¬ (0 < (0 : Nat)) := Nat.lt_irrefl 0

structure Enlargement where
  k : Nat
  workingSpelling : Bool
  cheaperAllFail : Bool
  positive : 0 < k

def enlargementAccepted (e : Enlargement) : Bool :=
  e.workingSpelling && e.cheaperAllFail

theorem noZeroEnlargement (k : Nat) (h : k = 0) : ¬ ∃ e : Enlargement, e.k = k := by
  intro hex
  obtain ⟨e, hk⟩ := hex
  have hk0 : 0 < k := by
    rw [← hk]
    exact e.positive
  rw [h] at hk0
  exact Nat.lt_irrefl 0 hk0

structure Receipt where
  move : Move
  before : Bool
  after : Bool
  judgeSameReport : Bool
  splitFiber : Bool

def dischargeAccepted (r : Receipt) : Bool :=
  decide (r.move = Move.discharge) && r.before && !r.after &&
    !(r.judgeSameReport && r.splitFiber)

example : dischargeAccepted ⟨.discharge, true, false, true, false⟩ = true := by decide

example : dischargeAccepted ⟨.discharge, true, false, true, true⟩ = false := by decide

end Myasi
