namespace TwoPulseProjection

-- Density numerators in the |00>, |01>, |10>, |11> basis.
-- Each quarter-turn pulse doubles the common denominator.
abbrev Gaussian := Int × Int
abbrev Matrix := Nat → Nat → Gaussian

def add (x y : Gaussian) : Gaussian := (x.1 + y.1, x.2 + y.2)
def timesI (x : Gaussian) : Gaussian := (-x.2, x.1)
def minusI (x : Gaussian) : Gaussian := (x.2, -x.1)

-- For P = X⊗X, twice U M U† is M + PMP + i MP - i PM.
def pulse (m : Matrix) : Matrix := fun r c =>
  add (add (m r c) (m (3-r) (3-c))) (add (timesI (m r (3-c))) (minusI (m (3-r) c)))

def zeroState : Matrix := fun r c => if r = 0 ∧ c = 0 then (4, 0) else (0, 0)
def independent : Matrix := fun r c => if r = c then (2, 0) else (0, 0)
def oneState : Matrix := fun r c => if r = 3 ∧ c = 3 then (16, 0) else (0, 0)

def entries (n : Nat) (m : Matrix) : List Gaussian :=
  (List.range n).flatMap fun r => (List.range n).map fun c => m r c

def localReport (m : Matrix) : List Gaussian :=
  entries 2 (fun r c => add (m (2*r) (2*c)) (m (2*r+1) (2*c+1))) ++
  entries 2 (fun r c => add (m r c) (m (2+r) (2+c)))

-- Both one-qubit marginals are I/2 with common denominator 8.
theorem same_marginals_after_one :
    localReport (pulse zeroState) = [(4,0),(0,0),(0,0),(4,0),(4,0),(0,0),(0,0),(4,0)] ∧
    localReport (pulse zeroState) = localReport independent := by decide

theorem exact_second_pulse :
    entries 4 (pulse (pulse zeroState)) = entries 4 oneState ∧
    entries 4 (pulse independent) = entries 4 (fun r c => if r = c then (4, 0) else (0, 0)) := by decide

theorem next_marginals_differ :
    localReport (pulse (pulse zeroState)) ≠ localReport (pulse independent) := by decide

end TwoPulseProjection
