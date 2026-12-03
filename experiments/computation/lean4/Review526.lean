import Computation.LocalReplacementObstructions

/-!
Companion to the review of omega_codex #526, commit 759656e0.
After building Computation.LocalReplacementObstructions, run
    lake env lean Review526.lean
The five lemmas below use the repository's actual nine-port, ten-report patch.
For the chain, identify port 1 of one copy with port 0 of the next. For the
star, identify port 0 of every copy. Each identification shares one port.
A move changes one occurrence. Defect counts the violated reports.
-/

namespace Review526
open OmegaCodex.Computation.WitnessedDifferenceErasure
open OmegaCodex.Computation.LocalReplacementObstructions

def reports : List (Report Nat) := ag23TenPatch 0 1 2 3 4 5 6 7 8

-- With an empty outside context, retaining all three ambient coordinates
-- after merging their names overcounts the legal boundary assignments.
theorem empty_context_counts :
    countModels 3 [] = 8 ∧
    countModels 7 (fanoPatch 0 1 2 3 4 5 6) = 10 ∧
    countModels 9 reports = 2 := by decide +kernel

def defect (state : Nat) : Nat :=
  (reports.filter fun row =>
    !(mixedBit (state.testBit row.anchor) (state.testBit row.left)
      (state.testBit row.right))).length

def walk (state : Nat) : List Nat → List Nat
  | [] => [state]
  | port :: rest => state :: walk (state ^^^ (2 ^ port)) rest

def chainSteps : List Nat := [0, 4, 2, 5, 3, 6, 7, 8, 1]

-- Valid states 79 and 432 are bitwise complements on the nine ports.
-- Entry (port 0) flips first and exit (port 1) flips last. When copies are
-- chained, the last flip of one copy is already the first flip of the next.
theorem chain_route :
    let expected := [0, 2, 2, 2, 2, 2, 2, 1, 1, 0]
    (walk 79 chainSteps).map defect = expected ∧
    (walk 432 chainSteps).map defect = expected ∧
    (walk 79 chainSteps).getLast? = some 432 ∧
    (walk 432 chainSteps).getLast? = some 79 := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
theorem hub_flip_cost : ∀ state : Fin 512,
    2 ≤ defect state.val + defect (state.val ^^^ 1) := by decide +kernel

def beforeHub (copies : List (Fin 512)) : Nat :=
  (copies.map (fun state => defect state.val)).sum

def afterHub (copies : List (Fin 512)) : Nat :=
  (copies.map (fun state => defect (state.val ^^^ 1))).sum

theorem hub_sum (copies : List (Fin 512)) :
    2 * copies.length ≤ beforeHub copies + afterHub copies := by
  induction copies with
  | nil => decide
  | cons state tail ih =>
    have hs := hub_flip_cost state
    simp only [List.length_cons, Nat.mul_succ]
    change 2 * tail.length + 2 ≤ (defect state.val + beforeHub tail) +
      (defect (state.val ^^^ 1) + afterHub tail)
    omega

-- Every valid-to-complement path through a t-copy star flips its hub.
-- At that step the two total defect counts cannot both be below t.
theorem star_peak (copies : List (Fin 512)) :
    copies.length ≤ max (beforeHub copies) (afterHub copies) := by
  have hs := hub_sum copies
  have hl := Nat.le_max_left (beforeHub copies) (afterHub copies)
  have hr := Nat.le_max_right (beforeHub copies) (afterHub copies)
  omega

#print axioms empty_context_counts
#print axioms chain_route
#print axioms hub_flip_cost
#print axioms hub_sum
#print axioms star_peak
end Review526
