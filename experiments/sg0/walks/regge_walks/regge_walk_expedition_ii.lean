-- UNEXECUTED Lean sketch. Not CHECKED and not executable in this run.
import Mathlib.Data.Rat.Defs

structure ExtQ where
  finite : Bool
  val : Rat

def ExtQ.infinity : ExtQ := { finite := false, val := 0 }
def ExtQ.zero : ExtQ := { finite := true, val := 0 }

-- A finite quasi-pseudometric matrix with optional entries would be encoded as
-- Option Rat.  The following states only the intended propositional surface.
def TriangleInequality {n : Nat} (d : Nat → Nat → Option Rat) : Prop :=
  ∀ i j k,
    d i i = some 0 ∧
    (∀ x, match d i j with
      | none => True
      | some v => (0 : Rat) ≤ v) ∧
    (match d i j, d i k, d k j with
      | some v, some a, some b => v ≤ a + b
      | none, some a, some b => False
      | _, _, _ => True)

-- Unproved and unexecuted sketch only:
theorem shortest_closure_triangle
    {n : Nat} (edge : Nat → Nat → Option Rat) :
    ∃ d : Nat → Nat → Option Rat, TriangleInequality d := by
  sorry


-- UNEXECUTED ILLUSTRATIVE LEAN TEXT; NOT CHECKED.
-- This run cannot execute Lean.
example : (82 : ℚ) / 29 > 2 := by
  norm_num


