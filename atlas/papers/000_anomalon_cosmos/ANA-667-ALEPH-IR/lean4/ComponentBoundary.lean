import Init

/-!
# Component boundary

AuthorityEffect: None.

Five module paths. `flatten` joins component text with `.` and forgets
whether a component was quoted. `parent` drops the last component and
fixes the empty path. On these five paths, `flatten` lands in four
displays, and the only collision is `abc` with `aQuoted`. One application
of `parent` separates that pair. Agreement of `flatten` on the first four
iterates of `parent` is equality, so the stable partition has five classes.

This file does not identify a Lean module resolver. Quoted components,
package identity, search paths, and ambiguous imports stay outside it.
-/

namespace AlephIR.ComponentBoundary

inductive Path where
  | nil
  | a
  | ab
  | abc
  | aQuoted
  deriving DecidableEq, Repr

inductive Display where
  | empty
  | a
  | ab
  | abc
  deriving DecidableEq, Repr

def flatten : Path → Display
  | .nil => .empty
  | .a => .a
  | .ab => .ab
  | .abc => .abc
  | .aQuoted => .abc

def parent : Path → Path
  | .nil => .nil
  | .a => .nil
  | .ab => .a
  | .abc => .ab
  | .aQuoted => .a

def paths : List Path := [.nil, .a, .ab, .abc, .aQuoted]

def displays : List Display := [.empty, .a, .ab, .abc]

theorem flatten_collision : flatten .abc = flatten .aQuoted := rfl

theorem parent_separates : parent .abc ≠ parent .aQuoted := by decide

theorem parent_displays :
    flatten (parent .abc) = .ab ∧ flatten (parent .aQuoted) = .a := by
  decide

theorem flatten_lands (p : Path) : flatten p ∈ displays := by
  cases p <;> decide

theorem display_hit (d : Display) : ∃ p : Path, flatten p = d := by
  cases d
  · exact ⟨.nil, rfl⟩
  · exact ⟨.a, rfl⟩
  · exact ⟨.ab, rfl⟩
  · exact ⟨.abc, rfl⟩

/-- The only unequal pair with the same `flatten` image is `abc` and `aQuoted`. -/
theorem sole_flatten_collision (p q : Path) :
    (decide (flatten p = flatten q) && decide (p ≠ q)) =
      ((decide (p = .abc) && decide (q = .aQuoted)) ||
        (decide (p = .aQuoted) && decide (q = .abc))) := by
  cases p <;> cases q <;> rfl

/-- `flatten` agrees on the path and on three successive parents. -/
def stableBit (p q : Path) : Bool :=
  decide (flatten p = flatten q) &&
    decide (flatten (parent p) = flatten (parent q)) &&
    decide (flatten (parent (parent p)) = flatten (parent (parent q))) &&
    decide (flatten (parent (parent (parent p))) = flatten (parent (parent (parent q))))

theorem stableBit_iff_eq (p q : Path) : stableBit p q = decide (p = q) := by
  cases p <;> cases q <;> rfl

end AlephIR.ComponentBoundary
