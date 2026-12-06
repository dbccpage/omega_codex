-- Core Lean 4 only. No Mathlib, no sorry, no Classical.choice.
set_option autoImplicit false

namespace GrokCosmos

/-- Item cost, glyph tally, carrier cardinality, demand, homological degree.
    A 5-tuple of counters. Not one constant sequence.
    The numerals are toys, not a census and not a degree theorem. -/
def g39Counters : Nat × Nat × Nat × Nat × Nat :=
  (2, 3, 4, 5, 6)

theorem g39_not_constant :
    g39Counters.1 ≠ g39Counters.2.1 ∧
    g39Counters.2.1 ≠ g39Counters.2.2.1 ∧
    g39Counters.2.2.1 ≠ g39Counters.2.2.2.1 ∧
    g39Counters.2.2.2.1 ≠ g39Counters.2.2.2.2 := by
  decide

end GrokCosmos
