-- Core Lean 4 only. No Mathlib, no sorry, no Classical.choice.
set_option autoImplicit false

namespace GrokCosmos

/-- OWE-4264 and the supplied no-total-decider consequence are two record tags.
    A `NoTotalDecider` hypothesis is not a hash replay.
    This inequality does not discharge OWE-4264. -/
inductive G37Record where
  | owe4264
  | noTotalDecider
  deriving DecidableEq

theorem g37_records_not_equal :
    G37Record.owe4264 ≠ G37Record.noTotalDecider :=
  fun h => nomatch h

end GrokCosmos
