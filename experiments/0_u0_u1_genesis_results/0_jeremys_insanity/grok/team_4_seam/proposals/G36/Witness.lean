-- Core Lean 4 only. No Mathlib, no sorry, no Classical.choice.
set_option autoImplicit false

namespace GrokCosmos

inductive G36Terminal where
  | «open»
  | closed
  deriving DecidableEq

/-- A replay packet. `verified` and the terminal flag are separate fields. -/
structure G36Replay where
  verified : Bool
  terminal : G36Terminal

/-- Verified, with the terminal left `open`.
    Holding both does not discharge OWE-4264.
    `documentation/grok_passes/grok_passes_5_plus_results.md`, lines 29 and 49. -/
def g36Replay : G36Replay where
  verified := true
  terminal := G36Terminal.«open»

theorem g36_verified_and_terminal_open :
    g36Replay.verified = true ∧ g36Replay.terminal = G36Terminal.«open» :=
  ⟨rfl, rfl⟩

end GrokCosmos
