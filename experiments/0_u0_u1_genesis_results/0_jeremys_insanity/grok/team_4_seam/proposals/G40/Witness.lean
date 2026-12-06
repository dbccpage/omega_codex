-- Core Lean 4 only. No Mathlib, no sorry, no Classical.choice.
set_option autoImplicit false

namespace GrokCosmos

/-- One row of the two-row report table. -/
structure G40Row where
  report : Bool
  decision : Bool

def g40RowA : G40Row where
  report := true
  decision := false

def g40RowB : G40Row where
  report := true
  decision := true

/-- Finite report refusal: same report, opposite decisions, no decoder.
    This is that refusal only. It is not a handover. -/
theorem g40_finite_report_refusal :
    g40RowA.report = g40RowB.report ∧
    g40RowA.decision ≠ g40RowB.decision ∧
    ¬ ∃ decode : Bool → Bool,
        decode g40RowA.report = g40RowA.decision ∧
        decode g40RowB.report = g40RowB.decision := by
  refine ⟨rfl, ?_, ?_⟩
  · intro h
    nomatch h
  · intro h
    cases h with
    | intro _ rest =>
      cases rest with
      | intro hA hB =>
        nomatch hA.symm.trans hB

end GrokCosmos
