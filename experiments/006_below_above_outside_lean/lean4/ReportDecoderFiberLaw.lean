/- Report-to-continuation decoder fiber law (GAMMA38 v4 fixtures F1, F2).

Split 2026-12-24 from `OperationalAndRound003.lean` (namespace
`Operational` renamed to `ReportDecoder`; theorem names unchanged).
AuthorityEffect: None. Core-only: no imports, no Mathlib. -/
namespace ReportDecoder

universe u v w

/-- A decoder from reports to continuations can only preserve distinctions
    that the report itself preserves. -/
theorem decoder_preserves_fibers
    {X : Type u} {R : Type v} {Y : Type w}
    (report : X → R) (continuation : X → Y) (decode : R → Y)
    (hdecode : ∀ x, decode (report x) = continuation x) :
    ∀ x x', report x = report x' → continuation x = continuation x' := by
  intro x x' hxx'
  calc
    continuation x = decode (report x) := (hdecode x).symm
    _ = decode (report x') := congrArg decode hxx'
    _ = continuation x' := hdecode x'

/-- Two hidden states have the same report, but different continuations. -/
def finiteReport : Bool → Bool := fun _ => false
def finiteContinuation : Bool → Bool := fun b => b

theorem finite_no_decoder :
    ¬ ∃ decode : Bool → Bool,
      ∀ b, decode (finiteReport b) = finiteContinuation b := by
  intro h
  cases h with
  | intro decode hdecode =>
    have h0 : decode false = false := by
      simpa [finiteReport, finiteContinuation] using hdecode false
    have h1 : decode false = true := by
      simpa [finiteReport, finiteContinuation] using hdecode true
    have impossible : false = true := h0.symm.trans h1
    cases impossible

#print axioms ReportDecoder.decoder_preserves_fibers
#print axioms ReportDecoder.finite_no_decoder
end ReportDecoder

