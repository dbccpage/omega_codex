namespace Operational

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

#print axioms Operational.decoder_preserves_fibers
#print axioms Operational.finite_no_decoder
end Operational

namespace Round003

/-- Bitwise addition modulo two, defined by its truth table. -/
def bxor (a b : Bool) : Bool := if a then !b else b

/-- No deterministic local response functions can satisfy the perfect PR rule
    bxor(A(x), B(y)) = x*y for all four setting pairs. -/
theorem no_local_pr_box (f g : Bool → Bool) :
    ¬ ∀ x y : Bool, bxor (f x) (g y) = (x && y) := by
  intro h
  cases hf0 : f false <;> cases hf1 : f true <;>
    cases hg0 : g false <;> cases hg1 : g true <;>
    all_goals
      have h00 := h false false
      have h01 := h false true
      have h10 := h true false
      have h11 := h true true
      simp [bxor, hf0, hf1, hg0, hg1] at h00 h01 h10 h11

#print axioms Round003.no_local_pr_box
end Round003
