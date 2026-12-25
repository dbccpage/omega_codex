/- Deterministic-local PR-box boundary (GAMMA38 v4 fixture F3).

Split 2026-12-24 from `OperationalAndRound003.lean` (namespace
`Round003` renamed to `DeterministicLocalPRBox`; theorem names
unchanged). Scope: deterministic local `f g : Bool -> Bool` only; this
does not rule out stochastic local hidden-variable models and does not
prove quantum theory. AuthorityEffect: None. Core-only: no imports. -/
namespace DeterministicLocalPRBox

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

#print axioms DeterministicLocalPRBox.no_local_pr_box
end DeterministicLocalPRBox
