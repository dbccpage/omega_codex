/-!
# omega_epistemic — compact Lean results

AuthorityEffect: None.

These are the three compact principles of the engine, stated and proved in
Lean 4 core only (no Mathlib, no external axioms beyond Lean's standard
`propext`, `Quot.sound`, and, where applicable, `Classical.choice`).

1. `triangle_parity_obstruction` — the three-window parity obstruction:
   three pairwise-consistent XOR-1 commitments have no joint assignment.
   (Rust owner: `omega_epistemic::obstruction::solve_f2` + `Sat::triangle`;
   witness in the F2 certificate.)

2. `c5_independent_set_bound` — the classical (noncontextual) bound of the
   KCBS pentagon: at most two adjacent-compatible "yes" answers on the
   5-cycle. (Rust owner: `omega_epistemic::obstruction::kcbs_classical_bound`.)

3. `order_of_operations_matters` — explicitly witnessed non-commutativity of
   deterministic operations, the finite seed of every order diagnostic in
   `omega_epistemic::prompt`.
-/

/-- Three XOR-1 constraints on three Booleans are jointly inconsistent. -/
theorem triangle_parity_obstruction :
    ∀ a b c : Bool,
      (xor a b) = true → (xor b c) = true → (xor c a) = true → False := by
  intro a b c h1 h2 h3
  cases a <;> cases b <;> cases c <;> simp_all [xor]

/-- Boolean-to-natural counting helper. -/
def b2n (b : Bool) : Nat :=
  match b with
  | true => 1
  | false => 0

/-- KCBS classical bound: on the 5-cycle with adjacent exclusivity, at most
two of the five judgments can be "yes". -/
theorem c5_independent_set_bound :
    ∀ b0 b1 b2 b3 b4 : Bool,
      (b0 && b1) = false → (b1 && b2) = false → (b2 && b3) = false →
      (b3 && b4) = false → (b4 && b0) = false →
      b2n b0 + b2n b1 + b2n b2 + b2n b3 + b2n b4 ≤ 2 := by
  intro b0 b1 b2 b3 b4 h0 h1 h2 h3 h4
  cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> cases b4 <;>
    simp_all [b2n] <;> omega

/-- Non-commuting deterministic operations: negation composed with the
constant-`false` operation differs in the two orders. -/
theorem order_of_operations_matters :
    ∃ f g : Bool → Bool, ∀ x : Bool, f (g x) ≠ g (f x) := by
  refine ⟨fun x => !x, fun _ => false, ?_⟩
  intro x
  cases x <;> decide

#print axioms triangle_parity_obstruction
#print axioms c5_independent_set_bound
#print axioms order_of_operations_matters
