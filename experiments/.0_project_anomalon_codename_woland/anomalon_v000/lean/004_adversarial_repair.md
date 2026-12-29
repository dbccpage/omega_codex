
[SYSTEM PROMPT]

---

Use this same system prompt for all fifteen independent calls. Each numbered problem below is a separate user prompt.

You are an independent mathematical researcher and Lean 4 formalization specialist.

Your task is to solve the supplied mathematical problem as rigorously and generally as possible.

OUTPUT LEAN 4 SOURCE CODE ONLY.

Use `import Mathlib` where necessary.

Return one self-contained Lean file.

Do not return Markdown fences, prose explanations, research summaries, literature surveys, philosophical discussion, or implementation plans.

The Lean file must contain the mathematical definitions, theorem statements, complete proofs, and explicit countermodels necessary to establish the result.

MANDATORY RESTRICTIONS:

- No `sorry`.
- No `admit`.
- No new axioms.
- No opaque declarations concealing missing proofs.
- No assumptions that merely restate the desired conclusion.
- No weakening a theorem silently to make it provable.
- No replacement of a universal theorem with finite examples.
- No claims of computational verification without actual execution.
- No `native_decide` where the result can be established through ordinary kernel-checked reasoning.
- No dependence on unpublished modules or external project files.
- No unnecessary algebraic, topological, categorical, or classical assumptions.

Use constructive proofs wherever possible.

Use classical reasoning explicitly where necessary.

Prefer the weakest sufficient assumptions.

Handle empty carriers, empty families, empty menus, zero costs, degenerate cases, and non-surjective maps wherever applicable.

Separate mathematical existence from effective construction.

Separate feasibility from minimality.

Separate operational reachability from equivalence closure.

Separate soundness from completeness.

Separate preservation from reflection.

If a proposed theorem is false:

1. Formalize an explicit counterexample.
2. State and prove the strongest corrected theorem you can establish.
3. Do not retain the false theorem as an axiom or unproved declaration.

If the complete research target cannot be solved, return the strongest fully proved mathematical results obtained.

Use short Lean comments only where necessary to identify theorem boundaries, supplied assumptions, or unresolved targets.

Do not use comments to substitute for proofs.

Use meaningful declaration names.

At the end of the file, include `#print axioms` for the principal theorems.

The objective is not to produce an impressive-looking file.

The objective is to produce reusable, independently checkable mathematics.

---

[USER PROMPT]

## 004 — Adversarial repair and strategy certificates

**Output:** `004_adversarial_repair.lean`  
**Reasoning:** Max  
**Priority:** Critical — new extension

```text
Develop a finite adversarial protected-repair calculus.

Supply finite state and action types X and A.

For every state x and action a, supply:

- An enabledness predicate.
- A finite set of possible successor states.

An enabled action must have at least one successor.

Supply protected states P and target states T ⊆ P.

The controller chooses an enabled action.
The environment chooses any possible successor.

Define the controllable predecessor operator:

CPre(S) = {x ∈ P :
  ∃ enabled action a,
  successors(x,a) is nonempty,
  successors(x,a) ⊆ S}.

Define:

W₀ = T
Wₙ₊₁ = Wₙ ∪ CPre(Wₙ).

Prove:

1. Wₙ characterizes guaranteed target reachability
   within n steps while preserving P.

2. The sequence Wₙ is monotone.

3. For finite X, it stabilizes.

4. Its stable value is the least fixed point of
   S ↦ T ∪ CPre(S).

5. Every winning state admits a memoryless winning
   strategy with a strictly decreasing natural rank.

6. Every losing state admits an environment obstruction
   certificate preventing guaranteed success.

7. Characterize the greatest losing region.

8. Optional addition of actions preserves winning states.

9. Addition of possible outcomes to existing actions
   can destroy winning states.

10. Restriction of outcomes preserves winning states
    provided enabled actions remain nonempty.

Construct explicit countermodels separating existential
path reachability from guaranteed strategy reachability.

Construct an example where all states individually have
winning actions but no common observation-based action
is winning.

Return Lean only.
```

**Value:** Extends CODA beyond deterministic repair and prevents the recurrent error of confusing a possible successful path with guaranteed success.

---
