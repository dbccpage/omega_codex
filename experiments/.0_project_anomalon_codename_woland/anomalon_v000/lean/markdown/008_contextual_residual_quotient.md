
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

## 008 — Contextual equivalence and least sufficient state

**Output:** `008_contextual_residual_quotient.lean`  
**Reasoning:** Extra High  
**Priority:** Critical for Aleph

```text
Develop the least continuation-stable sufficient
representation of a deterministic transition system.

Supply:

- State type X.
- Action alphabet Σ.
- Transition function step : X → Σ → X.
- Observation map p : X → Y.

Extend step to finite action words.

Define:

x ≈ y iff
∀ word w, p(run(x,w)) = p(run(y,w)).

Prove:

1. Contextual equivalence is an equivalence relation.

2. It is preserved by every transition.

3. It is contained in the kernel of p.

4. It is the greatest transition-compatible equivalence
   relation contained in the kernel of p.

5. The quotient admits well-defined transitions and
   observations.

6. Every other sufficient transition-compatible
   quotient factors onto this quotient.

7. For finite X, iterative partition refinement
   computes contextual equivalence.

8. Every strict refinement increases the number of
   equivalence classes.

9. Derive a finite bound on strict refinement rounds.

10. Prove a finite distinguishing-word length bound.

Extend to partial transitions by treating definedness
as an observable obligation.

Construct a countermodel showing that agreement of
terminal observations alone does not preserve
operational definedness.

Return Lean only.
```

**Value:** This is directly relevant to Aleph's least sufficient IR and normal-form programme. 

---
