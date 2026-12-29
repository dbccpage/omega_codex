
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

## 003 — Protected directed repair and obstruction cuts

**Output:** `003_protected_repair_cuts.lean`  
**Reasoning:** Extra High  
**Priority:** Critical

This targets F313–F316 from the latest review. foundations.md

```text
Develop a general directed protected-repair calculus.

Supply:

- A type X of states.
- A directed transition relation E.
- Initial state s.
- Protected region P.
- Target region T.

Define protected reachability using only transitions
whose endpoints lie in P.

Prove:

1. A protected repair fails to exist iff there exists
   a forward-closed subset I of P containing s and
   disjoint from T.

2. The reachable protected states form the least
   forward-closed subset containing s.

3. States from which no protected target is reachable
   form the greatest target-excluding forward-closed
   subset.

4. Characterize all negative obstruction certificates
   between these two extremal sets.

Now supply a finite capability universe A.

Each capability contributes optional transitions E_a.

For B ⊆ A define:

E(B) = E₀ ∪ ⋃ a∈B, E_a.

For every existing-transition-closed obstruction region I,
define H_I to be the capabilities contributing a protected
transition from I to P \ I.

Prove:

B enables protected repair iff B intersects every H_I.

Prove monotonicity of capability acquisition.

Prove that an empty H_I certifies insufficiency of the
entire capability menu.

Extend to multiple initial states and multiple targets,
distinguishing existential and universal obligations.

Do not assume symmetry, invertibility, vector spaces,
or equivalence relations.

Return Lean only.
```

**Value:** A nonlinear counterpart to CODA-FOC's annihilator-based repair calculus.

---