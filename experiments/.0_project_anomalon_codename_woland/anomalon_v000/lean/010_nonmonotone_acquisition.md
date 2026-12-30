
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



## 010 — Nonmonotone repair acquisition

**Output:** `010_nonmonotone_acquisition.lean`  
**Reasoning:** Max, then Ultra  
**Priority:** Critical — difficult

```text
Investigate exact obstruction certification for
nonmonotone finite capability configurations.

Supply a finite universe U and arbitrary feasibility
predicate F : Finset U → Prop.

Do not assume F is upward-closed.

Define signed partial configurations:

- Required-present capabilities P.
- Required-absent capabilities N.
- P ∩ N = ∅.

A complete configuration B extends (P,N) iff:

P ⊆ B
and
B ∩ N = ∅.

Define an obstruction certificate to be a partial
configuration having no feasible completion.

Prove:

1. Every infeasible complete configuration admits
   an obstruction certificate.

2. Every infeasible configuration contains a minimal
   signed obstruction certificate.

3. A complete configuration is feasible iff it violates
   no minimal signed obstruction certificate.

4. Derive an exact Boolean clause representation from
   signed obstruction certificates.

5. Characterize when negative literals alone or
   positive literals alone suffice.

6. Recover ordinary monotone hitting-set acquisition
   as an exact specialization.

Develop a counterexample-guided minimum-cost acquisition
algorithm using signed obstruction certificates.

Prove soundness, progress, termination and global
optimality under explicit finite oracle assumptions.

Investigate the difference between full-configuration
exclusion and partial obstruction certificates.

Construct examples where ordinary positive hitting
constraints cannot represent the feasible configurations.

Do not claim that finite enumeration constitutes
efficient synthesis.

Return Lean only.
```

**Value:** This directly attacks the unresolved boundary identified by Gemini in Investigation 016. It could extend F305 beyond monotone acquisition without falsely claiming that ordinary hitting-set duality survives unchanged.

---