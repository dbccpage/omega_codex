# 001_monotone_acquisition.lean

/*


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


## 001 — Universal finite monotone acquisition

**Output:** `001_monotone_acquisition.lean`  
**Reasoning:** Extra High  
**Priority:** Critical

This is F305, potentially one of the most important consolidation theorems in the entire investigation. Gemini identifies it as a common mathematical owner for sufficient observation, deletion repair, restricted linear repair acquisition and sufficient evidence. 

```text
Formalize the universal finite monotone acquisition theorem.

Let U be a finite type and F : Finset U → Prop an
upward-closed feasibility predicate.

Define maximal infeasible subsets M of U.

For every maximal infeasible subset M, define the
obstruction hyperedge U \ M.

Prove:

1. Every infeasible subset is contained in a maximal
   infeasible subset.

2. B is feasible iff B intersects every obstruction
   hyperedge.

3. The obstruction hyperedges form an antichain.

4. Every upward-closed feasibility predicate has such
   a hypergraph representation.

5. Every hypergraph hitting predicate is upward-closed.

6. The minimal obstruction hypergraph is unique after
   redundant hyperedges are removed.

7. The minimal feasible subsets are exactly the minimal
   transversals of the obstruction hypergraph.

8. Prove the finite clutter blocker involution, including
   empty-family and empty-hyperedge cases.

9. Characterize the correspondence between maximal
   infeasible subsets and minimal obstruction hyperedges.

10. Prove the exact boundary: a feasibility predicate
    admits a hitting-set representation iff it is
    upward-closed.

Construct a finite nonmonotone counterexample.

Return Lean only.
```

**Value:** This could eliminate repeated acquisition mathematics across several CODA chapters.

---

*/

