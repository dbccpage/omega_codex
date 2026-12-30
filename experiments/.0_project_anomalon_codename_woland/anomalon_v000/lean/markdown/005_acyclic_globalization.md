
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

## 005 — Positive LGGR globalization theorem

**Output:** `005_acyclic_globalization.lean`  
**Reasoning:** Max  
**Priority:** Critical — new extension

This is among the most important missing pieces of LGGR. We have many local-green/global-red examples. We need strong positive globalization theorems.

```text
Develop a positive local-to-global compatibility theorem
for finite constraint systems with acyclic overlap.

Supply:

- A type of variables V.
- A type of values D.
- Finite local scopes S_i ⊆ V.
- Local admissible assignment sets R_i.
- A finite tree indexing the scopes.

Assume the running-intersection property:

For every variable v, the tree nodes whose scopes
contain v form a connected subtree.

Assume local relations are nonempty.

Assume adjacent local relations have equal projections
onto their shared variables.

Prove:

1. Every admissible assignment at a chosen root can be
   extended to a globally compatible assignment.

2. The global solution set is nonempty.

3. The projection of the global solution set onto each
   local scope is exactly its supplied local relation.

4. Pairwise adjacent consistency is sufficient under
   the running-intersection hypothesis.

5. A finite constructive extension procedure exists
   under suitable decidability assumptions.

Construct a three-node cyclic countermodel in which
all pairwise overlap projections agree but no global
assignment exists.

Construct a tree-indexed countermodel when the
running-intersection property is removed.

Separate local nonemptiness, overlap compatibility,
global existence, and exact recovery of local relations.

If full tree formalization is difficult, first prove
an incremental leaf-gluing theorem with explicit
running-intersection premises, then derive the general
finite result.

Return Lean only.
```

**Value:** This could become a central positive theorem in the LGGR monograph.

---