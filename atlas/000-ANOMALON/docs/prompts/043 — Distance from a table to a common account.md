# 043 — Distance from a table to a common account

## SYSTEM PROMPT

```text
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

ADDITIONAL RULES FOR THIS CAMPAIGN:

- A definition must not contain the theorem that is to be proved about it.
- If the hypotheses of a theorem cannot hold together, it is not a result. Give
  an instance that satisfies them.
- A theorem whose name ends in `_iff` states an equivalence.
- Do not state a law as an equation between two proofs of one proposition.
- A statement that something cannot be decided names the class of functions
  that is meant.
- When a target says "decide", either answer is a full answer.
```

## USER PROMPT

**Output:** `043_distance_to_a_common_account.lean`  
**Programme:** Quantitative globalization  
**Priority:** Medium, difficult  
**Reasoning:** Fugu Max V2 Max

```text
Compute how far a table of pairwise behaviours is from any single joint
account.

SUPPLIED
A finite graph with vertices as two-valued variables with values in {-1, 1}.
A table gives each edge {i, j} a rational probability distribution P_ij on the
values of i and j. It is consistent when P_ij and P_ik have the same
distribution for i. An account is a probability distribution on all
assignments, and its table is the family of its edge marginals. The distance
between two tables is the largest total variation distance over the edges. A
table is balanced when each variable takes each value with probability 1/2.

PROBLEM
Compute the least distance from a consistent table to the table of an account.

TARGETS
1. For a cycle with n ≥ 3 edges and balanced tables: an exact formula, with a
   nearest account given explicitly.
2. For a cycle and consistent tables that need not be balanced: an exact
   formula, or matching bounds.
3. For every graph, the distance is zero whenever it is zero on each cycle,
   or a counterexample with the fewest vertices.
4. A class of graphs, larger than cycles and trees, on which the distance is
   the largest of the distances on its cycles. Decide whether this holds for
   graphs without a minor that you name.

CONVERSES
Do the distances on all cycles determine the table up to change of sign of
variables?

COUNTERMODELS REQUIRED
A table that is not consistent, satisfies every cycle condition and lies at
positive distance. A balanced table on a complete graph for which all cycles
have distance zero and the distance is positive, or a proof that none exists.

DEGENERATE CASES
A graph with no edges. A tree. Deterministic tables. Distance exactly zero on
the boundary of a cycle condition.

GENERALIZATION
Variables with m values, for the cycle only.

COMPUTATION
For a cycle, an executable function that returns the distance, a nearest
account and a linear functional that certifies the lower bound.

SHORTCUTS NOT ACCEPTED
Do not prove only the case n = 4. Do not define the distance over tables of
one sign pattern. A lower bound without an account that attains it is not an
exact value.

Return Lean only.
```

**Value:** It turns the one sharp number in section 6 into a function of the shape of the system.

<details><summary>Missing-result certificate</summary>

1. **Question.** Compute how far a table of pairwise behaviours is from any single joint account.
2. **Source.** ANM-124: exact distance for one balanced two-by-two table.
3. **Supporting results.** The ones under 4.
4. **Closest in Anomalon.** ANM-124 (n = 4, balanced), ANM-099, ANM-100.
5. **Closest in Aleph.** `c10_k4_three_color_closed_walk_no_global`: a logical case, no distance.
6. **Closest in Apeiron.** None.
7. **Mathlib v4.35.0.** No correlation or cut polytopes. The external `cslib` copy has the cut polytope for extension complexity.
8. **AlephIR.** No declaration with this conclusion among the exported records (section 6).
9. **Missing.** The exact distance for longer cycles, unbalanced tables and general graphs.
10. **Why the present results do not settle it.** The proof of ANM-124 enumerates the 16 assignments of one cycle and one sign pattern.
11. **A proof would unlock.** A numeric measure of how inconsistent a set of pairwise reports is.
12. **A counterexample would end.** The use of cycle checks alone on dense graphs.
13. **Uncertainty about novelty.** The polytopes are well studied. Exact distances in this norm were not found. PHASE3 item P17 is one table on the cycle of length four.

</details>
