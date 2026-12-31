# 033 — How many pieces must agree before all do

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

**Output:** `033_consistency_order_of_a_hypergraph.lean`  
**Programme:** Higher-order compatibility  
**Priority:** Critical, very difficult  
**Reasoning:** Fugu Max V2 Extra High, then Fugu Ultra V2

```text
Measure how far a system of overlapping pieces is from being decided
by small groups of pieces.

SUPPLIED
A finite hypergraph H: a finite vertex set and a finite list of edges,
each a set of vertices. A family assigns to each edge e a nonempty
finite relation R_e, a set of functions on e with values in a finite
domain. A group of edges is consistent when one relation on the union
of its edges projects onto R_e for every e in the group. A family is
k-consistent when every group of at most k edges is consistent.

The order κ(H) is the least k such that for every domain, every
k-consistent family is consistent as a whole.

PROBLEM
Compute κ(H) from the combinatorics of H.

TARGETS
1. κ(H) exists and is at most the number of edges.
2. κ(H) ≤ 2 exactly when H is acyclic, for a definition of acyclic that
   you state by ear removal.
3. κ of a cycle with n edges, and κ of the hypergraph of all
   (n - 1)-element subsets of n points.
4. How κ behaves when vertices are deleted, when an edge inside
   another is removed, and when two hypergraphs are glued along a
   common edge.
5. A formula or matching upper and lower bounds for κ of every H.

CONVERSES
If κ(H) = k, is there a family over a two-element domain that is
(k - 1)-consistent and not consistent? If not, which domain size is needed?

COUNTERMODELS REQUIRED
For each n ≥ 3 a family in which every n - 1 pieces are consistent and
all n are not. A pair of hypergraphs with the same edge intersection
graph and different κ, or a proof that there is none.

DEGENERATE CASES
No edges. An empty edge. Repeated edges. Disconnected H. Empty relations,
if you choose to allow them: say how the statement changes.

GENERALIZATION
Replace "projects onto R_e" by "contains an extension of each row", and
compare the two orders.

COMPUTATION
A verified procedure that, given H of small size, returns the bounds of
target 5 with a witness family for the lower bound.

SHORTCUTS NOT ACCEPTED
Do not assume running intersection. Do not restrict to graphs. Pairwise
consistency of a single example says nothing about κ.

Return Lean only.
```

**Value:** Pairwise checking is right for acyclic systems only. This asks for the exact price of every other shape.

<details><summary>Missing-result certificate</summary>

1. **Question.** Measure how far a system of overlapping pieces is from being decided by small groups of pieces.
2. **Source.** ANM-037, ANM-046 and ANM-093 treat acyclic covers. Section 6 says agreement fails on cycles and gives no measure (investigation 9.6).
3. **Supporting results.** The ones under 4.
4. **Closest in Anomalon.** ANM-037, ANM-046 (acyclic), ANM-051 (a family for each n on one shared question), `cm29_three_cycle_h1_obstruction`.
5. **Closest in Aleph.** `frustratedSquare` in `Math/Reasoning/ContextualInconsistency.lean`: three of four agree and all four do not.
6. **Closest in Apeiron.** H4-b cites failure of a global section.
7. **Mathlib v4.35.0.** No acyclic hypergraphs and no relational consistency found.
8. **AlephIR.** No declaration with this conclusion among the exported records (section 6).
9. **Missing.** A formula for the number of pieces that must be checked together.
10. **Why the present results do not settle it.** The acyclic theorem says when 2 is enough and nothing about the value otherwise.
11. **A proof would unlock.** A choice of test size from the shape of a system.
12. **A counterexample would end.** Any fixed bound on the size of integration tests.
13. **Uncertainty about novelty.** The case κ ≤ 2 is a classical database theorem. PHASE3 item P31 concerns simplicial skeleta, a different question. A general formula was not found.

</details>
