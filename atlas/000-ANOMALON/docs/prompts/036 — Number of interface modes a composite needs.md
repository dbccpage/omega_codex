# 036 — Number of interface modes a composite needs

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

**Output:** `036_interface_modes_of_a_composite.lean`  
**Programme:** Safe reuse of operations with several inputs  
**Priority:** High  
**Reasoning:** Fugu Max V2 Max

```text
Measure what is lost when the precondition of an operation must be
stated one input at a time.

SUPPLIED
Finite types. An operation f : X × Y → Z and a demand Q ⊆ Z. Let
W = {(x, y) | f(x, y) ∈ Q}. A mode is a pair (P, P') with P × P' ⊆ W. The
mode number of W is the least number of modes whose products cover W.
Define the same for any number of inputs. A tree of operations gives a
composite with the leaves as inputs.

PROBLEM
Relate the mode number of a composite to those of its parts.

TARGETS
1. One mode is the weakest among all modes exactly when W has a stated
   simple shape. Find the shape and prove both directions.
2. Maximal modes are the closed pairs of the relation W. Every cover can
   be replaced by one of maximal modes, no larger.
3. A lower bound: a set of points of W no two of which fit in one mode.
   Prove the bound and show a gap between it and the mode number.
4. For a composite g(f(x, y), b) with demand Q: an upper bound from covers
   of g and of the preimages of f. Decide when it is exact.
5. For trees of operations each with mode number at most m, the best
   bound on the mode number of the whole in m and the size of the tree.
   Give a family showing the growth.

CONVERSES
If the composite needs one mode, must each part need one?

COUNTERMODELS REQUIRED
An operation on n-bit inputs whose mode number is 2ⁿ. A composite with
fewer modes than one of its parts.

DEGENERATE CASES
W empty. W everything. An input with one value. An empty type.

GENERALIZATION
Require the modes to be disjoint and compare the two numbers. Then allow
partial operations, with undefinedness counted as failure.

COMPUTATION
A verified search for a least cover on small finite types, with a lower
bound certificate when it stops.

SHORTCUTS NOT ACCEPTED
A joint condition on (x, y) is not a mode. Do not assume that the output of
f can be observed.

Return Lean only.
```

**Value:** Stored solution shapes carry one condition for each slot. This is the exact cost of storing them that way.

<details><summary>Missing-result certificate</summary>

1. **Question.** Measure what is lost when the precondition of an operation must be stated one input at a time.
2. **Source.** ANM-027 and ANM-117: a weakest precondition exists, but a contract with one condition for each input is stronger. The cost of that form is not measured.
3. **Supporting results.** The ones under 4.
4. **Closest in Anomalon.** ANM-001 with AUD-001 (closed pairs), ANM-027, ANM-117 (weakest single condition), `minCoverSize` in OnlineMemory for unary machines.
5. **Closest in Aleph.** `qCover_refutes_contractA`, a fixed instance.
6. **Closest in Apeiron.** None.
7. **Mathlib v4.35.0.** `Order.Concept` for closed pairs. No rectangle covering numbers.
8. **AlephIR.** No declaration with this conclusion among the exported records (section 6).
9. **Missing.** A composition law for covers by products.
10. **Why the present results do not settle it.** Weakest preconditions compose for one input. With two inputs the weakest condition is joint and leaves the interface language.
11. **A proof would unlock.** A size estimate before a library of composable steps is built.
12. **A counterexample would end.** The habit of storing one precondition for each slot.
13. **Uncertainty about novelty.** Covers by rectangles are studied in communication complexity. The composition questions 4 and 5 were not found. PHASE3 item P11 covers congruences, not covers.

</details>
