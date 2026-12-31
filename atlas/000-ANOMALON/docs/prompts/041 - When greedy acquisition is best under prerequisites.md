# 041 — When greedy acquisition is best under prerequisites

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

**Output:** `041_greedy_acquisition_with_prerequisites.lean`  
**Programme:** Optimal acquisition  
**Priority:** High  
**Reasoning:** Fugu Max V2 Max

```text
Find exactly when the cheapest next step leads to the cheapest whole.

SUPPLIED
A finite type U of capabilities. A family L of finite subsets of U, the states
that can be built, containing ∅. L is accessible when each nonempty member
has an element whose removal stays in L. A complete state is a maximal member
of L. A weight is a function w : U → ℚ. The greedy rule starts at ∅ and adds an
element of least weight among those that keep the state in L, until none can
be added. Ties are broken in any way.

PROBLEM
Characterize the families L for which, for every weight, every run of the
greedy rule ends in a complete state of least total weight.

TARGETS
1. For L closed under subsets, the exact exchange condition. Prove both
   directions.
2. For accessible L that need not be closed under subsets, an exact
   condition stated on L without mention of weights or runs.
3. The same for weights that are nonnegative, and for the largest single
   weight in place of the sum. Compare the classes.
4. Given an upward closed goal by its minimal obstructions, a condition on
   the obstructions for greedy removal to be best for every weight.

CONVERSES
If greedy is best for all weights with values 0 and 1, is it best for all?

COUNTERMODELS REQUIRED
An accessible family where every complete state has the same size and greedy
fails. A prerequisite order on U where greedy fails. A family where greedy is
best for the largest weight and not for the sum.

DEGENERATE CASES
L = {∅}. U empty. Equal weights. Complete states of different sizes. L not
accessible.

GENERALIZATION
Bound the ratio between the greedy result and the best one by a number that
measures how far L is from the condition.

COMPUTATION
A procedure that decides the condition of target 2 for a listed L and returns
a weight on which greedy fails when it does not hold.

SHORTCUTS NOT ACCEPTED
Do not assume that L is closed under subsets after target 1. Do not assume
distinct weights. Do not define the condition by greedy runs.

Return Lean only.
```

**Value:** Greedy repair is what an engine does by default. This is the test for when the default is right.

<details><summary>Missing-result certificate</summary>

1. **Question.** Find exactly when the cheapest next step leads to the cheapest whole.
2. **Source.** ANM-060 and `cm19_5_greedy_set_cover_suboptimal`: greedy removal gives a minimal set, not a cheapest one (investigation 9.3).
3. **Supporting results.** The ones under 4.
4. **Closest in Anomalon.** ANM-007 (exhaustive optimum), ANM-060 (a minimal set), ANM-067 (order of repairs).
5. **Closest in Aleph.** `MatroidProphet/GreedyOptimal.lean` proves greedy is best for matroids. The converse and prerequisites are absent.
6. **Closest in Apeiron.** None.
7. **Mathlib v4.35.0.** `Matroid` with its exchange axioms. No greedy theorem and no greedoids.
8. **AlephIR.** No declaration with this conclusion among the exported records (section 6).
9. **Missing.** A necessary and sufficient condition on families with prerequisites.
10. **Why the present results do not settle it.** The matroid theorem needs closure under subsets, which prerequisites break.
11. **A proof would unlock.** Permission to act step by step without a global search.
12. **A counterexample would end.** Greedy repair on any menu that fails the test.
13. **Uncertainty about novelty.** The literature on greedoids has an exact characterization. It was not found in Lean.

</details>
