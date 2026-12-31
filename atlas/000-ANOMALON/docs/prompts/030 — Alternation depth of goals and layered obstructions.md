# 030 — Alternation depth of goals and layered obstructions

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

**Output:** `030_alternation_depth_of_goals.lean`  
**Programme:** Nonmonotone acquisition  
**Priority:** Critical  
**Reasoning:** Fugu Max V2 Max

```text
Classify the goals on finite capability sets by how often growth can
turn success into failure.

SUPPLIED
A finite type U. A decidable goal F : Finset U → Prop with no
monotonicity assumed. The depth of F is the largest k such that some
chain S₀ ⊂ S₁ ⊂ ... ⊂ S_k has F S₀ true and F alternating along it, with
a separate convention for goals that never hold.

PROBLEM
Give an exact normal form for goals of each depth, with an obstruction
theory that specializes to minimal hitting sets when the goal is
upward closed.

TARGETS
1. F has depth at most k exactly when it is an alternating difference
   of a decreasing list of upward closed goals of a stated length.
2. A canonical such list, and the exact sense in which it is unique or
   least.
3. Minimal obstructions for each layer. S satisfies F exactly when a
   stated alternating hitting condition on the layers holds.
4. Decide whether taking minimal hitting sets twice, layer by layer,
   returns the canonical layers.
5. The largest number of times that a growing sequence of capability
   sets can lose the goal, in terms of the depth.

CONVERSES
Which lists of layers arise from a goal? Does equal depth of F and its
negation hold, and if not, how far apart are they?

COUNTERMODELS REQUIRED
A goal of depth exactly k for each k ≤ |U|. Two different lists of upward
closed goals with the same alternating difference.

DEGENERATE CASES
U empty. F constant. F true only at the empty set. F true only at the
full set.

GENERALIZATION
Replace finite subsets by a partial order in which every chain is
finite, then say what fails when chains are infinite.

COMPUTATION
From a decidable F, compute the depth, the canonical layers and a
satisfying set of least cost for costs in ℕ. Prove correctness and
termination. Make no running time claim.

SHORTCUTS NOT ACCEPTED
Do not define depth as the length of the normal form. Do not treat
only depth one and two.

Return Lean only.
```

**Value:** It turns "monotone or not" into a number, and says how much of hitting-set duality is left at each value.

<details><summary>Missing-result certificate</summary>

1. **Question.** Classify the goals on finite capability sets by how often growth can turn success into failure.
2. **Source.** ANM-066 after correction and AUD-005: a goal can lose a success by gaining a capability, and nothing says how often.
3. **Supporting results.** The ones under 4.
4. **Closest in Anomalon.** ANM-005, ANM-006 (depth one), ANM-008 (convex goals), ANM-056 (signed clauses without a depth).
5. **Closest in Aleph.** None found. `alternativeToSigned_unit` is unrelated.
6. **Closest in Apeiron.** None.
7. **Mathlib v4.35.0.** `UpperSet`, `LowerSet`, `Finset.Colex`. No alternating differences of upper sets. The external `cslib` copy has the Boolean hierarchy of complexity classes, a different object.
8. **AlephIR.** No declaration with this conclusion among the exported records (section 6).
9. **Missing.** A normal form indexed by depth, with a duality for each layer.
10. **Why the present results do not settle it.** Signed clauses describe any goal but do not measure it, and give no canonical layers.
11. **A proof would unlock.** A planner that knows how many times a plan may have to pass through failure.
12. **A counterexample would end.** The hope that hitting-set duality extends layer by layer.
13. **Uncertainty about novelty.** Difference hierarchies are classical. The duality in target 4 was not found.

</details>
