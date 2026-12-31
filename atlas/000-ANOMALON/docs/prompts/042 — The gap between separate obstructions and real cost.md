# 042 — The gap between separate obstructions and real cost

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

**Output:** `042_and_or_cost_gap.lean`  
**Programme:** Quantitative obstruction duality  
**Priority:** High  
**Reasoning:** Fugu Max V2 Max

```text
Measure how far disjoint obstructions can fall short of the cost of a
derivation when steps need several inputs.

SUPPLIED
A finite type of facts, a start set and a target fact. Finitely many rules,
each with a finite set of premises, one conclusion and a cost in ℕ. A set of
rules is enough when the target is derivable from the start set with it. Its
cost is the sum of its members, each counted once. A cut is a set of rules
that meets every set that is enough. A packing gives each cut a weight in ℕ
such that for each rule the weights of the cuts containing it sum to at
most its cost.

PROBLEM
Compare the least cost of a set that is enough with the largest total weight
of a packing.

TARGETS
1. The packing total never exceeds the cost.
2. If every rule has at most one premise, equality, with a procedure that
   returns both sides.
3. A family with premises of size two in which the ratio is unbounded, with
   the growth rate in the number of rules. Give an upper bound of the
   same form if you can.
4. The same comparison for packings with rational weights.
5. A class of rule systems that contains those of target 2, allows several
   premises and still has equality. Describe it by structure.

CONVERSES
If equality holds for every cost function on a fixed system, what does this
say about the system?

COUNTERMODELS REQUIRED
Equality for costs all equal to 1 and a gap for other costs. A rational
packing strictly better than every packing in ℕ.

DEGENERATE CASES
The target in the start set. The target not derivable. Rules without
premises. Zero costs. A rule with its conclusion among its premises.

GENERALIZATION
Charge a rule each time it is used in a derivation tree, and decide whether
equality returns.

COMPUTATION
For small systems, exact least cost with a derivation, and the best packing
found together with a proof of the gap.

SHORTCUTS NOT ACCEPTED
Do not state strong duality for all systems. Do not count a shared rule twice
in target 1. Do not use a set of cuts chosen after the optimum is known as a
hypothesis.

Return Lean only.
```

**Value:** Disjoint obstructions are the usual lower bound for repair cost. This says how misleading the bound can be.

<details><summary>Missing-result certificate</summary>

1. **Question.** Measure how far disjoint obstructions can fall short of the cost of a derivation when steps need several inputs.
2. **Source.** ANM-065: `packing_strictly_below_transversal` shows a gap, with no measure and no class without it.
3. **Supporting results.** The ones under 4.
4. **Closest in Anomalon.** DirectedQuantitativeDuality (015) for graphs, ANM-065 (one gap), ANM-016 (existence, no cost).
5. **Closest in Aleph.** `qCover` witnesses. No cost duality for rules with several premises.
6. **Closest in Apeiron.** None.
7. **Mathlib v4.35.0.** Linear programming duality is absent in this version. Farkas-type lemmas exist for cones.
8. **AlephIR.** No declaration with this conclusion among the exported records (section 6).
9. **Missing.** The size of the gap, and a class beyond graphs without one.
10. **Why the present results do not settle it.** The graph theorem uses distance layers, and rules with two premises have no distance.
11. **A proof would unlock.** Honest lower bounds on repair cost.
12. **A counterexample would end.** Cost estimates that add up separate obstructions.
13. **Uncertainty about novelty.** Hardness results for minimum derivations suggest large gaps. The exact form asked for in target 5 was not found.

</details>
