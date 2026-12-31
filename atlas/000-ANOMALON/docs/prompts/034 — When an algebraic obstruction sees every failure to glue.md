# 034 — When an algebraic obstruction sees every failure to glue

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

**Output:** `034_algebraic_obstruction_completeness.lean`  
**Programme:** Higher-order compatibility  
**Priority:** Critical, very difficult  
**Reasoning:** Fugu Max V2 Extra High

```text
Decide when replacing local solutions by formal sums loses no failure.

SUPPLIED
A finite set V of variables, a finite domain D and a finite list of
contexts C₁, ..., C_n, subsets of V that cover V. For each C_i a nonempty
set S_i of functions C_i → D. Assume that S_i and S_j have the same
restrictions to C_i ∩ C_j. A global solution is g : V → D whose
restriction to each C_i is in S_i.

Fix a commutative ring K. A formal solution through s ∈ S₁ gives each
C_i an element r_i of the free K-module on S_i, with r₁ = s, such that r_i
and r_j have the same image in the free module on the restrictions to
C_i ∩ C_j. A failure at s is detected by K when no formal solution
through s exists.

PROBLEM
Find the systems for which every failure is detected.

TARGETS
1. A global solution through s gives a formal one. Prove it for every K.
2. If D is a module over a finite ring and every S_i is a coset of a
   submodule, decide whether some K detects every failure. State which K.
3. A failure that no commutative ring detects, with the smallest
   example you can find, or a proof that some ring always works.
4. A condition on the contexts alone under which every failure is
   detected for all choices of S_i.
5. A condition on the S_i, weaker than the coset condition of target 2,
   that still suffices.

CONVERSES
Is the condition of target 4 necessary? If K detects a failure, does the
field of p elements for some prime p?

COUNTERMODELS REQUIRED
A system with a formal solution through every local solution and with
no global solution. State the ring.

DEGENERATE CASES
One context. Disjoint contexts. The zero ring. D with one element.

GENERALIZATION
Bound the coefficients: formal solutions with nonnegative coefficients
over an ordered field. Compare this with solutions in the usual sense.

COMPUTATION
For K the field of two elements, a verified procedure by elimination that
returns a formal solution or a linear functional excluding one.

SHORTCUTS NOT ACCEPTED
Do not call the obstruction complete because it detects one cycle. Do not
assume that a formal solution has a single term. A definition through an
abstract cohomology group must be connected to the statement above.

Return Lean only.
```

**Value:** Algebraic obstructions are cheap to compute. This says when a zero result means that nothing is wrong.

<details><summary>Missing-result certificate</summary>

1. **Question.** Decide when replacing local solutions by formal sums loses no failure.
2. **Source.** GAP-06: "general cohomological obstruction detection" is open.
3. **Supporting results.** The ones under 4.
4. **Closest in Anomalon.** `cm29_three_cycle_h1_obstruction`, ANM-092 to ANM-097: single cycles and running intersection.
5. **Closest in Aleph.** `residual_of_cocycle`, `cycle_globally_unsatisfiable`: fixed small systems.
6. **Closest in Apeiron.** H4-b, cited from Abramsky and Brandenburger.
7. **Mathlib v4.35.0.** Group cohomology and Čech nerves exist in general form. No statement about set-valued solutions was found.
8. **AlephIR.** No declaration with this conclusion among the exported records (section 6).
9. **Missing.** From "no algebraic obstruction" to "a global solution exists".
10. **Why the present results do not settle it.** Existing results compute an obstruction on named cycles and say nothing about systems where it vanishes.
11. **A proof would unlock.** A fast filter that is allowed to answer yes.
12. **A counterexample would end.** Use of a vanishing obstruction as a certificate of consistency.
13. **Uncertainty about novelty.** False negatives over the integers are reported in the literature on contextuality. A classification was not found.

</details>
