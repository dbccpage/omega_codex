# 037 — Control of the false discovery share at any stopping time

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

**Output:** `037_anytime_false_discovery_control.lean`  
**Programme:** Evidence and gates  
**Priority:** High, difficult  
**Reasoning:** Fugu Max V2 Extra High

```text
Find what a sequential acceptance rule can promise about its share of
false acceptances when it may be stopped at any time.

SUPPLIED
A finite probability tree of depth N with rational weights. At step t one
hypothesis arrives. It is null or not, and this is fixed in advance. The rule
sees a value p_t in [0, 1] and accepts when p_t ≤ a_t, where a_t depends on the
past. For each null t and each past, the conditional probability of
p_t ≤ u is at most u for every u. R is the number of acceptances, V the
number of null ones. A stopping time depends on the past only.

PROBLEM
Determine exactly which spending conditions on (a_t) give
E[V / max(R, 1)] ≤ q at every stopping time.

TARGETS
1. A budget condition on a_t in terms of past acceptances that gives
   E[V] ≤ q · E[max(R, 1)] at every stopping time. Prove it.
2. Decide whether the same condition gives E[V / max(R, 1)] ≤ q at every
   stopping time. If not, give a tree with exact rational values.
3. The least constant c(q, N) such that the condition of target 1 gives
   E[V / max(R, 1)] ≤ c(q, N), or upper and lower bounds that match in q or
   in N.
4. An added condition, on the joint law of the values or on the rule, that
   restores the bound q. Show that it cannot be dropped.

CONVERSES
If a rule keeps the expected share below q for every tree and every
stopping time, must it satisfy a budget condition? Which one?

COUNTERMODELS REQUIRED
A rule that controls the share at the fixed time N and not at a stopping
time. A gate that is safe while active and not after it closes.

DEGENERATE CASES
All hypotheses null. None null. q = 0. q = 1. N = 0. Stopping at once.

GENERALIZATION
Replace p-values by nonnegative values with conditional mean at most 1.

COMPUTATION
For a given finite tree and rule, compute the largest expected share over
stopping times by backward recursion in exact rationals, and prove that
the result is the maximum.

SHORTCUTS NOT ACCEPTED
Do not condition on the gate being active. Do not assume independence
without saying so. Do not use floating point.

Return Lean only.
```

**Value:** The current statement holds on average over the runs that never closed. A gate is needed for the others.

<details><summary>Missing-result certificate</summary>

1. **Question.** Find what a sequential acceptance rule can promise about its share of false acceptances when it may be stopped at any time.
2. **Source.** GAP-04 and AUD-018: the proved mean is conditional on the gate staying active.
3. **Supporting results.** The ones under 4.
4. **Closest in Anomalon.** ANM-045: `finite_active_fdr`, `finite_stopped_overshoot_fdr`, `finite_eprocess_markov_bound`.
5. **Closest in Aleph.** `TRegime` and `fdRefusals` are state machines without probabilities.
6. **Closest in Apeiron.** None.
7. **Mathlib v4.35.0.** Martingales, `Submartingale`, optional stopping. No false discovery rate.
8. **AlephIR.** No declaration with this conclusion among the exported records (section 6).
9. **Missing.** A bound on the unconditional expected share under stopping.
10. **Why the present results do not settle it.** The active-run bound averages over a selected event, and the first-support example shows it does not extend as it stands.
11. **A proof would unlock.** A gate whose report can be read at any moment.
12. **A counterexample would end.** Reading the present gate value as an error rate.
13. **Uncertainty about novelty.** Online false discovery control is an active field. Which of targets 3 and 4 are settled there was not checked.

</details>
