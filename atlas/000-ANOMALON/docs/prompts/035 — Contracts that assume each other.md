# 035 — Contracts that assume each other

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

**Output:** `035_circular_contracts.lean`  
**Programme:** Compositional verification  
**Priority:** High  
**Reasoning:** Fugu Max V2 Max

```text
Decide when components that each assume the promises of the others may
be combined.

SUPPLIED
An alphabet Σ. A trace is a function ℕ → Σ. A property is a set of traces.
For a property P and n, P holds up to n on w when some trace in P agrees
with w below n. A component i has an assumption A_i and a promise G_i. It
is a set M_i of traces such that for each w ∈ M_i and n: if A_i holds up to
n on w then G_i holds up to n + 1 on w. There are finitely many components.

PROBLEM
Find exact conditions on A and G under which every trace in all M_i
satisfies every G_i when the promises of the others imply each A_i.

TARGETS
1. A circular rule: the conclusion holds for a class of properties that
   you define by a condition on prefixes. Prove it.
2. Show that the class is as large as possible: for a property G outside
   it, build assumptions and components that satisfy the premises and
   violate the conclusion.
3. Completeness: if the intersection of given sets M_i lies in a goal
   property, decide whether contracts exist that prove it by the rule.
4. The same question when each contract may mention only the variables
   its component shares with others, for Σ a product of finite sets.
5. Replace the delay of one step by a well founded order on events, and
   find what the order must satisfy.

CONVERSES
If the circular rule is sound for G₁, ..., G_k together, is it sound for
each alone?

COUNTERMODELS REQUIRED
Two components, each honest, whose combination breaks a promise about
eventual behaviour. A failure of the rule when the delay is removed. A
failure of completeness in target 4, or a proof.

DEGENERATE CASES
No components. A_i empty. G_i all traces. Σ with one letter. M_i empty.

GENERALIZATION
Let the promise hold with a numeric loss at each step, and bound the
total loss of the combination.

COMPUTATION
For properties given by finite automata that read prefixes, decide the
premises of the rule and return a trace when they fail.

SHORTCUTS NOT ACCEPTED
Do not assume that the components are ordered or that dependence is
acyclic. Do not assume the conclusion at step n + 1.

Return Lean only.
```

**Value:** Agents and services usually depend on each other in loops. The project has no rule for that case.

<details><summary>Missing-result certificate</summary>

1. **Question.** Decide when components that each assume the promises of the others may be combined.
2. **Source.** Investigation 9.7: ANM-022, ANM-065 and ANM-067 compose repairs in an order. Parts that rely on each other at once are not treated.
3. **Supporting results.** The ones under 4.
4. **Closest in Anomalon.** ANM-022 (interface summaries), ANM-065 (independent repairs), ANM-067 (acyclic invalidation).
5. **Closest in Aleph.** `contractB_to_contractA`: a fixed chain of contracts.
6. **Closest in Apeiron.** None.
7. **Mathlib v4.35.0.** No assume-guarantee rule found. `Stream'` and prefix topology are available.
8. **AlephIR.** No declaration with this conclusion among the exported records (section 6).
9. **Missing.** From mutual assumptions to a joint promise.
10. **Why the present results do not settle it.** The composition theorems need an order in which each part relies only on earlier ones.
11. **A proof would unlock.** Verification of loops of agents, one agent at a time.
12. **A counterexample would end.** Reuse of a component contract in a loop without a delay.
13. **Uncertainty about novelty.** Circular rules for safety properties are known. Targets 2 to 4 in this form were not found.

</details>
