# 038 — Success with probability one when the state is hidden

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

**Output:** `038_almost_sure_success_unseen_state.lean`  
**Programme:** Repair under partial observation  
**Priority:** High, difficult  
**Reasoning:** Fugu Max V2 Extra High

```text
Separate three meanings of success for a player who cannot see the
state, and find which of them depend on probabilities.

SUPPLIED
Finite sets of states, actions and observations. An observation for each
state. For each state and action a rational probability distribution on
next states. An initial state and a set T of target states that are never
left. A strategy maps finite histories of actions and observations to
actions. Success is sure when every positive-probability play reaches T,
almost sure when T is reached with probability one, and limit sure when
strategies reach T with probability at least 1 - ε for each ε > 0.

PROBLEM
Characterize almost sure success by a finite object and compare the
three notions.

TARGETS
1. Whether almost sure success from an initial state depends only on
   which probabilities are zero. Prove or refute.
2. A finite system on sets of possible states, with a fixed point on it,
   that decides almost sure success. Prove both directions.
3. From a positive answer, a strategy whose choice depends only on the
   current set of possible states. If this is false, give the least
   memory that is enough.
4. An exponential lower bound on that memory, by a family.
5. Almost sure and limit sure success differ. Give the smallest example
   you can and prove both halves with exact probabilities.

CONVERSES
Does limit sure success depend only on which probabilities are zero?

COUNTERMODELS REQUIRED
Almost sure and not sure. Limit sure and not almost sure. A state set from
which each single state can succeed and no common strategy does.

DEGENERATE CASES
The initial state in T. T empty. One observation for all states. A different
observation for each state. An action with one outcome.

GENERALIZATION
Require that a set of forbidden states is avoided surely while T is
reached almost surely.

COMPUTATION
An executable decision procedure for almost sure success on finite data,
with the strategy as output, proved correct.

SHORTCUTS NOT ACCEPTED
Do not let the strategy read the state. Do not assume that the set of possible
states is always a singleton. Define the probability of a play set by finite
sums and a limit, or by a measure that you construct.

Return Lean only.
```

**Value:** Retrying is the most common repair in practice, and it succeeds almost surely, not surely. The project cannot express that yet.

<details><summary>Missing-result certificate</summary>

1. **Question.** Separate three meanings of success for a player who cannot see the state, and find which of them depend on probabilities.
2. **Source.** GAP-03: "probabilistic winning criteria remain open".
3. **Supporting results.** The ones under 4.
4. **Closest in Anomalon.** ANM-015, ANM-044 with AUD-008: sure success, no probabilities.
5. **Closest in Aleph.** `probability_normalized`, `probability_at_most_one`: finite distributions only.
6. **Closest in Apeiron.** None.
7. **Mathlib v4.35.0.** `PMF`, Markov kernels, Ionescu-Tulcea. No partially observed games.
8. **AlephIR.** No declaration with this conclusion among the exported records (section 6).
9. **Missing.** From a fixed point on belief sets to probability one, and back.
10. **Why the present results do not settle it.** The present theorem quantifies over all plays, and a fair coin that never lands breaks it.
11. **A proof would unlock.** Verified retry plans.
12. **A counterexample would end.** Planning by sets of states if target 1 fails.
13. **Uncertainty about novelty.** Decidability of almost sure reaching under partial observation is known. A Lean proof was not found.

</details>
