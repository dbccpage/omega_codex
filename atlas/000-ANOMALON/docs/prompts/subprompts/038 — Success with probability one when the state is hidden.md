# 038 — Success with probability one when the state is hidden: subprompts

Each part below is sent as its own call: the system prompt below, then that part's user prompt. See [README](README.md) for the order, where responses go and how they are joined.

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

RULES FOR SUBPROMPTS:

- This call solves one part of a larger target. Solve only the part named
  in the user prompt. Other parts are sent separately.
- The part number has the form NNN.KK. Part NNN.00 writes the shared
  definitions. Every later part receives that file and must copy it
  verbatim at the top of its own file, without changing, renaming or
  adding to its definitions.
- When the user prompt supplies blocks from earlier parts, copy them
  verbatim after the definitions and use their results. Do not prove
  them again and do not change their statements.
- Put your own declarations between the two lines
  -- ==== BEGIN NNN.KK ====
  -- ==== END NNN.KK ====
  The block starts with `namespace TNNN` and ends with `end TNNN`
  (for example `namespace T029`), so that blocks can be joined in order.
- Put your `#print axioms` lines after your END line.
- Use the declaration names that the user prompt fixes. Name anything
  else as you need, without clashing with supplied names.
- If a fixed statement turns out to be false, keep the fixed name for
  the strongest true statement you prove, prove the refutation under the
  name with `_false` appended, and say so in one comment line.
```

## USER PROMPTS

Assembled output: `038_almost_sure_success_unseen_state.lean`. Model: Fugu Max V2 Extra High.

| Part | Obligation | Needs |
|---|---|---|
| 038.00 | Shared definitions: model, strategies, probability of reaching T | none |
| 038.01 | Degenerate cases; almost sure but not sure; each state succeeds, no common strategy | 00 |
| 038.02 | Almost sure success depends only on which probabilities are zero | 00 |
| 038.03 | Fixed point on sets of possible states that decides almost sure success | 00, 02 |
| 038.04 | Strategies on the current set of possible states, or the least memory | 00, 03 |
| 038.05 | Exponential lower bound on memory | 00, 04 |
| 038.06 | Almost sure versus limit sure, and whether limit sure is qualitative | 00 |
| 038.07 | Avoid a forbidden set surely while reaching T almost surely | 00, 03 |
| 038.08 | Executable decision procedure with the strategy as output | 00, 03, 04 |

Waves: {00}, then {01, 02, 06}, then 03, then {04, 07}, then {05, 08}.

### 038.00 — Shared definitions

```text
Part 038.00 of target 038. Write the shared definitions only.

SETTING
Finite types of states St, actions Act and observations Obs, with
DecidableEq. obs : St → Obs. For each state and action a rational
probability distribution δ s a on next states (nonnegative, sums to 1).
An initial state s₀ and a target set T ⊆ St that is never left: from a
state in T every positive-probability successor is in T. A strategy maps
finite histories of actions and observations (starting with obs s₀) to
actions; it never reads the state. Success is sure when every
positive-probability play reaches T, almost sure when T is reached with
probability one, and limit sure when for each ε > 0 some strategy
reaches T with probability at least 1 − ε.

Define the probability of reaching T within n steps by a finite sum
over state sequences of length n, and the probability of reaching T as
the limit (it is monotone and bounded, so take the supremum over n, in ℝ
or as a statement about all rational bounds; say which). Do not use a
measure on infinite plays unless you construct it.

FIXED NAMES
- `POMDP (St Act Obs)` : a structure with obs, δ, T and the
  never-left property
- `Hist`, `Strategy`
- `reachWithin (M) (σ) (s₀) (n : ℕ) : ℚ`
- `SureWin`, `AlmostSureWin`, `LimitSureWin` (each for M, s₀)
- `support (M) : St → Act → Set St` : the positive-probability successors

ALSO PROVE
- `reachWithin_mono` in n, and `reachWithin_le_one`.

Return Lean only.
```

### 038.01 — Degenerate cases and basic countermodels

```text
Part 038.01 of target 038.

SUPPLIED DEFINITIONS
<paste responses/038/038.00.lean>

TASK
1. Degenerate cases with verdicts: s₀ ∈ T; T empty; one observation for
   all states; a different observation for each state (relate to the
   fully observed case); an action with one outcome.
2. An instance with AlmostSureWin and not SureWin.
3. A set of states B such that from each single s ∈ B some strategy wins
   almost surely, while no single strategy wins almost surely from the
   uniform (or any) initial distribution on B with the same observation.

FIXED NAMES
- `win_of_mem_T`, `not_win_T_empty`, `win_full_obs_iff`,
  `win_blind`, `win_deterministic_action`
- `almost_sure_not_sure`
- `each_state_wins_no_common`

Return Lean only.
```

### 038.02 — Only the supports matter

```text
Part 038.02 of target 038.

SUPPLIED DEFINITIONS
<paste responses/038/038.00.lean>

TASK
Prove or refute: if two POMDPs on the same St, Act, Obs, obs, T have
δ with the same supports for every state and action, then almost sure
success from s₀ holds in one exactly when it holds in the other.

FIXED NAMES
- `almostSureWin_support_iff` or `almostSureWin_support_iff_false`

Return Lean only.
```

### 038.03 — Fixed point on belief supports

```text
Part 038.03 of target 038.

SUPPLIED DEFINITIONS
<paste responses/038/038.00.lean>

SUPPLIED RESULTS
<paste the BEGIN..END block of responses/038/038.02.lean>

TASK
Define the belief support after a history (the set of states consistent
with it), its update by an action and an observation, and a finite
system on Finset St with a fixed point (for example a greatest fixed
point of sets from which the player can stay almost surely while
keeping positive probability of reaching T). Prove: AlmostSureWin from
s₀ exactly when {s₀} is in that fixed point. Both directions.

FIXED NAMES
- `beliefUpdate`, `AlmostSureRegion (M) : Set (Finset St)`
- `almostSureWin_iff_region`

Return Lean only.
```

### 038.04 — Belief-support strategies, or the least memory

```text
Part 038.04 of target 038.

SUPPLIED DEFINITIONS
<paste responses/038/038.00.lean>

SUPPLIED RESULTS
<paste the BEGIN..END block of responses/038/038.03.lean>

TASK
From AlmostSureWin, build a winning strategy whose action depends only
on the current belief support (allow randomization only if you must,
and say so). If that is false, give a counterexample and the least
memory that is enough, with proof.

FIXED NAMES
- `beliefStrategy`, `beliefStrategy_wins`
  (or `belief_memory_false` and `memory_enough`)

Return Lean only.
```

### 038.05 — Exponential memory lower bound

```text
Part 038.05 of target 038.

SUPPLIED DEFINITIONS
<paste responses/038/038.00.lean>

SUPPLIED RESULTS
<paste the BEGIN..END block of responses/038/038.04.lean>

TASK
A family M_n with O(n) states such that every almost surely winning
strategy given by a finite memory machine needs at least 2ⁿ (or
another exponential) memory states. Prove the lower bound.

FIXED NAMES
- `memoryFamily (n)`, `memory_lower_bound`

Return Lean only.
```

### 038.06 — Almost sure versus limit sure

```text
Part 038.06 of target 038.

SUPPLIED DEFINITIONS
<paste responses/038/038.00.lean>

TASK
1. The smallest instance you can with LimitSureWin and not
   AlmostSureWin. Prove both halves with exact probabilities: for each
   rational ε > 0 a strategy reaching T with probability ≥ 1 − ε, and
   no strategy reaching T with probability 1.
2. Decide whether limit sure success depends only on which
   probabilities are zero. Prove it or give two POMDPs with the same
   supports that differ.

FIXED NAMES
- `limit_sure_not_almost_sure`
- `limitSureWin_support_iff` or `limitSureWin_support_iff_false`

Return Lean only.
```

### 038.07 — Safety with almost sure reachability

```text
Part 038.07 of target 038.

SUPPLIED DEFINITIONS
<paste responses/038/038.00.lean>

SUPPLIED RESULTS
<paste the BEGIN..END block of responses/038/038.03.lean>

TASK
Add a forbidden set F disjoint from T. The goal: every
positive-probability play avoids F, and T is reached almost surely.
Adapt the fixed point of 038.03 and prove the characterization.

FIXED NAMES
- `SafeAlmostSureWin`, `safeAlmostSureWin_iff_region`

Return Lean only.
```

### 038.08 — Executable decision procedure

```text
Part 038.08 of target 038.

SUPPLIED DEFINITIONS
<paste responses/038/038.00.lean>

SUPPLIED RESULTS
<paste the BEGIN..END blocks of responses/038/038.03.lean and 038.04.lean>

TASK
An executable procedure on finite data that decides AlmostSureWin from
s₀ and, when it holds, outputs the belief-support strategy as a finite
table. Prove both answers correct and the strategy winning. Run it on
the instance of 038.01 item 2.

FIXED NAMES
- `decideAlmostSure`, `decideAlmostSure_spec`, `strategyTable_wins`

Return Lean only.
```
