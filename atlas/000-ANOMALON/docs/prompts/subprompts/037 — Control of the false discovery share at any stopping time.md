# 037 — Control of the false discovery share at any stopping time: subprompts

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

Assembled output: `037_anytime_false_discovery_control.lean`. Model: Fugu Max V2 Extra High.

| Part | Obligation | Needs |
|---|---|---|
| 037.00 | Shared definitions: finite probability tree, rule, stopping times | none |
| 037.01 | Degenerate cases | 00 |
| 037.02 | Budget condition giving E[V] ≤ q·E[max(R, 1)] at every stopping time | 00 |
| 037.03 | Does the same condition bound the expected share? Countermodels | 00, 02 |
| 037.04 | The least constant c(q, N) | 00, 02, 03 |
| 037.05 | An added condition that restores q, and why it is needed | 00, 02, 03 |
| 037.06 | Converse: does control force a budget condition? | 00, 02 |
| 037.07 | Values with conditional mean at most 1 | 00, 02 |
| 037.08 | Exact backward recursion for the largest share over stopping times | 00 |

Waves: {00}, then {01, 02, 08}, then {03, 06, 07}, then {04, 05}.

### 037.00 — Shared definitions

```text
Part 037.00 of target 037. Write the shared definitions only.

SETTING
A finite probability tree of depth N with rational weights: at each
node, finitely many children with nonnegative rational probabilities
summing to 1. At step t one hypothesis arrives; whether it is null is
fixed in advance (nullAt : Fin N → Bool). Along a path the rule sees a
value p_t ∈ [0, 1] (rational) and accepts when p_t ≤ a_t, where a_t
depends only on the past. For each null t and each past, the
conditional probability that p_t ≤ u is at most u for every u. R is the
number of acceptances and V the number of null acceptances. A stopping
time depends on the past only. Expectations are finite rational sums.

Represent paths as lists or as Fin N → outcome; represent the tree by
a transition kernel giving each history a finite distribution. Say in
one comment which. Do not use reals or floating point.

FIXED NAMES
- `Tree (N)`, `Path`, `prob : Path → ℚ`
- `Rule` : the levels a_t as functions of the history
- `pval`, `accepts`, `numR`, `numV` (as functions of a path and a time)
- `ValidP (tree) (nullAt) : Prop` : the conditional super-uniformity
- `StoppingTime (N)` : a function of paths to Fin (N+1) that depends
  only on the past
- `expect : (Path → ℚ) → ℚ`
- `share (path) (t) : ℚ := numV / max numR 1`

ALSO PROVE
- `expect_const`, `expect_add`, `expect_nonneg` (linearity and
  positivity, as needed later)

Give one instance of a tree, rule and stopping time.

Return Lean only.
```

### 037.01 — Degenerate cases

```text
Part 037.01 of target 037.

SUPPLIED DEFINITIONS
<paste responses/037/037.00.lean>

TASK
Exact verdicts on E[V / max(R, 1)] at every stopping time for: all
hypotheses null; none null; q = 0; q = 1; N = 0; stopping at once.
State each for every rule satisfying the budget condition you will use,
or for every rule where no condition is needed.

FIXED NAMES
- `share_none_null`, `share_N_zero`, `share_stop_zero`,
  `share_all_null_bound`, `share_q_zero`, `share_q_one`

Return Lean only.
```

### 037.02 — Budget condition and the ratio of expectations

```text
Part 037.02 of target 037.

SUPPLIED DEFINITIONS
<paste responses/037/037.00.lean>

TASK
State a budget condition on (a_t) in terms of past acceptances (for
example: a_t ≤ q · (number of acceptances before t, plus one) · w_t
with spending weights w_t summing to at most 1; choose and justify by
the proof). Prove: under ValidP, for every stopping time τ,
E[V_τ] ≤ q · E[max(R_τ, 1)]. Do not condition on the gate being active.
State any independence you use.

FIXED NAMES
- `Budget (q) (rule) : Prop`
- `expect_V_le_at_stopping`

Return Lean only.
```

### 037.03 — The expected share

```text
Part 037.03 of target 037.

SUPPLIED DEFINITIONS
<paste responses/037/037.00.lean>

SUPPLIED RESULTS
<paste the BEGIN..END block of responses/037/037.02.lean>

TASK
1. Decide whether Budget gives E[V_τ / max(R_τ, 1)] ≤ q at every
   stopping time. If not, give a tree, rule and τ with exact rational
   values where it fails.
2. A rule that controls the share at the fixed time N and not at some
   stopping time.
3. A gate that is safe while active and not after it closes (state
   "active" and "closes" exactly).

FIXED NAMES
- `share_le_q_at_stopping` or `share_le_q_at_stopping_false`
- `fixed_time_not_stopping`
- `gate_safe_active_not_after`

Return Lean only.
```

### 037.04 — The least constant

```text
Part 037.04 of target 037.

SUPPLIED DEFINITIONS
<paste responses/037/037.00.lean>

SUPPLIED RESULTS
<paste the BEGIN..END blocks of responses/037/037.02.lean and 037.03.lean>

TASK
Let c(q, N) be the least constant such that Budget gives
E[V_τ / max(R_τ, 1)] ≤ c(q, N) for every tree of depth N, valid values
and stopping time τ. Determine c(q, N) exactly, or give upper and lower
bounds that match in q or in N. Prove each bound, the lower bounds by
explicit trees.

FIXED NAMES
- `shareUpper (q N)`, `shareLower (q N)`
- `share_le_shareUpper`, `shareLower_attained`

Return Lean only.
```

### 037.05 — Restoring the bound q

```text
Part 037.05 of target 037.

SUPPLIED DEFINITIONS
<paste responses/037/037.00.lean>

SUPPLIED RESULTS
<paste the BEGIN..END blocks of responses/037/037.02.lean and 037.03.lean>

TASK
An added condition, on the joint law of the values (for example
independence of null values from the rest, or positive dependence) or
on the rule (for example monotone levels), under which Budget gives
E[V_τ / max(R_τ, 1)] ≤ q at every stopping time. Prove it, and give an
instance satisfying everything except the added condition where the
bound fails.

FIXED NAMES
- `Restoring`, `share_le_q_of_restoring`, `restoring_needed`

Return Lean only.
```

### 037.06 — Converse

```text
Part 037.06 of target 037.

SUPPLIED DEFINITIONS
<paste responses/037/037.00.lean>

SUPPLIED RESULTS
<paste the BEGIN..END block of responses/037/037.02.lean>

TASK
If a rule keeps E[V_τ / max(R_τ, 1)] ≤ q for every tree with valid
values and every stopping time, must it satisfy a budget condition?
State which one and prove it, or give a rule that controls the share
and violates every budget condition of the form you consider.

FIXED NAMES
- `budget_of_control` or `budget_of_control_false`

Return Lean only.
```

### 037.07 — Values with conditional mean at most 1

```text
Part 037.07 of target 037.

SUPPLIED DEFINITIONS
<paste responses/037/037.00.lean>

SUPPLIED RESULTS
<paste the BEGIN..END block of responses/037/037.02.lean>

TASK
Replace p-values by nonnegative rational values e_t whose conditional
mean under the null is at most 1, with acceptance when e_t ≥ 1/a_t.
State the matching budget condition and prove the result of 037.02 in
this setting. Say whether the share bound changes.

FIXED NAMES
- `ValidE`, `BudgetE`, `expect_V_le_at_stopping_e`

Return Lean only.
```

### 037.08 — Exact backward recursion

```text
Part 037.08 of target 037.

SUPPLIED DEFINITIONS
<paste responses/037/037.00.lean>

TASK
For a given finite tree and rule, compute the largest value of
E[V_τ / max(R_τ, 1)] over stopping times τ by backward recursion in
exact rationals (stop or continue at each node). Prove that the result
equals the maximum over all stopping times and that some stopping time
attains it. Run it on one tree of depth 2 or 3.

FIXED NAMES
- `bestShare`, `bestShare_ge`, `bestShare_attained`

Return Lean only.
```
