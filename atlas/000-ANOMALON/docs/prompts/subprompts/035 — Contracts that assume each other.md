# 035 — Contracts that assume each other: subprompts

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

Assembled output: `035_circular_contracts.lean`. Model: Fugu Max V2 Max.

| Part | Obligation | Needs |
|---|---|---|
| 035.00 | Shared definitions | none |
| 035.01 | Degenerate cases; countermodels for eventual promises and for no delay | 00 |
| 035.02 | The circular rule for a class defined on prefixes | 00 |
| 035.03 | The class is as large as possible | 00, 02 |
| 035.04 | Joint soundness versus soundness of each promise alone | 00, 02 |
| 035.05 | Completeness of the rule for given components | 00, 02 |
| 035.06 | Completeness when contracts mention only shared variables | 00, 02, 05 |
| 035.07 | Well founded order in place of the delay; numeric loss | 00, 02 |
| 035.08 | Finite automata: decide the premises, return a trace | 00, 02 |

Waves: {00}, then {01, 02}, then {03, 04, 05, 07, 08}, then 06.

### 035.00 — Shared definitions

```text
Part 035.00 of target 035. Write the shared definitions only.

SETTING
An alphabet Σ. A trace is w : ℕ → Σ. A property is P : Set (ℕ → Σ).
P holds up to n on w when some trace in P agrees with w below n. A
component i, among finitely many (i : Fin k), has an assumption A i and
a promise G i, and is a set M i of traces such that for each w ∈ M i
and n: if A i holds up to n on w, then G i holds up to n + 1 on w.

FIXED NAMES
- `UpTo (P) (n : ℕ) (w) : Prop`
- `Honest (A G M : Set (ℕ → Σ)) : Prop` : the component condition
- `Premise (A G : Fin k → Set (ℕ → Σ)) : Prop` : for each i, the
  intersection of the G j with j ≠ i is contained in A i
- `Conclusion (G M : Fin k → Set (ℕ → Σ)) : Prop` : every trace in all
  M i lies in every G i
- `IsSafety (P) : Prop` : w ∈ P when UpTo P n w for every n

ALSO PROVE
- `upTo_mono : UpTo P (n+1) w → UpTo P n w`
- `upTo_zero` (state the exact condition, which depends on P ≠ ∅)

Return Lean only.
```

### 035.01 — Degenerate cases and countermodels

```text
Part 035.01 of target 035.

SUPPLIED DEFINITIONS
<paste responses/035/035.00.lean>

TASK
1. Degenerate cases with verdicts: no components (k = 0); A i empty;
   G i all traces; Σ with one letter; M i empty.
2. Two honest components whose combination breaks a promise about
   eventual behaviour (a property that is not a safety property).
3. A failure of the rule when the delay is removed: replace n + 1 by n
   in Honest, and give honest components satisfying Premise whose
   intersection violates some G i, with every G i a safety property.

FIXED NAMES
- `conclusion_k_zero`, `honest_A_empty`, `honest_G_univ`,
  `conclusion_unit_alphabet`, `conclusion_M_empty`
- `eventual_promise_breaks`
- `no_delay_breaks`

Return Lean only.
```

### 035.02 — The circular rule

```text
Part 035.02 of target 035.

SUPPLIED DEFINITIONS
<paste responses/035/035.00.lean>

TASK
Define a class of properties by a condition on prefixes (the natural
candidate is IsSafety, or nonempty safety; choose and justify by the
proof). Prove: if every G i is in the class, every component is honest
and Premise A G holds, then Conclusion G M. Do not assume an order on
components or acyclic dependence. Do not assume the conclusion at step
n + 1: the proof is an induction on n.

FIXED NAMES
- `RuleClass (P) : Prop`
- `circular_rule`

Return Lean only.
```

### 035.03 — Maximality of the class

```text
Part 035.03 of target 035.

SUPPLIED DEFINITIONS
<paste responses/035/035.00.lean>

SUPPLIED RESULTS
<paste the BEGIN..END block of responses/035/035.02.lean>

TASK
For every property G outside RuleClass, build assumptions, promises and
honest components (two suffice if they do) with G among the promises,
Premise satisfied and Conclusion violated. State any extra hypothesis
on Σ you need (for example at least two letters) and show it is needed.

FIXED NAMES
- `ruleClass_maximal`

Return Lean only.
```

### 035.04 — Joint versus separate soundness

```text
Part 035.04 of target 035.

SUPPLIED DEFINITIONS
<paste responses/035/035.00.lean>

SUPPLIED RESULTS
<paste the BEGIN..END block of responses/035/035.02.lean>

TASK
Call the rule sound for a tuple (G 1, ..., G k) when every choice of A
and honest M with Premise gives Conclusion. Decide whether soundness
for the tuple implies soundness for each G i used alone (k = 1, or the
tuple with the others replaced by all traces). Prove or give an
instance.

FIXED NAMES
- `RuleSound`, `ruleSound_each` or `ruleSound_each_false`

Return Lean only.
```

### 035.05 — Completeness for given components

```text
Part 035.05 of target 035.

SUPPLIED DEFINITIONS
<paste responses/035/035.00.lean>

SUPPLIED RESULTS
<paste the BEGIN..END block of responses/035/035.02.lean>

TASK
Given sets M i and a goal property Φ with ⋂ M i ⊆ Φ, decide whether
there always exist A i and G i in RuleClass, with each M i honest for
(A i, G i) and Premise A G, such that ⋂ G i ⊆ Φ. If it fails, give the
exact extra condition on Φ or on the M i under which it holds, and an
instance where it fails.

FIXED NAMES
- `rule_complete` or `rule_complete_false` with `rule_complete_of`

Return Lean only.
```

### 035.06 — Completeness with shared variables only

```text
Part 035.06 of target 035.

SUPPLIED DEFINITIONS
<paste responses/035/035.00.lean>

SUPPLIED RESULTS
<paste the BEGIN..END blocks of responses/035/035.02.lean and 035.05.lean>

TASK
Let Σ = ∀ x : Var, Val x for a finite type Var and finite types Val x.
Component i owns a set of variables; A i and G i may depend only on the
variables it shares with other components. Decide the completeness
question of 035.05 in this setting. Give a failure of completeness or
a proof.

FIXED NAMES
- `DependsOnly`, `shared_complete` or `shared_complete_false`

Return Lean only.
```

### 035.07 — Well founded order and numeric loss

```text
Part 035.07 of target 035.

SUPPLIED DEFINITIONS
<paste responses/035/035.00.lean>

SUPPLIED RESULTS
<paste the BEGIN..END block of responses/035/035.02.lean>

TASK
1. Replace the delay n ↦ n + 1 by a relation ≺ on events (pairs of a
   component and a time): a promise of i at event e may use assumptions
   at events ≺ e. Find what ≺ must satisfy (for example well founded)
   for the circular rule to stay sound, prove soundness, and show that
   dropping the condition breaks it.
2. Let each promise hold with a loss: a quantitative version where
   guarantee values in ℚ≥0 degrade by at most δ i per step. Bound the
   total loss of the combination after n steps, and show the bound is
   attained.

FIXED NAMES
- `circular_rule_wf`, `circular_rule_wf_needed`
- `loss_bound`, `loss_bound_attained`

Return Lean only.
```

### 035.08 — Automata

```text
Part 035.08 of target 035.

SUPPLIED DEFINITIONS
<paste responses/035/035.00.lean>

SUPPLIED RESULTS
<paste the BEGIN..END block of responses/035/035.02.lean>

TASK
Properties given by deterministic finite automata over a finite Σ that
read prefixes (a trace is in the property when every prefix is
accepted). Write an executable procedure that decides Premise A G for
such A i and G i, and when it fails returns a finite prefix extended
to an ultimately periodic trace witnessing the failure. Prove both
outcomes correct.

FIXED NAMES
- `PrefixDFA`, `toProperty`
- `decidePremise`, `decidePremise_spec`

Return Lean only.
```
