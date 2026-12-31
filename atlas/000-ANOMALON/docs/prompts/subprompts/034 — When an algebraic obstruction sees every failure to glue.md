# 034 — When an algebraic obstruction sees every failure to glue: subprompts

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

Assembled output: `034_algebraic_obstruction_completeness.lean`. Model: Fugu Max V2 Extra High.

| Part | Obligation | Needs |
|---|---|---|
| 034.00 | Shared definitions | none |
| 034.01 | Global gives formal for every K; degenerate cases | 00 |
| 034.02 | Coset systems over a finite ring: which K detects every failure | 00, 01 |
| 034.03 | A failure no commutative ring detects, and a formal-everywhere system with no global solution | 00, 01 |
| 034.04 | Condition on the contexts alone, and whether it is necessary | 00, 01 |
| 034.05 | Condition on the S_i weaker than cosets | 00, 02 |
| 034.06 | Does detection by K give detection by some prime field? Nonnegative coefficients | 00, 01 |
| 034.07 | F₂ elimination: formal solution or excluding functional | 00 |

Waves: {00}, then {01, 07}, then {02, 03, 04, 06}, then 05.

### 034.00 — Shared definitions

```text
Part 034.00 of target 034. Write the shared definitions only.

SETTING
A finite type V of variables with DecidableEq, a finite type D, and
contexts C : Fin n → Finset V covering V. For each i a nonempty set
S i of functions C i → D (represent them as functions V → D up to
agreement on C i, or as functions on the subtype; say which). Assume
S i and S j have the same restrictions to C i ∩ C j. A global solution
is g : V → D whose restriction to each C i lies in S i.

Fix a commutative ring K. A formal solution through s ∈ S 0 (n ≥ 1)
gives each i an element r i of the free K-module on S i
(S i →₀ K), with r 0 = single s 1, such that r i and r j have the same
image in the free module on restrictions to C i ∩ C j (pushforward by
restriction, Finsupp.mapDomain). A failure at s is detected by K when
no formal solution through s exists, and s extends to no global
solution.

FIXED NAMES
- `System (V D n)` : a structure carrying C, S, cover, nonemptiness and
  pairwise agreement of restrictions
- `GlobalThrough (Σ) (s) : Prop`
- `FormalThrough (K) (Σ) (s) : Prop`
- `Detects (K) (Σ) (s) : Prop` : ¬ GlobalThrough ∧ ¬ FormalThrough
- `DetectsAll (K) (Σ) : Prop` : every s with ¬ GlobalThrough is
  detected

Give one instance of `System` to show the hypotheses can hold.

Return Lean only.
```

### 034.01 — Global gives formal; degenerate cases

```text
Part 034.01 of target 034.

SUPPLIED DEFINITIONS
<paste responses/034/034.00.lean>

TASK
1. GlobalThrough Σ s → FormalThrough K Σ s, for every commutative ring
   K (no nontriviality needed).
2. Degenerate cases, each with exact verdicts: one context; pairwise
   disjoint contexts; K the zero ring (every s has a formal solution,
   so nothing is detected); D with one element.

FIXED NAMES
- `formal_of_global`
- `detectsAll_one_context`, `detectsAll_disjoint`,
  `formal_zero_ring`, `detectsAll_unique_D`

Return Lean only.
```

### 034.02 — Coset systems

```text
Part 034.02 of target 034.

SUPPLIED DEFINITIONS
<paste responses/034/034.00.lean>

SUPPLIED RESULTS
<paste the BEGIN..END block of responses/034/034.01.lean>

TASK
Let D be a module over a finite commutative ring A, and every S i a
coset of a submodule of (C i → D). Decide whether some K detects every
failure for all such systems, and state which K (for example ℤ, A, or
a ring built from A). Prove the positive part, and give a system where
a natural candidate K fails if one does.

FIXED NAMES
- `IsCosetSystem`
- `detectsAll_coset` (with your K)
- `coset_candidate_fails` if you show a failure

Return Lean only.
```

### 034.03 — Undetected failures

```text
Part 034.03 of target 034.

SUPPLIED DEFINITIONS
<paste responses/034/034.00.lean>

SUPPLIED RESULTS
<paste the BEGIN..END block of responses/034/034.01.lean>

TASK
1. A system with a formal solution through every local solution over a
   stated ring and no global solution. Make it as small as you can.
2. Decide whether some failure is detected by no commutative ring at
   all. Give the smallest example you can, with proof that every
   commutative ring K admits a formal solution through it, or prove
   that for every failure some ring detects it (name the ring).

FIXED NAMES
- `formal_everywhere_no_global`
- `undetectable_failure` or `some_ring_detects`

Do not call the obstruction complete because it detects one cycle. Do
not assume a formal solution has one term.

Return Lean only.
```

### 034.04 — Condition on contexts

```text
Part 034.04 of target 034.

SUPPLIED DEFINITIONS
<paste responses/034/034.00.lean>

SUPPLIED RESULTS
<paste the BEGIN..END block of responses/034/034.01.lean>

TASK
1. A condition on the contexts C alone under which, for every D and all
   S i, every K that is nontrivial detects every failure (for example
   acyclicity of the cover in a sense you define). Prove it.
2. Decide whether the condition is necessary: for contexts failing it,
   build D and S i with a failure undetected by some nontrivial K.

FIXED NAMES
- `ContextCondition (C) : Prop`
- `detectsAll_of_contextCondition`
- `contextCondition_necessary` or `contextCondition_necessary_false`

Return Lean only.
```

### 034.05 — Weaker condition on the S_i

```text
Part 034.05 of target 034.

SUPPLIED DEFINITIONS
<paste responses/034/034.00.lean>

SUPPLIED RESULTS
<paste the BEGIN..END block of responses/034/034.02.lean>

TASK
Give a condition on the S i, strictly weaker than the coset condition
of 034.02, under which some stated K detects every failure. Prove it,
and give a system satisfying it that is not a coset system.

FIXED NAMES
- `LocalCondition`, `coset_localCondition`, `detectsAll_of_localCondition`
- `localCondition_not_coset`

Return Lean only.
```

### 034.06 — Prime fields and nonnegative coefficients

```text
Part 034.06 of target 034.

SUPPLIED DEFINITIONS
<paste responses/034/034.00.lean>

SUPPLIED RESULTS
<paste the BEGIN..END block of responses/034/034.01.lean>

TASK
1. Decide: if some commutative ring detects a failure, does ZMod p for
   some prime p detect it? Prove it or give a counterexample.
2. Over an ordered field, define formal solutions with nonnegative
   coefficients. Show that a global solution gives one, and decide
   whether a nonnegative formal solution through s implies a global
   solution through s, with proof or counterexample.

FIXED NAMES
- `detects_prime_field` or `detects_prime_field_false`
- `NonnegFormalThrough`, `nonnegFormal_of_global`
- `global_of_nonnegFormal` or `global_of_nonnegFormal_false`

Return Lean only.
```

### 034.07 — F₂ elimination

```text
Part 034.07 of target 034.

SUPPLIED DEFINITIONS
<paste responses/034/034.00.lean>

TASK
For K = ZMod 2 and a system given by lists, write an executable
procedure by Gaussian elimination that returns either a formal solution
through s or a linear functional that is 1 on the forced value at s and
0 on every compatibility constraint, which rules out formal solutions.
Prove both outcomes correct. Run it on a three-context example.

FIXED NAMES
- `f2Solve`, `f2Solve_formal_spec`, `f2Solve_functional_spec`

Return Lean only.
```
