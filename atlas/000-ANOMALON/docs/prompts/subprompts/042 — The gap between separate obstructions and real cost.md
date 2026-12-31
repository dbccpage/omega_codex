# 042 — The gap between separate obstructions and real cost: subprompts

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

Assembled output: `042_and_or_cost_gap.lean`. Model: Fugu Max V2 Max.

| Part | Obligation | Needs |
|---|---|---|
| 042.00 | Shared definitions: rule systems, enough sets, cuts, packings | none |
| 042.01 | Degenerate cases; packing total never exceeds cost | 00 |
| 042.02 | One premise per rule: equality, with a procedure | 00, 01 |
| 042.03 | Two premises: unbounded ratio, growth rate, upper bound | 00, 01 |
| 042.04 | Rational packings, and a rational packing beating every natural one | 00, 01 |
| 042.05 | A structural class with equality; what equality for all costs implies | 00, 02 |
| 042.06 | Equality at unit costs with a gap at others; charging per use | 00, 01 |
| 042.07 | Small systems: least cost with derivation, best packing, gap proof | 00, 01 |

Waves: {00}, then 01, then {02, 03, 04, 06, 07}, then 05.

### 042.00 — Shared definitions

```text
Part 042.00 of target 042. Write the shared definitions only.

SETTING
A finite type of facts with DecidableEq, a start set and a target fact.
Finitely many rules (a Fintype of rule names), each with a finite set
of premises, one conclusion and a cost in ℕ. A set of rules is enough
when the target is derivable from the start set using only those rules
(derivability as the least set containing the start set and closed
under the rules in the set). Its cost is the sum of the costs of its
members, each counted once. A cut is a set of rules that meets every
set that is enough. A packing gives each cut a weight in ℕ such that,
for each rule, the weights of the cuts containing it sum to at most its
cost. Its total is the sum of all weights.

FIXED NAMES
- `RuleSystem` : a structure with facts, rules, premises, conclusion,
  cost, start, target
- `Derivable (Σ) (Rs : Finset Rule) : Fact → Prop`
- `Enough (Σ) (Rs) : Prop`, `cost (Σ) (Rs) : ℕ`
- `IsCut (Σ) (C : Finset Rule) : Prop`
- `Packing (Σ)` : weights on Finset Rule, zero off cuts, with the
  capacity condition; `Packing.total`
- `minCost (Σ) : ℕ` when the target is derivable with all rules
  (use WithTop ℕ or a hypothesis; say which)

Return Lean only.
```

### 042.01 — Degenerate cases and weak duality

```text
Part 042.01 of target 042.

SUPPLIED DEFINITIONS
<paste responses/042/042.00.lean>

TASK
1. For every packing p and every enough set Rs, p.total ≤ cost Rs.
   Count a shared rule once.
2. Degenerate cases with verdicts: target in the start set; target not
   derivable; rules without premises; zero costs; a rule whose
   conclusion is among its premises.

FIXED NAMES
- `packing_total_le_cost`
- `deg_target_in_start`, `deg_not_derivable`, `deg_no_premises`,
  `deg_zero_costs`, `deg_self_rule`

Return Lean only.
```

### 042.02 — One premise per rule

```text
Part 042.02 of target 042.

SUPPLIED DEFINITIONS
<paste responses/042/042.00.lean>

SUPPLIED RESULTS
<paste the BEGIN..END block of responses/042/042.01.lean>

TASK
If every rule has at most one premise, the largest packing total
equals minCost. Prove it, with an executable procedure that returns an
enough set and a packing whose total equals its cost.

FIXED NAMES
- `OnePremise (Σ) : Prop`
- `maxPacking_eq_minCost_onePremise`
- `solveOnePremise`, `solveOnePremise_spec`

Return Lean only.
```

### 042.03 — Unbounded gap with two premises

```text
Part 042.03 of target 042.

SUPPLIED DEFINITIONS
<paste responses/042/042.00.lean>

SUPPLIED RESULTS
<paste the BEGIN..END block of responses/042/042.01.lean>

TASK
A family of systems, rules with at most two premises, in which
minCost divided by the largest packing total is unbounded. State the
growth rate in the number of rules and prove it. Give an upper bound on
the ratio of the same form if you can.

FIXED NAMES
- `gapFamily (n)`, `gapFamily_minCost`, `gapFamily_maxPacking_le`
- `ratio_upper_bound` (if obtained)

Return Lean only.
```

### 042.04 — Rational packings

```text
Part 042.04 of target 042.

SUPPLIED DEFINITIONS
<paste responses/042/042.00.lean>

SUPPLIED RESULTS
<paste the BEGIN..END block of responses/042/042.01.lean>

TASK
1. Define packings with weights in ℚ≥0 and prove weak duality for them.
2. Compare the largest rational total with minCost: decide whether the
   gap of 042.03 persists, with the growth rate.
3. A system where some rational packing has a strictly larger total
   than every packing in ℕ.

FIXED NAMES
- `QPacking`, `qpacking_total_le_cost`
- `rational_gap` (your statement)
- `rational_beats_integral`

Return Lean only.
```

### 042.05 — A structural class with equality

```text
Part 042.05 of target 042.

SUPPLIED DEFINITIONS
<paste responses/042/042.00.lean>

SUPPLIED RESULTS
<paste the BEGIN..END block of responses/042/042.02.lean>

TASK
1. A class of rule systems, described by structure (for example by the
   shape of the hypergraph of rules), that contains the one-premise
   systems, allows several premises, and has max packing = minCost for
   every cost function. Prove it.
2. Converse: if equality holds for every cost function on a fixed
   system, what does this say about the system? State and prove.

FIXED NAMES
- `EqualityClass (Σ) : Prop`, `equality_of_class`
- `structure_of_equality`

Return Lean only.
```

### 042.06 — Unit costs and charging per use

```text
Part 042.06 of target 042.

SUPPLIED DEFINITIONS
<paste responses/042/042.00.lean>

SUPPLIED RESULTS
<paste the BEGIN..END block of responses/042/042.01.lean>

TASK
1. A system with equality when all costs are 1 and a gap for some other
   costs.
2. Charge a rule each time it is used in a derivation tree (tree cost).
   Define the matching cuts and packings and decide whether equality
   returns, for one-premise and for general systems.

FIXED NAMES
- `unit_equal_other_gap`
- `treeCost`, `tree_equality` or `tree_equality_false`

Return Lean only.
```

### 042.07 — Small systems

```text
Part 042.07 of target 042.

SUPPLIED DEFINITIONS
<paste responses/042/042.00.lean>

SUPPLIED RESULTS
<paste the BEGIN..END block of responses/042/042.01.lean>

TASK
For small systems given by lists, an executable procedure that returns
the exact minCost with an enough set attaining it, and the best packing
found with a proof that no packing exceeds it (or a proof of the gap
between the two). Prove correctness. Run it on the smallest member of
the family of 042.03.

FIXED NAMES
- `exactMinCost`, `exactMinCost_spec`, `bestPacking`, `bestPacking_spec`

Return Lean only.
```
