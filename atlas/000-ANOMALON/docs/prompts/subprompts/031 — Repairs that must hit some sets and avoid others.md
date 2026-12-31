# 031 — Repairs that must hit some sets and avoid others: subprompts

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

Assembled output: `031_two_sided_repair_certificates.lean`. Model: Fugu Max V2 Max. Second, separate attempt at 02, 05 and 06 with Fugu Ultra V2, sent without the first result.

| Part | Obligation | Needs |
|---|---|---|
| 031.00 | Shared definitions | none |
| 031.01 | Degenerate cases; each side harmless alone and no repair | 00 |
| 031.02 | Two-element members: criterion by closed alternating walks | 00 |
| 031.03 | Two-element members: procedure with a separately proved checker | 00, 02 |
| 031.04 | Two-element members: largest core size, and cores of every size | 00, 02 |
| 031.05 | Any size: complete derivation system for "no repair" | 00 |
| 031.06 | Structural condition restoring the implication, and its converses | 00, 05 |
| 031.07 | Costs: lower bound from a derivation, and tightness | 00, 05 |

Waves: {00}, then {01, 02, 05}, then {03, 04, 06, 07}.

### 031.00 — Shared definitions

```text
Part 031.00 of target 031. Write the shared definitions only.

SETTING
A finite type U with DecidableEq. Two families O B : Finset (Finset U).
A repair is S : Finset U that meets every member of O and contains no
member of B as a subset. A core is a pair (O', B') with O' ⊆ O, B' ⊆ B,
no repair for (O', B'), and a repair for every pair obtained by deleting
one member from O' or from B'.

FIXED NAMES
- `IsRepair (O B) (S : Finset U) : Prop`, decidable
- `Repairable (O B) : Prop`
- `IsCore (O B O' B') : Prop`
- `TwoBounded (O B) : Prop` : every member has at most two elements

ALSO PROVE
- `exists_core_of_not_repairable : ¬ Repairable O B → ∃ O' B', IsCore O B O' B'`
- `repairable_mono` : deleting members keeps a repair a repair.

Return Lean only.
```

### 031.01 — Degenerate cases and the basic countermodel

```text
Part 031.01 of target 031.

SUPPLIED DEFINITIONS
<paste responses/031/031.00.lean>

TASK
1. Exact verdicts with proofs: ∅ ∈ O; ∅ ∈ B; O empty; B empty; a set in
   both O and B; all members singletons.
2. Countermodel: O is met by some set, B is avoided by some set, and no
   repair exists. Choose the smallest instance you can.

FIXED NAMES
- `not_repairable_of_empty_mem_O`, `not_repairable_of_empty_mem_B`,
  `repairable_of_O_empty_iff`, `repairable_of_B_empty_iff`,
  `not_repairable_of_mem_both` (state the exact condition; it may need
  care), `repairable_singletons_iff`
- `harmless_alone_no_repair`

Return Lean only.
```

### 031.02 — Two-element members: alternating walks

```text
Part 031.02 of target 031. Model: Fugu Max V2 Max, then Fugu Ultra V2.

SUPPLIED DEFINITIONS
<paste responses/031/031.00.lean>

TASK
Assume TwoBounded O B. Define a closed alternating walk: a cyclic
sequence of elements of U joined alternately by members of O and members
of B, with singletons and the empty set handled as you state. Prove:
no repair exists exactly when such a walk of the stated kind exists
(state the parity or shape condition precisely). Both directions.

FIXED NAMES
- `AltWalk (O B)` (your inductive or structure)
- `not_repairable_iff_altWalk`

A list of all subsets of U is not a walk.

Return Lean only.
```

### 031.03 — Two-element procedure and checker

```text
Part 031.03 of target 031.

SUPPLIED DEFINITIONS
<paste responses/031/031.00.lean>

SUPPLIED RESULTS
<paste the BEGIN..END block of responses/031/031.02.lean>

TASK
For O and B given as lists of lists over a type with decidable
equality, all members of size at most two:
1. An executable checker for walk certificates, proved sound
   (accepted certificate → no repair) with no reference to the search.
2. An executable search that returns a repair or a certificate the
   checker accepts. Prove that it terminates and that each output is
   correct.
Run both on the countermodel of size 3 or 4 that you choose.

FIXED NAMES
- `checkWalk`, `checkWalk_sound`
- `solve2`, `solve2_correct`

Return Lean only.
```

### 031.04 — Two-element core size

```text
Part 031.04 of target 031.

SUPPLIED DEFINITIONS
<paste responses/031/031.00.lean>

SUPPLIED RESULTS
<paste the BEGIN..END block of responses/031/031.02.lean>

TASK
Assume TwoBounded O B and n = Fintype.card U.
1. The exact largest number of members of a core, as a function of n.
   Prove the upper bound, and give for each n a family that attains it.
2. For every m, a core with at least m members, all of size two.

FIXED NAMES
- `maxCoreSize (n : ℕ) : ℕ`
- `core_card_le`, `exists_core_card_eq`
- `exists_large_two_core`

Return Lean only.
```

### 031.05 — Complete derivation system for any size

```text
Part 031.05 of target 031. Model: Fugu Max V2 Max, then Fugu Ultra V2.

SUPPLIED DEFINITIONS
<paste responses/031/031.00.lean>

TASK
Members of O and B have any size. Define an inductive derivation system
whose judgments certify "no repair" (for example resolution between
positive clauses from O and negative clauses from B). Prove soundness
(derivable → ¬ Repairable) and completeness (¬ Repairable → derivable).
Checking one rule application must not enumerate subsets of U.

FIXED NAMES
- `Derives (O B) : <judgment> → Prop`
- `derives_sound`, `derives_complete`

Return Lean only.
```

### 031.06 — Structural condition and converses

```text
Part 031.06 of target 031. Model: Fugu Max V2 Max, then Fugu Ultra V2.

SUPPLIED DEFINITIONS
<paste responses/031/031.00.lean>

SUPPLIED RESULTS
<paste the BEGIN..END block of responses/031/031.05.lean>

TASK
1. Find a structural condition on (O, B), not a bound on sizes or
   counts, under which these three premises imply a repair: some set
   meets every member of O; some set contains no member of B; for each
   member of O some set meets it and contains no member of B.
   Prove the implication.
2. Decide whether the condition is necessary among all pairs with the
   same incidence pattern (same bipartite graph between members and
   elements up to relabeling).
3. Decide: if every subfamily pair of at most c members has a repair,
   does the whole? For which c, in terms of U or the families?

FIXED NAMES
- `RestoringCondition (O B) : Prop`
- `repairable_of_restoring`
- `restoring_necessary` or `restoring_necessary_false`
- `repairable_of_small_subfamilies` with your bound

Do not assume a repair for the combined system. Do not take B empty.

Return Lean only.
```

### 031.07 — Costs

```text
Part 031.07 of target 031.

SUPPLIED DEFINITIONS
<paste responses/031/031.00.lean>

SUPPLIED RESULTS
<paste the BEGIN..END block of responses/031/031.05.lean>

TASK
Add costs c : U → ℕ. Extend the derivation system so that a derivation
proves a lower bound on the least cost of a repair (for example a
derivation that every repair contains a set of cost at least k). Prove
the bound sound. Decide whether the extended system is tight (some
derivation reaches the true least cost for every instance), with an
instance if it is not.

FIXED NAMES
- `DerivesCost`, `derivesCost_sound`
- `derivesCost_tight` or `derivesCost_tight_false`

Return Lean only.
```
