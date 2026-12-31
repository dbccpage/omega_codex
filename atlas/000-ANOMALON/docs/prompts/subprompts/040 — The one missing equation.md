# 040 — The one missing equation: subprompts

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

Assembled output: `040_missing_equation.lean`. Model: Fugu Max V2 Max.

| Part | Obligation | Needs |
|---|---|---|
| 040.00 | Shared definitions: ground terms, derivability, repairs, weakness order | none |
| 040.01 | Degenerate cases | 00 |
| 040.02 | Congruence closure, sound and complete | 00 |
| 040.03 | Are repairs reducible to subterm repairs? Leftmost-rewriting countermodel | 00, 02 |
| 040.04 | A finite complete list of repairs, and a procedure for it | 00, 02, 03 |
| 040.05 | When a weakest repair exists; incomparable repairs | 00, 03 |
| 040.06 | Bound on the number of incomparable repairs, with a family | 00, 04 |
| 040.07 | Equations with variables; which lists arise | 00, 04 |
| 040.08 | Two missing equations | 00, 04 |

Waves: {00}, then {01, 02}, then 03, then {04, 05}, then {06, 07, 08}.

### 040.00 — Shared definitions

```text
Part 040.00 of target 040. Write the shared definitions only.

SETTING
A signature with finitely many function symbols of given arities
(a Fintype Sym with arity : Sym → ℕ). Ground terms as an inductive
type. A finite set E of ground equations (a Finset or List of pairs).
Provability E ⊢ s = t is the least congruence containing E
(reflexive, symmetric, transitive, closed under each symbol). A goal
s = t that does not follow from E. A ground equation e is a repair when
the goal follows from E with e added. e is at least as weak as e' when
e follows from E with e' added.

FIXED NAMES
- `Term (Sym arity)`, with DecidableEq
- `subterms : Term → Finset Term`
- `Provable (E) : Term → Term → Prop` as an inductive
- `IsRepair (E) (s t) (e : Term × Term) : Prop`
- `WeakerEq (E) (e e' : Term × Term) : Prop` : e follows from E ∪ {e'}

ALSO PROVE
- `provable_mono` in E, `isRepair_goal` (the goal is a repair),
  `weakerEq_refl`, `weakerEq_trans`.

Return Lean only.
```

### 040.01 — Degenerate cases

```text
Part 040.01 of target 040.

SUPPLIED DEFINITIONS
<paste responses/040/040.00.lean>

TASK
Exact descriptions of all repairs up to equivalence when: E is empty;
s = t is already provable; every symbol has arity zero; no symbol has
arity zero (then there are no ground terms: say what the statements
become); s is a subterm of t.

FIXED NAMES
- `repairs_E_empty`, `repairs_provable`, `repairs_constants`,
  `repairs_subterm`

Return Lean only.
```

### 040.02 — Congruence closure

```text
Part 040.02 of target 040.

SUPPLIED DEFINITIONS
<paste responses/040/040.00.lean>

TASK
Congruence closure on the finite set of subterms of E, s and t: an
executable procedure computing a partition of those terms, proved sound
(same class → Provable) and complete (Provable between two of those
terms → same class). Conclude that Provable E s t is decidable. Do not
assume E is confluent.

FIXED NAMES
- `congClosure`, `congClosure_sound`, `congClosure_complete`
- `decProvable`

Return Lean only.
```

### 040.03 — Subterm repairs

```text
Part 040.03 of target 040.

SUPPLIED DEFINITIONS
<paste responses/040/040.00.lean>

SUPPLIED RESULTS
<paste the BEGIN..END block of responses/040/040.02.lean>

TASK
1. Decide whether every repair is at least as strong as (implies, over
   E) a repair whose two sides are both subterms of E, s or t. Prove it,
   or give a counterexample and prove the least correction you can.
2. Countermodel: a goal where the subterm at which leftmost rewriting by
   E (oriented as given) gets stuck lies on no side of any repair of the
   list you prove complete. Define the rewriting you mean.

FIXED NAMES
- `repair_implies_subterm_repair` or
  `repair_implies_subterm_repair_false`
- `stuck_subterm_not_on_repair`

Return Lean only.
```

### 040.04 — Finite complete list

```text
Part 040.04 of target 040.

SUPPLIED DEFINITIONS
<paste responses/040/040.00.lean>

SUPPLIED RESULTS
<paste the BEGIN..END blocks of responses/040/040.02.lean and 040.03.lean>

TASK
An executable procedure, using congClosure, that returns a finite list
of repairs such that every repair is at least as strong as one on the
list. Prove each entry is a repair and the completeness of the list.
Returning s = t alone does not count without a proof of completeness.

FIXED NAMES
- `repairList`, `repairList_repairs`, `repairList_complete`

Return Lean only.
```

### 040.05 — Weakest repairs

```text
Part 040.05 of target 040.

SUPPLIED DEFINITIONS
<paste responses/040/040.00.lean>

SUPPLIED RESULTS
<paste the BEGIN..END block of responses/040/040.03.lean>

TASK
1. Characterize when a weakest repair exists that is not equivalent to
   the goal, and when the goal itself is the only weakest repair.
2. Countermodel: two incomparable repairs, both strictly stronger than
   the goal.

FIXED NAMES
- `exists_weakest_other_iff`, `goal_only_weakest_iff`
- `incomparable_repairs`

Return Lean only.
```

### 040.06 — Number of incomparable repairs

```text
Part 040.06 of target 040.

SUPPLIED DEFINITIONS
<paste responses/040/040.00.lean>

SUPPLIED RESULTS
<paste the BEGIN..END block of responses/040/040.04.lean>

TASK
Bound the number of pairwise incomparable repairs (up to equivalence)
in the size of the input (number of distinct subterms of E, s, t).
Prove the bound and give a family whose number is close to it; say how
close.

FIXED NAMES
- `incomparable_card_le`, `incomparable_family`

Return Lean only.
```

### 040.07 — Variables; which lists arise

```text
Part 040.07 of target 040.

SUPPLIED DEFINITIONS
<paste responses/040/040.00.lean>

SUPPLIED RESULTS
<paste the BEGIN..END block of responses/040/040.04.lean>

TASK
1. For equations with variables (closed under substitution), show how
   the statement of 040.03 item 1 fails, with an explicit instance.
2. Which finite sets of ground equations arise as the complete list of
   040.04 for some E and goal? Characterize them, or give necessary and
   sufficient conditions on small cases.

FIXED NAMES
- `nonground_subterm_fails`
- `arising_lists_iff` (or your strongest result)

Return Lean only.
```

### 040.08 — Two missing equations

```text
Part 040.08 of target 040.

SUPPLIED DEFINITIONS
<paste responses/040/040.00.lean>

SUPPLIED RESULTS
<paste the BEGIN..END block of responses/040/040.04.lean>

TASK
A repair is now a pair of ground equations added together. Decide
whether 040.03 item 1 and 040.04 extend (a finite complete list of pairs
with sides among subterms), prove what holds, and give an instance for
what fails.

FIXED NAMES
- `repairList2`, `repairList2_complete` or `two_repairs_fail`

Return Lean only.
```
