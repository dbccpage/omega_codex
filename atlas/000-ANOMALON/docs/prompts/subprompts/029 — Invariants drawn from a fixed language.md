# 029 — Invariants drawn from a fixed language: subprompts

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

Assembled output: `029_invariant_language_completeness.lean`. Model: Fugu Max V2 Extra High unless a part says otherwise.

| Part | Obligation | Needs |
|---|---|---|
| 029.00 | Shared definitions | none |
| 029.01 | Necessary topological condition on reachability | 00 |
| 029.02 | Compactness: sufficiency or counterexample | 00, 01 |
| 029.03 | Weakest useful one-step condition | 00, 01, 02 |
| 029.04 | Exact criterion without quantifying over invariants | 00, 01, 02, 03 |
| 029.05 | Converse relation and transitive closure | 00 |
| 029.06 | Dependence on the generating language | 00 |
| 029.07 | Natural-number successor countermodel | 00 |
| 029.08 | Integer successor countermodel | 00 |
| 029.09 | Closed-set separation, pointwise countermodel, degenerate cases | 00, 01 |
| 029.10 | Verified finite decision procedure | 00 |

Waves: {00}, then {01, 05, 06, 07, 08, 10}, then {02, 09}, then 03, then 04.

Known before sending (Jeremy, on paper, not yet in Lean). Write x ≼ y when every L-invariant containing x contains y. Then Reach ⊆ ≼, completeness is Reach = ≼, and ≼ is the intersection over L-invariants V of the complements of V × Vᶜ. Each V is clopen in the topology generated by L, so each such complement is closed in X × X. Hence completeness implies that Reach is closed in X × X. 029.01 asks only for the Lean proof. The converse is the open part.

### 029.00 — Shared definitions

```text
Part 029.00 of target 029. Write the shared definitions only.

SETTING
A type X. A relation R : X → X → Prop. A family L : Set (Set X) that
contains Set.univ and is closed under complement and binary
intersection. Reach is the reflexive transitive closure of R. An
L-invariant is a set V ∈ L with: V x and R x y imply V y. (R, L) is
complete when for all x and y with ¬ Reach x y some L-invariant
contains x and not y.

FIXED NAMES
- `IsBoolFamily (L : Set (Set X)) : Prop`
- `Reach (R : X → X → Prop) : X → X → Prop`, defined as
  `Relation.ReflTransGen R`
- `IsLInvariant (R) (L) (V : Set X) : Prop`
- `Certified (R) (L) (x y : X) : Prop`: some L-invariant contains x
  and not y
- `Complete (R) (L) : Prop`
- `specOrder (R) (L) : X → X → Prop`: every L-invariant containing x
  contains y
- `langTop (L) : TopologicalSpace X := TopologicalSpace.generateFrom L`
  (do not make it a global instance)
- `finCofin (α) : Set (Set α)`: the sets that are finite or cofinite
- `IsBoolFamily.finCofin : IsBoolFamily (finCofin α)`

ALSO PROVE
- `reach_le_specOrder : Reach R x y → specOrder R L x y`
- `complete_iff_specOrder_le : Complete R L ↔ ∀ x y, specOrder R L x y → Reach R x y`
- `isLInvariant_univ`: Set.univ is an L-invariant when IsBoolFamily L.
- Every member of a Boolean family is clopen in `langTop L`.

No other theorems. Keep the file short.

Return Lean only.
```

### 029.01 — Necessary topological condition on reachability

```text
Part 029.01 of target 029.

SUPPLIED DEFINITIONS
<paste responses/029/029.00.lean>

TASK
Prove that completeness forces Reach to be closed in X × X, where X
carries langTop L and X × X the product topology.

Argument known on paper: specOrder R L is the intersection, over
L-invariants V, of the complements of V ×ˢ Vᶜ; each V is clopen, so each
complement is closed; completeness gives Reach = specOrder.

FIXED NAMES
- `specOrder_eq_iInter` : the set of pairs in specOrder equals that
  intersection.
- `isClosed_specOrder` : specOrder is closed, for every R and every
  Boolean L.
- `complete_isClosed_reach` : IsBoolFamily L → Complete R L →
  IsClosed {p : X × X | Reach R p.1 p.2}.

State the topologies with `@` or `letI`; do not add global instances.

Return Lean only.
```

### 029.02 — Compactness: sufficiency or counterexample

```text
Part 029.02 of target 029.

SUPPLIED DEFINITIONS
<paste responses/029/029.00.lean>

SUPPLIED RESULTS
<paste the BEGIN..END block of responses/029/029.01.lean>

TASK
Decide: if langTop L is compact and Reach is closed in X × X, is
(R, L) complete?

If yes, prove it under the fixed name. If no, give an explicit X, R
and a Boolean L with langTop L compact, Reach closed and completeness
failing, and prove all three facts.

FIXED NAMES
- `compact_closed_reach_complete` for the positive answer, or
- `compact_closed_reach_not_complete` : ∃ X R L, ... for the negative
  answer. Exactly one of the two.

Do not take L to be all subsets. Do not assume Hausdorff separation of
points unless you prove it for your instance.

Return Lean only.
```

### 029.03 — Weakest useful one-step condition

```text
Part 029.03 of target 029.

SUPPLIED DEFINITIONS
<paste responses/029/029.00.lean>

SUPPLIED RESULTS
<paste the BEGIN..END blocks of responses/029/029.01.lean and 029.02.lean>

TASK
Find a condition on R itself (one step, not Reach), together with
compactness of langTop L, under which closedness of Reach implies
completeness, or under which completeness holds outright. Make the
condition as weak as you can. Then show it is not removable: an instance
where compactness and closed Reach hold, your condition fails and
completeness fails (reuse 029.02 if it applies).

FIXED NAMES
- `OneStepCondition (R) (L) : Prop` (your definition; it must not
  mention L-invariants or Reach)
- `complete_of_compact_oneStep`
- `oneStep_not_removable`

Return Lean only.
```

### 029.04 — Exact criterion without quantifying over invariants

```text
Part 029.04 of target 029.

SUPPLIED DEFINITIONS
<paste responses/029/029.00.lean>

SUPPLIED RESULTS
<paste the BEGIN..END blocks of responses/029/029.01.lean, 029.02.lean
and 029.03.lean>

TASK
Give a condition on (X, R, L) that is equivalent to Complete R L for
every X, R and Boolean L, and that does not quantify over L-invariants
or over sets in L that are closed under R. A restatement of
Reach = specOrder in other words is not accepted.

If you find no such criterion, prove a precise impossibility for the
class of criteria you examine (for example: no condition that depends
only on the topology langTop L and the closed set Reach is exact), with
two instances that agree on the data the criterion may read and differ
in completeness.

FIXED NAMES
- `ExactCriterion (R) (L) : Prop` and `complete_iff_exactCriterion`, or
- `no_topological_criterion` for the impossibility.

Return Lean only.
```

### 029.05 — Converse relation and transitive closure

```text
Part 029.05 of target 029.

SUPPLIED DEFINITIONS
<paste responses/029/029.00.lean>

TASK
1. Completeness for R is equivalent to completeness for Reach R, and
   for Relation.TransGen R. Prove each, or refute with an instance.
2. Decide whether completeness for R implies completeness for
   flip R. Prove it, or give an instance where it fails and prove the
   strongest true relation between the two.

FIXED NAMES
- `complete_reach_iff`
- `complete_transGen_iff`
- `complete_flip_iff` or `complete_flip_false`

Return Lean only.
```

### 029.06 — Dependence on the generating language

```text
Part 029.06 of target 029.

SUPPLIED DEFINITIONS
<paste responses/029/029.00.lean>

TASK
Let L' ⊆ L be Boolean families with langTop L' = langTop L.
1. Decide whether Complete R L' implies Complete R L. (Expected easy.)
2. Decide whether Complete R L implies Complete R L'. If not, give an
   instance and prove it.
3. If langTop L is compact, decide whether L and L' then have the same
   L-invariants, and conclude.

FIXED NAMES
- `complete_mono_family`
- `complete_subfamily_same_topology` or
  `complete_subfamily_same_topology_false`
- `complete_subfamily_compact`

Return Lean only.
```

### 029.07 — Natural-number successor countermodel

```text
Part 029.07 of target 029.

SUPPLIED DEFINITIONS
<paste responses/029/029.00.lean>

TASK
X = ℕ, R n m :↔ m = n + 1, L = finCofin ℕ. State the verdict on
completeness and prove it. Also prove what Reach is, and list the
L-invariants exactly.

FIXED NAMES
- `nat_succ_reach_iff : Reach succRel n m ↔ n ≤ m`
- `nat_succ_invariants` : the exact list of L-invariants
- `nat_succ_complete` or `nat_succ_not_complete`

Return Lean only.
```

### 029.08 — Integer successor countermodel

```text
Part 029.08 of target 029.

SUPPLIED DEFINITIONS
<paste responses/029/029.00.lean>

TASK
X = ℤ, R n m :↔ m = n + 1, L = finCofin ℤ. State the verdict on
completeness and prove it. Also prove what Reach is, and list the
L-invariants exactly. Then say whether Reach is closed in langTop L
squared, and prove it.

FIXED NAMES
- `int_succ_reach_iff`
- `int_succ_invariants`
- `int_succ_complete` or `int_succ_not_complete`
- `int_succ_reach_closed` or `int_succ_reach_not_closed`

Return Lean only.
```

### 029.09 — Closed-set separation, pointwise countermodel, degenerate cases

```text
Part 029.09 of target 029.

SUPPLIED DEFINITIONS
<paste responses/029/029.00.lean>

SUPPLIED RESULTS
<paste the BEGIN..END block of responses/029/029.01.lean>

TASK
1. Generalization. Define SetComplete R L: for closed A and B (in
   langTop L) with no element of A reaching an element of B, some
   L-invariant contains A and misses B. Prove SetComplete → Complete
   when points are closed, decide the converse when langTop L is
   compact, and give an instance separating them if they differ.
2. Pointwise countermodel. One (X, R, L) and points x₀, x₁ such that
   every unreachable pair (x₀, y) is certified, and some unreachable
   pair (x₁, y) is not.
3. Degenerate cases, each with a verdict and proof: X empty;
   L = {∅, univ}; R empty; R total; L = all subsets.

FIXED NAMES
- `SetComplete`, `setComplete_complete`, `complete_setComplete_compact`
  (or `..._false`)
- `pointwise_not_uniform`
- `complete_of_isEmpty`, `complete_trivial_family_iff`,
  `complete_empty_rel_iff`, `complete_total_rel`,
  `complete_powerset`

Return Lean only.
```

### 029.10 — Verified finite decision procedure

```text
Part 029.10 of target 029.

SUPPLIED DEFINITIONS
<paste responses/029/029.00.lean>

TASK
X a Fintype with DecidableEq, R decidable, L given as a List (Finset X).
Write an executable function that, for given x and y, returns either a
member V of the list that is an R-invariant with x ∈ V and y ∉ V, or a
proof that no member of the list is such a set. Prove both outcomes
correct. Separately, decide Reach R x y on finite X with a proof.

FIXED NAMES
- `findCertificate` with result type
  `{V // V ∈ Ls ∧ invariant ∧ x ∈ V ∧ y ∉ V} ⊕' (∀ V ∈ Ls, ...)`
  or an equivalent Decidable-style type
- `findCertificate_sound`, `findCertificate_complete` if the type does
  not already carry them
- `decReach`

Evaluate it with `#eval` or `decide` on one instance with three points.

Return Lean only.
```
