# 036 — Number of interface modes a composite needs: subprompts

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

Assembled output: `036_interface_modes_of_a_composite.lean`. Model: Fugu Max V2 Max.

| Part | Obligation | Needs |
|---|---|---|
| 036.00 | Shared definitions | none |
| 036.01 | One weakest mode iff W has a simple shape; degenerate cases | 00 |
| 036.02 | Maximal modes are the closed pairs; covers by maximal modes | 00 |
| 036.03 | Fooling-set lower bound, a gap, and an n-bit operation needing 2ⁿ modes | 00, 02 |
| 036.04 | The composite g(f(x, y), b): upper bound, exactness, converse | 00, 02 |
| 036.05 | Trees of operations: best bound and a growth family | 00, 04 |
| 036.06 | Disjoint modes; partial operations | 00, 02 |
| 036.07 | Verified least-cover search with a lower bound certificate | 00, 03 |

Waves: {00}, then {01, 02}, then {03, 04, 06}, then {05, 07}.

### 036.00 — Shared definitions

```text
Part 036.00 of target 036. Write the shared definitions only.

SETTING
Finite types with DecidableEq. An operation f : X × Y → Z and a demand
Q : Set Z. W = {(x, y) | f (x, y) ∈ Q}. A mode is a pair (P, P') of
sets with P ×ˢ P' ⊆ W. The mode number of W is the least number of
modes whose products cover W. The same for any number of inputs: for
W ⊆ ∀ i : ι, X i, a mode is a family of sets P i with
Set.pi univ P ⊆ W. A tree of operations gives a composite whose inputs
are the leaves.

FIXED NAMES
- `IsMode (W : Set (X × Y)) (P : Set X) (P' : Set Y) : Prop`
- `modeNumber (W) : ℕ` (via Nat.find or sInf; W is finite so a cover by
  singleton modes exists)
- `IsModeN`, `modeNumberN` for ι inputs
- `OpTree` : an inductive type of trees of operations, with
  `OpTree.eval` and `OpTree.leaves`

ALSO PROVE
- `modeNumber_le_card : modeNumber W ≤ W.toFinset.card`

Return Lean only.
```

### 036.01 — One weakest mode; degenerate cases

```text
Part 036.01 of target 036.

SUPPLIED DEFINITIONS
<paste responses/036/036.00.lean>

TASK
1. Find the shape of W for which one mode is weakest among all modes
   (contains every mode componentwise), and prove both directions.
   (Expect: W is a product set, or W is empty, with care.)
2. Degenerate cases with exact mode numbers: W empty; W everything; an
   input with one value; an empty input type.

FIXED NAMES
- `weakest_mode_iff`
- `modeNumber_empty`, `modeNumber_univ`, `modeNumber_unique_input`,
  `modeNumber_isEmpty`

Return Lean only.
```

### 036.02 — Maximal modes and closed pairs

```text
Part 036.02 of target 036.

SUPPLIED DEFINITIONS
<paste responses/036/036.00.lean>

TASK
1. For P ⊆ X let P↑ = {y | ∀ x ∈ P, (x, y) ∈ W}, and dually. A closed
   pair is (P, P') with P↑ = P' and P'↓ = P. Prove that the maximal
   modes (under componentwise inclusion) are exactly the closed pairs.
2. Every cover of W by c modes can be replaced by a cover by at most c
   closed pairs.

FIXED NAMES
- `upper`, `lower`, `IsClosedPair`
- `maximal_mode_iff_closed`
- `cover_by_closed_pairs`

Return Lean only.
```

### 036.03 — Lower bound, gap, exponential operation

```text
Part 036.03 of target 036.

SUPPLIED DEFINITIONS
<paste responses/036/036.00.lean>

SUPPLIED RESULTS
<paste the BEGIN..END block of responses/036/036.02.lean>

TASK
1. A fooling set is a set of points of W no two of which lie in one
   mode. Prove: its size is at most the mode number.
2. A W where the largest fooling set is strictly smaller than the mode
   number, with both numbers proved.
3. For each n an operation on n-bit inputs (X = Y = Fin n → Bool) with
   mode number exactly 2ⁿ.

FIXED NAMES
- `IsFooling`, `fooling_card_le_modeNumber`
- `fooling_gap`
- `modeNumber_eq_two_pow`

Return Lean only.
```

### 036.04 — Composite of two operations

```text
Part 036.04 of target 036.

SUPPLIED DEFINITIONS
<paste responses/036/036.00.lean>

SUPPLIED RESULTS
<paste the BEGIN..END block of responses/036/036.02.lean>

TASK
Composite h(x, y, b) = g(f(x, y), b) with demand Q, three inputs.
1. An upper bound on the mode number of the composite from a cover of
   g's demand set and covers of the preimages under f of the first
   components of g's modes. Prove it.
2. Decide when the bound is exact; give a sufficient condition and an
   instance where it is not exact.
3. A composite with fewer modes than one of its parts.
4. Converse: if the composite needs one mode, must each part need one?
   Prove or refute.

The output of f may not be observed: modes are on x, y and b only.

FIXED NAMES
- `composite_modeNumber_le`, `composite_bound_exact_of`,
  `composite_bound_not_exact`
- `composite_fewer_modes`
- `one_mode_parts` or `one_mode_parts_false`

Return Lean only.
```

### 036.05 — Trees of operations

```text
Part 036.05 of target 036.

SUPPLIED DEFINITIONS
<paste responses/036/036.00.lean>

SUPPLIED RESULTS
<paste the BEGIN..END block of responses/036/036.04.lean>

TASK
For trees of operations in which every node, with every demand that
arises, has mode number at most m, give the best bound on the mode
number of the composite in m and the size of the tree (number of
nodes, or depth). Prove the bound and give a family of trees showing
the growth.

FIXED NAMES
- `treeBound (m size : ℕ) : ℕ`
- `tree_modeNumber_le`, `tree_growth_family`

Return Lean only.
```

### 036.06 — Disjoint modes and partial operations

```text
Part 036.06 of target 036.

SUPPLIED DEFINITIONS
<paste responses/036/036.00.lean>

SUPPLIED RESULTS
<paste the BEGIN..END block of responses/036/036.02.lean>

TASK
1. The disjoint mode number: least number of pairwise disjoint mode
   products covering W. Prove modeNumber ≤ disjoint number, and give a
   family where the ratio is unbounded, or the best bound you can.
2. Partial operations f : X × Y → Option Z, with none counted as
   failure. Show which results above carry over, and give an instance
   for any that fails.

FIXED NAMES
- `disjointModeNumber`, `modeNumber_le_disjoint`, `disjoint_gap_family`
- `partial_modeNumber` results with names of your choice

Return Lean only.
```

### 036.07 — Verified least-cover search

```text
Part 036.07 of target 036.

SUPPLIED DEFINITIONS
<paste responses/036/036.00.lean>

SUPPLIED RESULTS
<paste the BEGIN..END block of responses/036/036.03.lean>

TASK
An executable search over closed pairs that returns a least cover of W
on small finite types, and on stopping returns a lower bound
certificate (a fooling set, or an exhaustive refutation of covers of
size c − 1). Prove that the cover is a cover, that the certificate
proves the bound, and that the two meet. Run it on one W of size at
most 4 × 4.

FIXED NAMES
- `leastCover`, `leastCover_cover`, `leastCover_lower`

Return Lean only.
```
