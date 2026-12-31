# 030 — Alternation depth of goals and layered obstructions: subprompts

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

Assembled output: `030_alternation_depth_of_goals.lean`. Model: Fugu Max V2 Max unless a part says otherwise.

| Part | Obligation | Needs |
|---|---|---|
| 030.00 | Shared definitions | none |
| 030.01 | Depth is bounded; degenerate cases | 00 |
| 030.02 | Normal form: depth ≤ k iff alternating difference of k+1 upward closed goals | 00 |
| 030.03 | Canonical layers and their uniqueness or leastness | 00, 02 |
| 030.04 | Minimal obstructions per layer and the alternating hitting condition | 00, 02, 03 |
| 030.05 | Do minimal hitting sets twice return the canonical layers? | 00, 03, 04 |
| 030.06 | Losses along a growing sequence; depth of the negation; goals of each depth | 00, 01 |
| 030.07 | Posets with finite chains, and what fails with infinite chains | 00, 02 |
| 030.08 | Computation: depth, canonical layers, least-cost satisfying set | 00, 02, 03 |

Waves: {00}, then {01, 02}, then {03, 06, 07}, then {04, 08}, then 05.

### 030.00 — Shared definitions

```text
Part 030.00 of target 030. Write the shared definitions only.

SETTING
A finite type U with DecidableEq. A goal F : Finset U → Prop with
DecidablePred F and no monotonicity assumed. An alternating chain of
length k for F is S₀ ⊂ S₁ ⊂ ... ⊂ S_k (strict inclusions) with F S₀
true, F S₁ false, F S₂ true, and so on. The depth of F is the largest
such k. A goal that never holds has depth ⊥ (use WithBot ℕ, or a
separate constructor; say which in one comment).

FIXED NAMES
- `AltChain (F) (k : ℕ) : Prop` : an alternating chain of length k
  exists
- `depth (F) : WithBot ℕ`
- `IsUpGoal (G : Finset U → Prop) : Prop` : upward closed
- `altDiff : List (Finset U → Prop) → Finset U → Prop` with
  altDiff [] = ⊥ and altDiff (G :: Gs) S = G S ∧ ¬ altDiff Gs S
- `IsDecreasing : List (Finset U → Prop) → Prop` : each goal implies
  the one before it

ALSO PROVE
- `altChain_mono : AltChain F (k+1) → AltChain F k`
- `depth_eq_bot_iff : depth F = ⊥ ↔ ∀ S, ¬ F S`

Do not define depth through altDiff.

Return Lean only.
```

### 030.01 — Depth is bounded; degenerate cases

```text
Part 030.01 of target 030.

SUPPLIED DEFINITIONS
<paste responses/030/030.00.lean>

TASK
1. depth F ≤ Fintype.card U, and the sup defining depth is attained.
2. Degenerate cases with exact depth: U empty; F constant true;
   F constant false; F true only at ∅; F true only at Finset.univ.
3. depth F ≤ 0 exactly when F is upward closed and not empty, and
   depth F = ⊥ exactly when F never holds.

FIXED NAMES
- `depth_le_card`, `depth_attained`
- `depth_of_isEmpty`, `depth_const_true`, `depth_const_false`,
  `depth_only_empty`, `depth_only_univ`
- `depth_le_zero_iff`

Return Lean only.
```

### 030.02 — Normal form

```text
Part 030.02 of target 030.

SUPPLIED DEFINITIONS
<paste responses/030/030.00.lean>

TASK
Prove: depth F ≤ k (for k : ℕ) exactly when F = altDiff Gs for a
decreasing list Gs of k + 1 upward closed goals. State the length
precisely, and adjust it if k + 1 is wrong; the adjusted statement must
be an equivalence.

FIXED NAMES
- `depth_le_iff_altDiff`

Do not treat only k ≤ 2.

Return Lean only.
```

### 030.03 — Canonical layers

```text
Part 030.03 of target 030.

SUPPLIED DEFINITIONS
<paste responses/030/030.00.lean>

SUPPLIED RESULTS
<paste the BEGIN..END block of responses/030/030.02.lean>

TASK
1. Define canonical layers canLayers F : List (Finset U → Prop) from F
   alone (for example: layer j holds at S when some alternating chain
   ending at a subset of S has length at least j). Prove that they are
   upward closed, decreasing, of the length given in 030.02, and that
   altDiff (canLayers F) = F.
2. State and prove the exact sense in which they are least or unique
   (for example: every decreasing upward closed representation of the
   same length has layer j ⊇ canonical layer j).
3. Countermodel: two different decreasing lists of upward closed goals
   with the same altDiff.

FIXED NAMES
- `canLayers`, `canLayers_isUp`, `canLayers_decreasing`,
  `canLayers_length`, `altDiff_canLayers`
- `canLayers_least` (or `canLayers_unique` if you prove uniqueness)
- `altDiff_not_injective`

Return Lean only.
```

### 030.04 — Obstructions per layer

```text
Part 030.04 of target 030.

SUPPLIED DEFINITIONS
<paste responses/030/030.00.lean>

SUPPLIED RESULTS
<paste the BEGIN..END blocks of responses/030/030.02.lean and 030.03.lean>

TASK
For an upward closed goal G, an obstruction is a set O such that every
S satisfying G meets O; G is determined by its minimal obstructions
(the depth-one case: S satisfies G exactly when S meets every minimal
obstruction). For each canonical layer define its minimal obstructions
and prove: S satisfies F exactly when a stated alternating hitting
condition on the layers holds (for example: the least j such that S
misses some minimal obstruction of layer j is odd). For depth 0 the
statement must reduce to the hitting-set theorem.

FIXED NAMES
- `layerObstructions (F) (j : ℕ) : Finset (Finset U)`
- `upGoal_iff_hits_minimal` (the depth-one theorem, proved here)
- `goal_iff_alternating_hitting`

Return Lean only.
```

### 030.05 — Double minimal hitting sets

```text
Part 030.05 of target 030.

SUPPLIED DEFINITIONS
<paste responses/030/030.00.lean>

SUPPLIED RESULTS
<paste the BEGIN..END blocks of responses/030/030.03.lean and 030.04.lean>

TASK
Let mhs 𝒜 be the family of minimal hitting sets of a family 𝒜 of
finite sets.
1. For one upward closed goal, mhs applied twice to its minimal
   elements returns them. Prove it.
2. Decide: for every F and every j, does mhs applied to the minimal
   obstructions of layer j (030.04) return the minimal elements of
   canonical layer j? And does the procedure that starts from the
   minimal satisfying sets of F and builds each next layer by mhs
   twice from data of the previous layer return the canonical layers?
   State that procedure exactly before deciding.
Prove the positive answers, or give the smallest counterexample you
can with its exact layers and prove the strongest corrected statement.

FIXED NAMES
- `mhs`, `mhs_mhs` (the classical involution on antichains)
- `double_mhs_layers` or `double_mhs_layers_false`

Return Lean only.
```

### 030.06 — Losses, negation, goals of each depth

```text
Part 030.06 of target 030.

SUPPLIED DEFINITIONS
<paste responses/030/030.00.lean>

SUPPLIED RESULTS
<paste the BEGIN..END block of responses/030/030.01.lean>

TASK
1. A loss along S₀ ⊆ S₁ ⊆ ... is an index i with F Sᵢ and ¬ F Sᵢ₊₁.
   Give the largest number of losses over all growing sequences as an
   exact function of depth F, and prove it.
2. Compare depth F and depth (¬ F): prove the exact relation (they can
   differ by one), with instances for each case that occurs.
3. For each k ≤ Fintype.card U a goal of depth exactly k.

FIXED NAMES
- `max_losses_eq`
- `depth_not_relation`
- `exists_goal_of_depth`

Return Lean only.
```

### 030.07 — Posets with finite chains

```text
Part 030.07 of target 030.

SUPPLIED DEFINITIONS
<paste responses/030/030.00.lean>

SUPPLIED RESULTS
<paste the BEGIN..END block of responses/030/030.02.lean>

TASK
Replace Finset U by a partial order P in which every chain is finite
(state the hypothesis you use, for example well-foundedness both ways
plus finite chains). Define depth and altDiff there and prove the
normal form of 030.02. Then give a poset with an infinite chain and a
goal of finite alternation along every chain where the normal form
fails, and prove the failure.

FIXED NAMES
- `PDepth`, `pDepth_le_iff_altDiff`
- `normal_form_fails_infinite_chain`

Return Lean only.
```

### 030.08 — Computation

```text
Part 030.08 of target 030.

SUPPLIED DEFINITIONS
<paste responses/030/030.00.lean>

SUPPLIED RESULTS
<paste the BEGIN..END blocks of responses/030/030.02.lean and 030.03.lean>

TASK
From a decidable F on a Fintype U, compute (1) depth F, (2) the
canonical layers as lists of minimal sets, (3) a set S with F S of
least cost for costs c : U → ℕ, or the answer that none exists. Prove
each correct and terminating. Make no running time claim. Run each on
one example with |U| = 3 by `decide` or `#eval`.

FIXED NAMES
- `computeDepth`, `computeDepth_eq`
- `computeLayers`, `computeLayers_eq`
- `cheapestSat`, `cheapestSat_spec`

Return Lean only.
```
