# 039 — Learning the weakest sound law from refutations: subprompts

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

Assembled output: `039_learning_laws_from_refutations.lean`. Model: Fugu Max V2 Extra High. Second, separate attempt at 02, 03 and 04 with Fugu Ultra V2, sent without the first result.

| Part | Obligation | Needs |
|---|---|---|
| 039.00 | Shared definitions: laws, texts of refutations, learners | none |
| 039.01 | Degenerate cases; weakest sound law is necessary and not sufficient | 00 |
| 039.02 | Exact condition by finite sets of refuting cases, arbitrary learners | 00, 01 |
| 039.03 | Computable learners: the extra condition | 00, 02 |
| 039.04 | Finitely many unrefuted laws gives a learner; mind-change bound | 00, 02 |
| 039.05 | Learners that may ask membership questions | 00, 02 |
| 039.06 | Conservative learners and the implication order | 00, 02 |
| 039.07 | Learning a sound law within ε of the best loss | 00, 02 |
| 039.08 | Finite X: executable learner, mind-change bound, matching lower bound | 00, 04 |

Waves: {00}, then 01, then 02, then {03, 04, 05, 06, 07}, then 08.

### 039.00 — Shared definitions

```text
Part 039.00 of target 039. Write the shared definitions only.

SETTING
A countable type X of cases (use Encodable X, or X = ℕ with a comment
on why that loses nothing). A list of laws φ : ℕ → X → Prop, each
decidable. An unknown target T : Set X. φ i is sound for T when every
case satisfying φ i is in T. A text for T lists exactly the cases outside
T, in any order, with pauses allowed: a function ℕ → Option X whose
values other than none are exactly the elements of Tᶜ. A learner maps
each finite initial segment of a text to an index. It succeeds on T
when for every text for T its index is eventually constant and names a
sound law that every sound law for T implies (a weakest sound law).
It succeeds on a class 𝒯 when it succeeds on every T ∈ 𝒯.

FIXED NAMES
- `Sound (φ) (T) (i : ℕ) : Prop`
- `Weakest (φ) (T) (i : ℕ) : Prop` : sound, and every sound law
  implies it
- `IsText (T) (t : ℕ → Option X) : Prop`
- `Learner := List (Option X) → ℕ`
- `Converges (L) (t) (i) : Prop`
- `SucceedsOn (φ) (L) (T)`, `Learns (φ) (𝒯 : Set (Set X)) : Prop`

ALSO PROVE
- `exists_text` : every T has a text (T = univ included).

Return Lean only.
```

### 039.01 — Degenerate cases; necessity and insufficiency

```text
Part 039.01 of target 039.

SUPPLIED DEFINITIONS
<paste responses/039/039.00.lean>

TASK
1. Learns φ 𝒯 implies every T ∈ 𝒯 has a weakest sound law in the list.
2. A list φ and class 𝒯 where every target has a weakest sound law in
   the list and no learner succeeds. Prove the impossibility.
3. Degenerate cases with verdicts: T = X; T empty; a list with one law;
   two indices for one law; X finite.

FIXED NAMES
- `weakest_of_learns`
- `weakest_not_sufficient`
- `learns_univ`, `learns_empty`, `learns_single_law`,
  `learns_duplicate_index`, `learns_finite_X`

Return Lean only.
```

### 039.02 — Exact condition for arbitrary learners

```text
Part 039.02 of target 039. Model: Fugu Max V2 Extra High, then Fugu Ultra V2.

SUPPLIED DEFINITIONS
<paste responses/039/039.00.lean>

SUPPLIED RESULTS
<paste the BEGIN..END block of responses/039/039.01.lean>

TASK
Give a necessary and sufficient condition for Learns φ 𝒯, for learners
that are arbitrary functions, in terms of finite sets of refuting cases
(in the spirit of tell-tale sets: for each T a finite set D ⊆ Tᶜ such
that ...). Prove both directions. The condition must not mention
learners or texts.

FIXED NAMES
- `TellTale (φ) (𝒯) : Prop`
- `learns_iff_tellTale`

Return Lean only.
```

### 039.03 — Computable learners

```text
Part 039.03 of target 039. Model: Fugu Max V2 Extra High, then Fugu Ultra V2.

SUPPLIED DEFINITIONS
<paste responses/039/039.00.lean>

SUPPLIED RESULTS
<paste the BEGIN..END block of responses/039/039.02.lean>

TASK
Restrict to learners that are computable (use Mathlib's `Computable`
or `Nat.Partrec.Code`; name the class exactly). State the extra
condition on φ and 𝒯 (for example that the tell-tale sets are
uniformly enumerable from indices) and prove that, with it, the
condition of 039.02 gives a computable learner, and that without it
some φ, 𝒯 satisfy 039.02 and have no computable learner.

FIXED NAMES
- `ComputableLearns`, `computableLearns_of`, `extra_condition_needed`

Return Lean only.
```

### 039.04 — Finitely many unrefuted laws

```text
Part 039.04 of target 039. Model: Fugu Max V2 Extra High, then Fugu Ultra V2.

SUPPLIED DEFINITIONS
<paste responses/039/039.00.lean>

SUPPLIED RESULTS
<paste the BEGIN..END block of responses/039/039.02.lean>

TASK
Assume: for every finite set D ⊆ X, only finitely many laws are
refuted by no case of D (a law is refuted by d when φ d holds). Prove a
learner exists for the class of all T that have a weakest sound law in
the list. Bound the number of changes of mind in terms of the order of
the laws by implication (for example the length of the longest chain of
strict implications among unrefuted laws), and show the bound is
attained.

FIXED NAMES
- `learns_of_finitely_unrefuted`
- `mindChanges`, `mindChanges_le`, `mindChanges_attained`

Return Lean only.
```

### 039.05 — Membership questions

```text
Part 039.05 of target 039.

SUPPLIED DEFINITIONS
<paste responses/039/039.00.lean>

SUPPLIED RESULTS
<paste the BEGIN..END block of responses/039/039.02.lean>

TASK
Let the learner also ask "is x in T?" and receive the true answer.
Define success in this setting. Give the matching characterization, or
the strongest result you can, and a class learnable with questions and
not from refutations alone.

FIXED NAMES
- `QueryLearner`, `QueryLearns`
- `queryLearns_iff` (or your strongest result)
- `query_not_refutation`

Return Lean only.
```

### 039.06 — Conservative learners

```text
Part 039.06 of target 039.

SUPPLIED DEFINITIONS
<paste responses/039/039.00.lean>

SUPPLIED RESULTS
<paste the BEGIN..END block of responses/039/039.02.lean>

TASK
A learner is conservative when it changes its index only when the
current law is refuted by the text so far. If a conservative learner
succeeds on 𝒯, what follows about the order of the laws by implication
on 𝒯? State the property and prove it, and show it does not follow for
arbitrary learners.

FIXED NAMES
- `Conservative`, `order_of_conservative`, `order_not_of_learns`

Return Lean only.
```

### 039.07 — Learning within ε

```text
Part 039.07 of target 039.

SUPPLIED DEFINITIONS
<paste responses/039/039.00.lean>

SUPPLIED RESULTS
<paste the BEGIN..END block of responses/039/039.02.lean>

TASK
Give each case a bounded cost (a finitely supported or summable weight
in ℚ≥0) and define the loss of a sound law as the weight of T not
covered by it. The learner must converge to a sound law whose loss is
within ε of the least loss over sound laws. Give the condition for
learnability in this sense and compare it with 039.02, with an instance
where the two differ.

FIXED NAMES
- `EpsLearns`, `epsLearns_iff`, `epsLearns_not_learns`

Return Lean only.
```

### 039.08 — Finite X

```text
Part 039.08 of target 039.

SUPPLIED DEFINITIONS
<paste responses/039/039.00.lean>

SUPPLIED RESULTS
<paste the BEGIN..END block of responses/039/039.04.lean>

TASK
For X a Fintype and a finite list of laws, an executable learner with
a proved bound on changes of mind, and one family of instances on which
every learner makes at least that many changes. Run it on one example.

FIXED NAMES
- `finiteLearner`, `finiteLearner_succeeds`, `finiteLearner_mind_le`
- `mind_lower_family`

Return Lean only.
```
