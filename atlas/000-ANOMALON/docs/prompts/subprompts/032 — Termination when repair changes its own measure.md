# 032 — Termination when repair changes its own measure: subprompts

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

Assembled output: `032_termination_under_revision.lean`. Model: Fugu Max V2 Extra High.

| Part | Obligation | Needs |
|---|---|---|
| 032.00 | Shared definitions | none |
| 032.01 | Countermodels and degenerate cases | 00 |
| 032.02 | Union well founded iff closure covered by finitely many well founded relations | 00 |
| 032.03 | Constructive version | 00, 02 |
| 032.04 | Run length bound for bounded measures, with a lower bound family | 00, 02 |
| 032.05 | Two-level revision: exact interaction condition | 00, 01 |
| 032.06 | Converses: finite cover, single measure, countably many relations | 00, 02 |
| 032.07 | Finite C: rank function or cycle | 00 |

Waves: {00}, then {01, 02, 07}, then {03, 04, 05, 06}.

### 032.00 — Shared definitions

```text
Part 032.00 of target 032. Write the shared definitions only.

SETTING
A type C of configurations. Finitely many step relations, given as
R : Fin n → C → C → Prop, where R i a b means a step from a to b. Each
R i is well founded in the direction of progress: there is no infinite
sequence a₀, a₁, ... with R i aₖ aₖ₊₁ for all k. A run takes a step of
any R i at any time. Every run is finite when the union has no infinite
run.

FIXED NAMES
- `NoInfRun (S : C → C → Prop) : Prop` : no f : ℕ → C with
  S (f k) (f (k+1)) for all k
- `unionRel (R : Fin n → C → C → Prop) : C → C → Prop`
- `AllRunsFinite (R) : Prop := NoInfRun (unionRel R)`
- `CoversClosure (R) (T : Fin m → C → C → Prop) : Prop` :
  TransGen (unionRel R) a b → ∃ j, T j a b

ALSO PROVE
- `noInfRun_iff_wellFounded_flip` : NoInfRun S ↔ WellFounded (flip S),
  with its use of classical logic stated in a comment.

Return Lean only.
```

### 032.01 — Countermodels and degenerate cases

```text
Part 032.01 of target 032.

SUPPLIED DEFINITIONS
<paste responses/032/032.00.lean>

TASK
1. Two relations, each with NoInfRun, whose union has an infinite run.
2. A cover of the union (not of its transitive closure) by finitely many
   relations with NoInfRun, while the union has an infinite run.
3. A menu system: configurations are pairs (menu, state); for each
   fixed menu the state steps end; the menu-change steps alone end;
   the whole has an infinite run.
4. Degenerate cases: n = 0; C empty; a step that changes the menu and
   nothing else.

FIXED NAMES
- `two_wf_union_infinite`
- `union_cover_proves_nothing`
- `menu_system_infinite`
- `allRunsFinite_zero`, `allRunsFinite_of_isEmpty`, `menu_only_step`

Return Lean only.
```

### 032.02 — Termination iff a finite cover of the closure

```text
Part 032.02 of target 032.

SUPPLIED DEFINITIONS
<paste responses/032/032.00.lean>

TASK
Prove: AllRunsFinite R exactly when CoversClosure R T for some m and
some T : Fin m → C → C → Prop with NoInfRun (T j) for every j. The hard
direction needs Ramsey's theorem for pairs on ℕ with finitely many
colours; prove the form you need. State in one comment which steps use
classical logic or choice.

FIXED NAMES
- `infinite_ramsey_pairs` (the form you use)
- `allRunsFinite_iff_finite_cover`

Do not assume a lexicographic order or any global measure.

Return Lean only.
```

### 032.03 — Constructive version

```text
Part 032.03 of target 032.

SUPPLIED DEFINITIONS
<paste responses/032/032.00.lean>

SUPPLIED RESULTS
<paste the BEGIN..END block of responses/032/032.02.lean>

TASK
Give a constructive version of 032.02. Choose a notion of eventual
repetition (for example almost full relations, defined inductively),
state the theorem with the union terminating in the sense of
Acc / WellFounded, and prove it without Classical.choice if you can.
Show that your notion implies NoInfRun classically, and say where the
classical and constructive versions differ.

FIXED NAMES
- `AlmostFull` (or your notion)
- `wellFounded_union_of_almostFull_cover`
- `almostFull_cover_noInfRun`

End with `#print axioms` on the constructive theorem.

Return Lean only.
```

### 032.04 — Run length bound

```text
Part 032.04 of target 032.

SUPPLIED DEFINITIONS
<paste responses/032/032.00.lean>

SUPPLIED RESULTS
<paste the BEGIN..END block of responses/032/032.02.lean>

TASK
Suppose CoversClosure R T with m relations T j, each strictly
decreasing a measure μ j : C → Fin (k+1). Bound the length of every run
by an explicit function of m and k, and prove the bound. Give a family
of instances whose longest runs show the growth is needed, or improve
the bound until it matches.

FIXED NAMES
- `runBound (m k : ℕ) : ℕ`
- `run_length_le`
- `run_length_lower_family`

Return Lean only.
```

### 032.05 — Two-level revision

```text
Part 032.05 of target 032.

SUPPLIED DEFINITIONS
<paste responses/032/032.00.lean>

SUPPLIED RESULTS
<paste the BEGIN..END block of responses/032/032.01.lean>

TASK
Configurations are pairs (m, s) of a menu and a state. State steps keep
m; menu steps change m and may change s. For each fixed m the state
steps end; the menu steps alone, projected to menus, end. Find a
condition on how the two kinds of steps interact that is necessary and
sufficient for all runs to end, and prove both directions. The
countermodel of 032.01 must fail your condition.

FIXED NAMES
- `Interaction (stateStep menuStep) : Prop`
- `allRunsFinite_iff_interaction`

Do not assume a lexicographic order.

Return Lean only.
```

### 032.06 — Converses and countably many relations

```text
Part 032.06 of target 032.

SUPPLIED DEFINITIONS
<paste responses/032/032.00.lean>

SUPPLIED RESULTS
<paste the BEGIN..END block of responses/032/032.02.lean>

TASK
1. From AllRunsFinite R, give a finite cover of the closure explicitly.
2. If the union is finitely branching, give a measure C → ℕ that every
   step decreases. Give a terminating infinitely branching system with
   no such measure.
3. Replace Fin n by ℕ (countably many relations). Show that 032.02
   fails as stated, and state and prove what must be added.

FIXED NAMES
- `finite_cover_of_allRunsFinite`
- `nat_measure_of_finitely_branching`
- `no_nat_measure_infinitely_branching`
- `countable_cover_fails`, `countable_cover_with` (your added condition)

Return Lean only.
```

### 032.07 — Finite C: rank or cycle

```text
Part 032.07 of target 032.

SUPPLIED DEFINITIONS
<paste responses/032/032.00.lean>

TASK
C a Fintype with DecidableEq, each R i decidable. Write an executable
procedure that returns either a rank function r : C → ℕ that every step
of the union strictly decreases, or a cycle a₀ → a₁ → ... → a₀ of the
union. Prove both outcomes correct, and prove that on finite C
AllRunsFinite R holds exactly when the first outcome occurs. Run it on
one terminating and one cycling example.

FIXED NAMES
- `rankOrCycle`, `rankOrCycle_rank_spec`, `rankOrCycle_cycle_spec`
- `allRunsFinite_iff_rank`

Return Lean only.
```
