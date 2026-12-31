# 043 — Distance from a table to a common account: subprompts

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

Assembled output: `043_distance_to_a_common_account.lean`. Model: Fugu Max V2 Max.

| Part | Obligation | Needs |
|---|---|---|
| 043.00 | Shared definitions: tables, accounts, distance | none |
| 043.01 | Degenerate cases: no edges, trees, deterministic tables | 00 |
| 043.02 | Balanced cycles: exact formula and a nearest account | 00 |
| 043.03 | Unbalanced cycles: exact formula or matching bounds | 00, 02 |
| 043.04 | Zero on every cycle implies zero? Complete-graph countermodel | 00, 01 |
| 043.05 | A graph class where the distance is the largest cycle distance; excluded minor | 00, 02, 04 |
| 043.06 | Do cycle distances determine the table up to sign? Inconsistent-table countermodel | 00, 02 |
| 043.07 | Cycles with m-valued variables | 00, 02 |
| 043.08 | Executable distance, nearest account and certifying functional on a cycle | 00, 02, 03 |

Waves: {00}, then {01, 02}, then {03, 04, 06, 07}, then {05, 08}.

### 043.00 — Shared definitions

```text
Part 043.00 of target 043. Write the shared definitions only.

SETTING
A finite simple graph on a vertex type V (Fintype, DecidableEq), each
vertex a variable with values in {-1, 1} (use Bool or a two-element
type; say which). A table gives each edge {i, j} a rational
probability distribution P_ij on the four values of (i, j). It is
consistent when P_ij and P_ik give the same distribution of i. An
account is a rational probability distribution on all assignments
V → {-1, 1}; its table is the family of its edge marginals. The
distance between two tables is the largest total variation distance
over edges. A table is balanced when each variable takes each value
with probability 1/2. Use ℚ throughout.

FIXED NAMES
- `Table (G)`, `Table.Consistent`, `Table.Balanced`
- `Account (V)`, `Account.table`
- `tv (p q) : ℚ`, `dist (G) (P Q : Table G) : ℚ`
- `distToAccounts (G) (P) : ℚ` : the least distance to an account's
  table. Show it is attained (a finite linear program); if you defer
  the proof, define it as an infimum and prove attainment in 043.01.

ALSO PROVE
- `dist_nonneg`, `dist_comm`, `dist_triangle`.

Return Lean only.
```

### 043.01 — Degenerate cases

```text
Part 043.01 of target 043.

SUPPLIED DEFINITIONS
<paste responses/043/043.00.lean>

TASK
1. Attainment of distToAccounts, if 043.00 deferred it.
2. Exact verdicts: a graph with no edges; a tree (every consistent table
   is an account's table); deterministic tables (each P_ij a point
   mass), with the exact distance in terms of the sign pattern.

FIXED NAMES
- `distToAccounts_attained` (if needed)
- `distToAccounts_no_edges`, `distToAccounts_tree`,
  `distToAccounts_deterministic`

Return Lean only.
```

### 043.02 — Balanced cycles

```text
Part 043.02 of target 043.

SUPPLIED DEFINITIONS
<paste responses/043/043.00.lean>

TASK
For the cycle with n ≥ 3 edges and balanced consistent tables (each
edge given by its correlation c_e ∈ [-1, 1]), give an exact formula
for distToAccounts in terms of the correlations, with an explicit
nearest account. Prove the formula for every n, not only n = 4.

FIXED NAMES
- `cycleBalancedDist (n) (c : Fin n → ℚ) : ℚ`
- `distToAccounts_cycle_balanced`, `nearestAccount_cycle_balanced`

Return Lean only.
```

### 043.03 — Unbalanced cycles

```text
Part 043.03 of target 043.

SUPPLIED DEFINITIONS
<paste responses/043/043.00.lean>

SUPPLIED RESULTS
<paste the BEGIN..END block of responses/043/043.02.lean>

TASK
For the cycle and consistent tables that need not be balanced, give an
exact formula for distToAccounts, or a lower and an upper bound that
match on a stated class. A lower bound without an account attaining it
is not an exact value.

FIXED NAMES
- `cycleDistLower`, `cycleDistUpper`
- `cycleDistLower_le`, `le_cycleDistUpper`, `cycleDist_eq_of`

Return Lean only.
```

### 043.04 — Cycle conditions on general graphs

```text
Part 043.04 of target 043.

SUPPLIED DEFINITIONS
<paste responses/043/043.00.lean>

SUPPLIED RESULTS
<paste the BEGIN..END block of responses/043/043.01.lean>

TASK
1. Decide whether, for every graph, distToAccounts is zero whenever the
   restriction of the table to each cycle has distance zero. Prove it or
   give a counterexample with the fewest vertices you can, with proof
   that fewer do not suffice if you claim it.
2. A balanced table on a complete graph for which every cycle has
   distance zero and the whole distance is positive, or a proof that
   none exists.

FIXED NAMES
- `zero_of_cycles_zero` or `zero_of_cycles_zero_false`
- `complete_graph_cycles_zero_positive` or `..._none`

Return Lean only.
```

### 043.05 — Graph classes and an excluded minor

```text
Part 043.05 of target 043.

SUPPLIED DEFINITIONS
<paste responses/043/043.00.lean>

SUPPLIED RESULTS
<paste the BEGIN..END blocks of responses/043/043.02.lean and 043.04.lean>

TASK
Find a class of graphs, larger than cycles and trees, on which
distToAccounts equals the largest distance over its cycles, and prove
it. Name a minor H and decide whether the equality holds for all graphs
without an H minor; prove it or give a graph without that minor where
it fails.

FIXED NAMES
- `GoodClass (G) : Prop`, `dist_eq_max_cycles_of_goodClass`
- `excluded_minor_result` (your statement)

Return Lean only.
```

### 043.06 — Converse and an inconsistent-table countermodel

```text
Part 043.06 of target 043.

SUPPLIED DEFINITIONS
<paste responses/043/043.00.lean>

SUPPLIED RESULTS
<paste the BEGIN..END block of responses/043/043.02.lean>

TASK
1. Decide whether the distances on all cycles determine a consistent
   table up to changing the sign of variables. Prove or refute.
2. A table that is not consistent, satisfies every cycle condition you
   used in 043.02, and lies at positive distance from every account.

FIXED NAMES
- `cycle_distances_determine` or `cycle_distances_determine_false`
- `inconsistent_cycle_ok_positive`

Return Lean only.
```

### 043.07 — m-valued variables on a cycle

```text
Part 043.07 of target 043.

SUPPLIED DEFINITIONS
<paste responses/043/043.00.lean>

SUPPLIED RESULTS
<paste the BEGIN..END block of responses/043/043.02.lean>

TASK
For the cycle only, let each variable take m values (Fin m). Generalize
the definitions locally and give the exact distance for balanced
tables, or matching bounds, with a nearest account where you claim an
exact value.

FIXED NAMES
- `cycleDistM`, `distToAccountsM_cycle`

Return Lean only.
```

### 043.08 — Executable cycle distance

```text
Part 043.08 of target 043.

SUPPLIED DEFINITIONS
<paste responses/043/043.00.lean>

SUPPLIED RESULTS
<paste the BEGIN..END blocks of responses/043/043.02.lean and 043.03.lean>

TASK
For a cycle given by a list of rational edge tables, an executable
function returning the distance, a nearest account, and a linear
functional certifying the lower bound (its value on every account
table is at most a constant that the given table exceeds by the
distance). Prove all three outputs correct and run it on n = 3 and
n = 5.

FIXED NAMES
- `cycleSolve`, `cycleSolve_dist`, `cycleSolve_account`,
  `cycleSolve_functional`

Return Lean only.
```
