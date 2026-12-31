# 033 — How many pieces must agree before all do: subprompts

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

Assembled output: `033_consistency_order_of_a_hypergraph.lean`. Model: Fugu Max V2 Extra High. Second, separate attempt at 03 and 05 with Fugu Ultra V2, sent without the first result.

| Part | Obligation | Needs |
|---|---|---|
| 033.00 | Shared definitions | none |
| 033.01 | κ exists and is at most the number of edges; degenerate cases | 00 |
| 033.02 | κ ≤ 2 iff acyclic by ear removal | 00 |
| 033.03 | κ of cycles and of all (n−1)-subsets; every n−1 consistent, all n not | 00, 01 |
| 033.04 | κ under vertex deletion, removal of a contained edge, gluing along an edge | 00, 01 |
| 033.05 | Formula or matching bounds for every H | 00, 01, 02, 03, 04 |
| 033.06 | Converses: two-element domain; same edge intersection graph, different κ | 00, 03 |
| 033.07 | Row-extension consistency and its order | 00, 01 |
| 033.08 | Verified bounds with a witness family for small H | 00, 05 |

Waves: {00}, then {01, 02}, then {03, 04, 07}, then {05, 06}, then 08.

### 033.00 — Shared definitions

```text
Part 033.00 of target 033. Write the shared definitions only.

SETTING
A finite hypergraph H: a vertex type V with Fintype and DecidableEq and
a list of edges E : List (Finset V) (repeats allowed). A domain is a
type D with Fintype and DecidableEq. A family gives each edge index
e : Fin E.length a relation R e : Finset (functions from the vertices
of edge e to D), nonempty. A group of edges G is consistent when some
relation on the union of the edges of G projects onto R e for every
e ∈ G (projection onto, not just into). A family is k-consistent when
every group of at most k edges is consistent. κ(H) is the least k such
that for every domain D every k-consistent family over D is consistent
as a whole.

Choose a representation of "functions on an edge" that makes
projection easy (for example V → Option D, or subtypes); say which in
one comment.

FIXED NAMES
- `Family (E) (D)`, with a field or hypothesis for nonemptiness
- `restrict` (projection of a function to a smaller vertex set)
- `GroupConsistent (F) (G : Finset (Fin E.length)) : Prop`
- `KConsistent (F) (k : ℕ) : Prop`
- `OrderAtMost (E) (k : ℕ) : Prop` : every k-consistent family over
  every finite domain is consistent as a whole. Quantify over domains
  as `Fin d` for d : ℕ, to stay in one universe; say so in a comment.
- `kappa (E) : ℕ` defined as the least k with OrderAtMost E k, once
  existence is known; if you cannot define it before 033.01, define
  OrderAtMost only and leave kappa to 033.01.

Return Lean only.
```

### 033.01 — Existence and degenerate cases

```text
Part 033.01 of target 033.

SUPPLIED DEFINITIONS
<paste responses/033/033.00.lean>

TASK
1. OrderAtMost E E.length, so κ exists and κ ≤ number of edges.
2. OrderAtMost is monotone in k.
3. Degenerate cases with exact κ: no edges; an empty edge; repeated
   edges (κ is unchanged by deleting a repeat); disconnected H (κ is
   the maximum over components). Say how the statements change if empty
   relations are allowed.

FIXED NAMES
- `orderAtMost_length`, `orderAtMost_mono`, `kappa_le_length`
  (define `kappa` here if 033.00 did not)
- `kappa_nil`, `kappa_empty_edge`, `kappa_dedup`, `kappa_disjoint_union`

Return Lean only.
```

### 033.02 — κ ≤ 2 iff acyclic

```text
Part 033.02 of target 033.

SUPPLIED DEFINITIONS
<paste responses/033/033.00.lean>

TASK
Define acyclicity by ear removal: repeatedly delete a vertex that lies
in only one edge, or an edge contained in another edge; H is acyclic
when this ends with no edges, or with edges all empty (state exactly).
Prove OrderAtMost E 2 exactly when E is acyclic. Both directions: the
non-acyclic direction needs, for each non-acyclic H, a pairwise
consistent family that is not consistent.

FIXED NAMES
- `EarStep`, `Acyclic (E) : Prop`
- `orderAtMost_two_iff_acyclic`

Do not assume running intersection. Do not restrict to graphs.

Return Lean only.
```

### 033.03 — Cycles and all (n−1)-subsets

```text
Part 033.03 of target 033. Model: Fugu Max V2 Extra High, then Fugu Ultra V2.

SUPPLIED DEFINITIONS
<paste responses/033/033.00.lean>

SUPPLIED RESULTS
<paste the BEGIN..END block of responses/033/033.01.lean>

TASK
1. The exact κ of the cycle with n edges, n ≥ 3 (vertices Fin n, edges
   {i, i+1 mod n}).
2. The exact κ of the hypergraph of all (n−1)-element subsets of Fin n.
3. For each n ≥ 3 a family in which every n − 1 pieces are consistent
   and all n are not. Give the domain size you use.

FIXED NAMES
- `kappa_cycle`, `kappa_codim_one`
- `n_minus_one_consistent_not_consistent`

Return Lean only.
```

### 033.04 — Operations on H

```text
Part 033.04 of target 033.

SUPPLIED DEFINITIONS
<paste responses/033/033.00.lean>

SUPPLIED RESULTS
<paste the BEGIN..END block of responses/033/033.01.lean>

TASK
Prove the exact behaviour of κ, as an inequality or equality, with an
instance showing each inequality can be strict:
1. deleting a vertex from every edge;
2. removing an edge contained in another edge;
3. gluing two hypergraphs along one common edge.

FIXED NAMES
- `kappa_delete_vertex`, `kappa_remove_contained_edge`,
  `kappa_glue_edge`, with `_strict` instances where they apply

Return Lean only.
```

### 033.05 — Formula or matching bounds

```text
Part 033.05 of target 033. Model: Fugu Max V2 Extra High, then Fugu Ultra V2.

SUPPLIED DEFINITIONS
<paste responses/033/033.00.lean>

SUPPLIED RESULTS
<paste the BEGIN..END blocks of responses/033/033.01.lean, 033.02.lean,
033.03.lean and 033.04.lean>

TASK
Give a formula for κ(H) from the combinatorics of H, or a lower bound
L(H) and an upper bound U(H), both defined combinatorially (no
quantification over domains or families), with κ(H) between them and
L = U on every class you can identify (including acyclic H, cycles and
the codimension-one hypergraph). Prove each bound.

FIXED NAMES
- `kappaLower (E) : ℕ`, `kappaUpper (E) : ℕ`
- `kappaLower_le_kappa`, `kappa_le_kappaUpper`
- `kappa_eq_of_<class>` for each class where they meet

Return Lean only.
```

### 033.06 — Converses

```text
Part 033.06 of target 033.

SUPPLIED DEFINITIONS
<paste responses/033/033.00.lean>

SUPPLIED RESULTS
<paste the BEGIN..END block of responses/033/033.03.lean>

TASK
1. Decide: if κ(H) = k ≥ 1, is there a family over a two-element domain
   that is (k−1)-consistent and not consistent? If not, give H where a
   larger domain is needed and the least domain size for it.
2. Two hypergraphs with the same edge intersection graph (edges as
   nodes, adjacent when they meet) and different κ, or a proof that κ
   depends only on that graph.

FIXED NAMES
- `two_valued_witness` or `two_valued_witness_false`
- `same_intersection_graph_diff_kappa` or `kappa_of_intersection_graph`

Return Lean only.
```

### 033.07 — Row-extension consistency

```text
Part 033.07 of target 033.

SUPPLIED DEFINITIONS
<paste responses/033/033.00.lean>

SUPPLIED RESULTS
<paste the BEGIN..END block of responses/033/033.01.lean>

TASK
Replace "projects onto R e" by "for each e and each row of R e, some
function on the union restricts into every R e of the group and
extends that row". Define the resulting order κ'(H). Prove the
inequality between κ and κ' that holds in general, and give an H where
they differ, or prove they are equal.

FIXED NAMES
- `RowConsistent`, `kappa'`
- `kappa_kappa'_relation`
- `kappa_ne_kappa'` or `kappa_eq_kappa'`

Return Lean only.
```

### 033.08 — Verified bounds for small H

```text
Part 033.08 of target 033.

SUPPLIED DEFINITIONS
<paste responses/033/033.00.lean>

SUPPLIED RESULTS
<paste the BEGIN..END block of responses/033/033.05.lean>

TASK
An executable procedure that, for H given as a list of lists over Fin v,
computes kappaLower and kappaUpper and returns an explicit family that
is (kappaLower − 1)-consistent and not consistent. Prove the outputs
correct and run it on the 4-cycle and on one acyclic H.

FIXED NAMES
- `computeBounds`, `computeBounds_spec`, `witnessFamily_spec`

Return Lean only.
```
