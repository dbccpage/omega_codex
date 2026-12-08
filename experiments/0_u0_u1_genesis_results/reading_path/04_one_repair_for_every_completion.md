# 04 · One repair for every completion (`C^0` -> `C^1`+ Cochain Lift, `DualWitnessCertificate` & Failed Routes)

<!-- markdownlint-configure-file { "MD013": false } -->

Three teams give you lists of acceptable edits. All send the same report, "minimum cost 1." They all price edits $a,b,c$ at 1. Cover the last row, agree with the first two teams, then uncover it.

| Completion | Feasible minimum edits |
| --- | --- |
| $x$ | $a,b$ |
| $y$ | $b,c$ |
| $z$ | $a,c$ |

Every pair can agree. The first two agree on $b$, the last two on $c$, and the first and last on $a$. The three together cannot.

## Transition 4: From `C^0` Anchoring to `C^1`+ Cochain Repair (`engine_cochains`, `DER-338`, `DualWitnessCertificate`)

| Transition Field | Specification |
| --- | --- |
| **Old report** | (1) Shared minimum-cost scalar `"minimum cost 1"` across completions $(x, y, z)$ or across the hidden-chord square (`DER-338`); or (2) `C^0` vertex potential `f` alone (or closure-only check `Gamma2Functional::checked_face = 0`). |
| **Failed demand** | Select one optimal edit valid across every completion sharing the report, or certify exact repair (`c = d0 f`) vs. minimal irreducible defect (`Phi_1([c]) > 0`) on a finite 2-complex. |
| **Counterexample exposing failure** | (1) **Three-team fixture:** pairwise intersections are $\{b\}, \{c\}, \{a\}$, while the triple intersection $\{a,b\}\cap\{b,c\}\cap\{a,c\}$ is empty; (2) **`DER-338` hidden-chord square:** chord `0` and chord `1` share outer labels and minimum cost `1`, yet require disjoint edits (`e01` vs `e32`, `no_common_edit`); (3) **Running pair `(x, y)` (Stage 4, WDP):** `[0, 0, 0]` and `[1, 1, 1]` share closure `0` (`d1 * d0 = 0`) and `edges = [0, 0, 0]`, while `verify_cochain` on `Task { derivative: [0, 0], value_at_zero: 0 }` passes `x` (`anchor = 0`) and rejects `y` (`anchor = 1`); meanwhile, on an obstructed triangle `c = (1, 1, 1)`, `c` is outside `im(d0)` so `solve_potential` fails with `rank(d0) < rank([d0 | c])`. |
| **Proposed change (`Terms`)** | Start at `C^0` (`FiniteComplex` vertex values / `anchor`); **lift to `C^1`+ only on exhibited obstruction** (`c not in im(d0)` or `Phi_1 > 0`). Supply explicit complex `(V, E, F)` (`engine_homology::graph_carrier` checking `d1 * d0 = 0`), edge weights, and exact rational L1 primal-dual optimization (`solve_exact_phi1` emitting `DualWitnessCertificate`). For report-based selection, add a separating tag so each report fiber has a nonempty optimal-edit intersection (`observation_resolves_iff`). |
| **Argument that the change works** | On exact cochains (`c = d0 f`), `solve_potential` recovers the canonical potential and `solve_exact_phi1` returns `Phi_1 = 0`. On obstructed cochains (`c = (1, 1, 1)` on the triangle), `solve_exact_phi1` certifies `Phi_1 = 3` with zero duality gap via `DualWitnessCertificate` (`Phi1Functional::verify_exact_certificate`), while `d1 * d0 = 0` separates coherent circulation (`Gamma_2 = 0` when unfilled) from nonclosed cocycle defect (`Gamma_2 = 3` when filled). For the three-team policy, marking $z$ adds **1** tag value (`cost = 1`, exact minimum for `(task: one-shot optimum, class: deterministic policies with single finite tag on the constant report, cost: additional tag values)`). |

## Claim Card (Optimal Edit Factorization & `C^0` -> `C^1`+ Obstruction Lift)

**Statement.** A deterministic minimum-edit policy based on a report exists exactly when every attained report has a common optimal edit across all its completions. In finite cochain repair (`ANA-004-WDP` Ch.4), starting at `C^0` and lifting to `C^1`+ only on an exhibited obstruction separates exact potential recovery (`c in im(d0)`, `Phi_1 = 0`) from minimal L1 quotient defect (`Phi_1([c]) > 0`) certified by a matched primal repair and dual witness (`DualWitnessCertificate`, `d1 * d0 = 0`).

**Holds on.** For edit selection: a finite set $X$ of feasible completions, a report $q:X\to R$, and a finite ordered menu $E$ of edits; for $x\in X$, let $O(x)\subseteq E$ be its nonempty set of optimal feasible edits. For cochain repair: a validated `FiniteComplex` (`V, E, F` with no self-loops or missing face boundaries), exact rational `BigRational` edge cochains and positive weights, and `engine_homology::graph_carrier` (`d1 * d0 = 0`).

**Extends.** The [hidden-chord pair in chapter 01](01_one_report_two_futures.md) already shows equal cost with disjoint optimal edits. The criterion here covers arbitrary finite report fibers and connects report-fiber selection to `WDP` Chapter 4 (`engine_cochains.rs`, `engine_obstruction.rs`). The three-team fixture shows why pairwise agreement on edits is insufficient once a fiber has more than two completions. The broader authorization question has its own `Terms` in chapter 05 (`Layer8Fda`, `Replay.lean`). [DER-338](../../../dag/derivations/03_finite_obstruction/der_338_hidden_chord_square.md) · [Hidden chord](../../../atlas/papers/005_local_green_global_red_lggr/hidden_chord_square.md) · [Authorization C-Auth](../0_jeremys_insanity/cosmos/cosmos.md#c-auth) · [Ch07_AuthTriadOpenTerms.lean](../../../atlas/papers/000_anomalon_cosmos/ANA-003-GEN/lean4/GenesisAtlas/Ch07_AuthTriadOpenTerms.lean) · [Authorization stage](../../../dag/derivations/04_authorization/README.md) · [engine_cochains.rs](../../../code/rust/wdp/engine_cochains.rs)
**Extends.** The [hidden-chord pair in chapter 01](01_one_report_two_futures.md) already shows equal cost with disjoint optimal edits. The criterion here covers arbitrary finite report fibers and connects report-fiber selection to `WDP` Chapter 4 (`engine_cochains.rs`, `engine_obstruction.rs`). The three-team fixture shows why pairwise agreement on edits is insufficient once a fiber has more than two completions. The broader authorization question has its own `Terms` in chapter 05 (`Layer8Fda`, `Replay.lean`). [DER-338](../../../dag/derivations/03_finite_obstruction/der_338_hidden_chord_square.md) · [Hidden chord](../../../atlas/papers/000_anomalon_cosmos/ANA-005-LGGR/hidden_chord_square.md) · [Authorization C-Auth](../../../atlas/papers/000_anomalon_cosmos/provenance/cosmos/cosmos.md#c-auth) · [Ch07_AuthTriadOpenTerms.lean](../../../atlas/papers/000_anomalon_cosmos/ANA-003-GEN/lean4/GenesisAtlas/Ch07_AuthTriadOpenTerms.lean) · [Authorization stage](../../../dag/derivations/04_authorization/README.md) · [engine_cochains.rs](../../../code/rust/wdp/engine_cochains.rs)

**Counterexamples & Failed Routes.**

1. **Pairwise-only edit agreement:** The three rows $(\{a,b\}, \{b,c\}, \{a,c\})$ give pairwise intersections $\{b\}, \{c\}, \{a\}$ with empty triple intersection. Also, two completions can have *different* lists and still use a single policy: give $x,y$ the same report and prescribe $b$.
2. **Unanchored `C^1` collision on `(x, y)`:** `x = [0, 0, 0]` and `y = [1, 1, 1]` both yield closed `C^1` difference vector `edges = [0, 0, 0]` (`Gamma_2 = 0`), failing `Task::ValueAtZero` (`0 != 1`) unless `anchor = f(0)` is kept.
3. **Closure-only vs. `d1 * d0 = 0` check:** `c = (1, 1, 1)` on an unfilled triangle has `Gamma_2 = 0` yet `Phi_1 = 3` (coherent residual, `solve_potential` fails); on a filled triangle `Gamma_2 = 3` (nonclosed defect).
4. **Chord-blind minimum-cost report (`DER-338`):** Reporting only minimum edit cost `1` collides across chord `0` and chord `1` (`no_common_edit`).

countermodel: Three-team fiber $(\{a,b\}, \{b,c\}, \{a,c\})$ with empty triple intersection; unanchored `[0,0,0]` vs `[1,1,1]` sharing `edges = [0,0,0]`; chord `0` vs chord `1` sharing minimum cost `1` with disjoint edits `{e01}` vs `{e32}`.
obstructs: Selecting a valid repair from pairwise intersections, from minimum scalar cost alone, or from unanchored `C^1` differences without `C^0` anchor and dual-certified `Phi_1`/`Gamma_2` checks.

**Proof and receipt.** If a policy `d` works and $r$ is attained, then $d(r)\in O(x)$ for every $x$ with $q(x)=r$. This puts $d(r)$ in their intersection. Conversely, choose the least edit in that intersection for each attained $r$. It is feasible and optimal for every completion in the fiber, and the fixed order makes the choice deterministic. The displayed three-team case needs at least two different report values because a constant report fails on its only fiber. One added bit suffices: mark $z$ separately and choose $b$ on the unmarked fiber and $a$ on the marked one. The **task** is a one-shot optimum, the **comparison class** is deterministic policies with a single finite tag on this constant report, and **cost** is the number of additional tag values beyond the one available initially. The exact minimum is one additional value. For cochains, `engine_cochains::tests::test_section_7_acceptance_triangle_inputs` verifies (1) exact `c = (1, 2, -3)` (`Phi_1 = 0`, `Gamma_2 = 0`, `solve_potential` succeeds), (2) coherent residual `c = (1, 1, 1)` unfilled (`Phi_1 = 3`, `Gamma_2 = 0`, `solve_potential` errors), and (3) nonclosed `c = (1, 1, 1)` filled (`Phi_1 = 3`, `Gamma_2 = 3`), each replayed through `Phi1Functional::verify_exact_certificate`. [Finite replay](check_slices.py) · [engine_cochains.rs](../../../code/rust/wdp/engine_cochains.rs) · [question_preserving_encoding.rs](../../../code/rust/wdp/question_preserving_encoding.rs)

When applying the criterion to a new case, first try the intersection (or `solve_potential` on `C^0`). If it is empty or `c not in im(d0)`, name the subfamily or lift to `C^1`+ with `DualWitnessCertificate`. A one-edit rule or a zero-defect certificate specifies an edit or residual under these `Terms`. Permission to carry it out requires a separate authorization boundary in [what survives a loop](05_what_survives_a_loop.md).

## Status Summary (Stage 4)

- **Preserved:** Fiber-intersection criterion for edit policies, `DER-338` equal-cost disjoint-edit separation, and `C^0` -> `C^1`+ dual-certified L1 repair (`Phi_1`, `Gamma_2`, `d1 * d0 = 0`).
- **Weakened / Scoped:** Cochain closure (`Gamma_2 = 0`) does not imply exactness (`Phi_1 = 0`) on unfilled cycles; repair certificates carry `AuthorityEffect::None`.
- **Refuted:** Pairwise agreement implying global edit existence; recovering `ValueAtZero` from unanchored `C^1` differences; claiming cochain encoding reduces checker calls vs. direct reconstruction (`question_preserving_encoding.rs`).
- **Open:** General observer-dependent repair policies beyond finite LP polyhedra (`WDP` §18.5 PSD vs LP boundary).
