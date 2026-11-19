# CAND-03: Constrained Observer Completion Hierarchy (`G, F, T` x `path, union`) & Availability Semantics

**Classification:** Observer-Completion Candidate Extension (Exact Finite Combinatorial Hierarchy)  
**Target Domain:** `AdaptiveQueries.lean`, `ReportClosure.lean`, `dag/derivations/12_reasoning/der_13002*.md`, `der_13004*.md`  
**Evidence Status:** `[FORMALLY CHECKED]` (`ObserverCompletionModel` `10` Lean `4.33.0` core theorems, `institutional_dark_age::solve_all_comparators`, `ast02.rs`, and `repair01_plans.py`)

---

## 1. Exact Objects and Types

- **Finite Observer Instance:** `ObserverInstance := { initial_report : Vec<i64>, targets : Vec<Vec<Option<i64>>>, probes : Vec<ProbeSpec>, probe_cells : Vec<Vec<Cell>>, forbidden_bundles : Vec<u64>, prerequisite : Vec<Option<usize>> }`.
- **Availability Semantics (`AvailMode`):**
  - `Cell ::= Val(i64) | Off | Barred`
  - `Strict`: only `Val(v)` is readable; `Off` and `Barred` render the probe unavailable on that row (`None`).
  - `SignedOff`: `Off` is returned as a distinct authenticated negative symbol (`Some(Cell::Off)`) when authorized; `Barred` remains unavailable (`None`).
- **Policy Classes:**
  - `G` (Global Fixed Panel): one static non-prerequisite-gated subset `M` of probes applied across all rows `K`.
  - `F` (Per-Initial-Fiber Fixed Panel): one static non-prerequisite-gated panel `M_p` per occupied initial fiber `{ h in K : initial_report(h) = p }`.
  - `T` (Adaptive Decision Forest): one sequential decision tree per occupied initial fiber, honoring prerequisite gating (`req` must appear strictly above `j` on the current branch) and branch bundle legality (`joint_legal(used | bit)`).
- **Billing Measures (`ComparatorMatrix`):**
  - `path`: worst-case branch cost across occupied `p`-fibers (`max_branch sum cost`).
  - `union`: sum of costs of unique probe IDs (`ProbeSpec.id`) occurring anywhere across the entire decision forest.
- **Partial Targets & Nondeterminism:**
  - `PartialLoadOutcome::ReadyTable { evaluated_targets, unevaluable_targets }` reports `(target_col, missing_rows)` per requested target without discarding unrelated evaluable questions or shrinking `K`.
  - Nondeterministic joint transcripts: sets `S_0, S_1 ⊆ A × B` per history.

---

## 2. Assumptions / Terms

- **T-01 (`CHOSEN`):** Lean `4.33.0` core (`{propext, Quot.sound}`, zero `Classical.choice`) and exact offline integer Rust enumerators (`<= 16` probes).
- **T-02, T-03 (`FORCED UNDER STATED TERMS`):** Nonempty finite row table `K` with decidable equality and predeclared `targets`; no target row indices or labels leaked into query selection.
- **T-04 (`CHOSEN`):** Nonnegative integer probe costs (`u64` / `u128` exact arithmetic; zero floats).
- **T-07 (`CHOSEN`):** Explicit distinction between missing `None` (unrequested/absent), `Strict` unavailability (`Off` unusable), and `SignedOff` observable `Off` (`Val`/`Off` disjoint).
- **OWED outside slice:** Randomized probe policies (`expected` cost), super-exponential scaling heuristics for large `|P|`, and multi-step interactive adversaries updating world states (`stateful` probes).

---

## 3. Quantified Statement

1. **Weighted Set-Cover Characterization (`panel_decodes_iff_covers_unresolved`):**
   A simultaneous panel decodes all rows iff every unresolved pair `(x, y)` (`p(x) = p(y)` with `t(x) ≠ t(y)`) has distinct readings on some selected probe in the bundle.
2. **Minimal Two-Case Availability & Three-Case Bundle-Ban Separations:**
   - `2` cases suffice (`p = const`, `t = (0, 1)`, single probe `(Off, 7)`): infeasible (`Impossible`) under `Strict`, feasible (`cost = 1`) under `SignedOff`.
   - `3` cases suffice for bundle bans without any uniformly bad pair (`threeTarget = [0, 1, 2]`, singleton probes `{p1, p2}`, `forbidden = [{p1, p2}]`): `(0, 1)` is separated by `p1` alone, `(0, 2)` by `p2` alone, yet **every** legal panel selection `¬(use1 = true ∧ use2 = true)` leaves an explicit unresolved pair of target-distinct worlds (`pair_covered_locally_yet_jointly_banned`), verified with mutation control `pair_covered_mutation_probe2_eq_target_solvable` confirming that substituting `threeTarget` for `probeInd2` falsifies that universal obstruction.
3. **Strict Comparator Matrix & Constructive Billing Theorem:**
   For every legal finite instance, `T_path <= F_path <= G_path`, `T_union <= F_union <= G_union`, `F_path <= F_union`, `T_path <= T_union`, and on static total jointly issuable catalogs `T_union = G_union`. Explicitly witnessed separations:
   - `per_fiber` (`p=(0,0,1), t=(0,1,0), probe=(0,1,Off)` in `Strict`): `G = (null, null)`, `F = (1, 1)`, `T = (1, 1)`.
   - `unlock` (prereq-gated probe `1` after constant `0`): `G = (null, null)`, `F = (null, null)`, `T = (2, 2)`.
   - `four_world` (`W4`, `3` binary probes): `G = (3, 3)`, `F = (3, 3)`, `T_path = 2`, `T_union = 3`. In Lean `4.33.0` (`four_world_union_vs_path_billing`), any constructive `AdaptiveQueries.Plan Q4 W4` decoding all `W4` must syntactically contain `.group`, `.low`, and `.high` (`union` bill `≥ 3`), while `fourPlan.elapsed = 2` (`path` bill `2`).
4. **Partial Targets & Non-Cartesian Nondeterminism:**
   - Omitting target cell `q2(1) = None` leaves `q1 = p` decidable (`ReadyTable { evaluated: [0], unevaluable: [(1, [1])] }`, `cost = 0`) without shrinking `K`.
   - Nondeterministic sets `S0 = {(0,0),(1,1)}` and `S1 = {(0,1),(1,0)}` are disjoint jointly while sharing identical marginals on both coordinates.

---

## 4. Proof or Construction

- **Lean `4.33.0` (`Experiment.ObserverCompletionModel`):**
  - `panel_decodes_iff_covers_unresolved`, `two_case_strict_vs_signedOff`, `pair_covered_locally_yet_jointly_banned`, `per_fiber_panel_strictly_beats_global`, `non_cartesian_joint_disjoint_same_marginals`.
  - Constructive union-bill theorem `four_world_union_vs_path_billing`: defines computable `usesProbe : Q4 → Plan Q4 W4 → Bool` and shows via `adaptive_tree_factors_through_union_panel` that omitting any of `.group`, `.low`, `.high` identifies a distinct pair of worlds in `W4` (`usesProbe_sound` avoids `Classical.choice` entirely, using `[propext]` only!).
- **Rust (`institutional_dark_age::solve_all_comparators`) & Python (`repair01_plans.py`):**
  - Exhaustively enumerates subsets for `G_path, G_union`, per-fiber `F_path, F_union`, and exact DP over allowed probe subsets for `T_path, T_union` across all three fixtures, confirming `per_fiber = (null/null, 1/1, 1/1)`, `unlock = (null/null, null/null, 2/2)`, and `four_world = (3/3, 3/3, 2/3)`.

---

## 5. Independent Check & Reproduction Command

```powershell
Set-Location c:\Users\a343o\source\repos\omega_codex
lake env lean experiments/institutional_dark_age/lean4/InstitutionalCorrectionModel.lean
lake env lean experiments/institutional_dark_age/lean4/ObserverCompletionModel.lean
Set-Location c:\Users\a343o\source\repos\omega_codex\code\cognitive_warfare
$env:CARGO_INCREMENTAL="0"; $env:CARGO_PROFILE_DEV_DEBUG="0"; cargo test --offline --test institutional_dark_age --test institutional_dark_age --test papers_009_011
python experiments/institutional_dark_age/runs/python_replays/repair01_plans.py
```

Observed results: Lean builds (`10` theorems in `ObserverCompletionModel`, `{propext, Quot.sound}` only); Rust passes all `institutional_dark_age` and `papers_009_011` tests (including differential checks against `ast02_standalone`) and prints matching comparator matrix; `repair01_plans.py` exits `0` (`policy checks passed`).

---

## 6. Failure Boundaries & Negative Controls

- **Unordered Static Bundles vs Prerequisites:** Static panels `G` and `F` forbid prerequisite-gated probes because simultaneous query execution cannot enforce sequential unlocking order (`unlock` forces `G = F = null` while `T = 2`).
- **Missing Coordinate Semantics:** Treating omitted `None` cells as `Off` silently merges missing database fields with authenticated `SignedOff` absences (`two_case_strict_vs_signedOff`).
- **Upfront Pool Collapse (`T_union = G_union`):** When all probes are total and jointly legal, billing for the union of probe IDs appearing anywhere across tree branches eliminates the `3 vs 2` `path` savings of `fourPlan`.

---

## 7. Novelty Audit Against `dbccpage/omega_codex@40baab7b09c37182eba90b447afddadae48c2daa`

- **Reuses from `40baab7b`:** `InstitutionsCore.side_recovery_iff`, `ReportClosure.{closure_iff, indicator_sharp}`, and `AdaptiveQueries.{feasible_iff_plan, example_depth_two, example_no_depth_one, example_fixed_panel_requires_every_query}`.
- **Genuine finite delta beyond `40baab7b`:** Introduces the explicit `Strict` vs `SignedOff` availability seam, bundle-ban impossibility with locally valid pair covers, intermediate `F` (per-initial-fiber fixed panel) strictly between `G` and `T`, constructive proof of `path` vs `union` billing divergence on `W4` (`four_world_union_vs_path_billing`), per-coordinate `TargetUnevaluable` preservation without shrinking `K`, and explicit non-Cartesian nondeterministic transcript separation.

---

## 8. Workflow vs Mathematical Dependency Note

Notice that Grok R2 initially sketched the 4-world query gap with unverified errors nearby, `AST-02` wrote `ast02.rs`, and `AST-08 ADV-09` identified the missing `F`, unlocking, partial-target, and nondeterministic cases fixed in `REPAIR-01`. None of these call steps are premises of `ObserverCompletionModel.lean` or `solve_all_comparators`; the theorems rely only on explicit finite table semantics (`T-01..T-07`).
