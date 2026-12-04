# Stage 08 · Succession, Clocks & Prefix Endpoint Admissibility

- **Folder Path**: `dag/derivations/08_succession/`
- **Place in the Derivation**: Rung 2–4 (Abstract succession recursion, orbit edit clocks, prefix endpoint admissibility, and quadratic path sums)
- **Canonical Reading Entry**: [`dag/derivations/08_succession/der_126_prefix_threads_twin_quotient_orbit_periodicity.md`](der_126_prefix_threads_twin_quotient_orbit_periodicity.md)
- **Primary DAG Claims**: 9 (`DERIVED`: 5, `OWED`: 4)
- **Total Referencing DAG Claims**: 41

## 1. Naming Rule and Folder Structure

- **Naming Rule**: Node-prefixed snake_case derivation page `der_<node_number>_<stage_or_domain_slug>_<subject_slug>.md` (for example, `der_126_prefix_threads_twin_quotient_orbit_periodicity.md` in `08_succession` identifies its DAG node ID and exact mathematical subject), paired with evidence receipts under `evidence/lean_receipts/<module>_verification.json` or subfolder packets `der_<id>_<slug>/`.
- **Concrete Example in This Folder**: `der_126_prefix_threads_twin_quotient_orbit_periodicity.md`
- **Preservation Policy**: Existing filenames, historical evidence packages, and relocated receipt targets registered in `dag/derivation_layout.tsv` and `dag/derivations/lean_receipt_relocations.json` are preserved in place so all historical commit bindings and relative fixture paths remain intact.

## 2. File Inventory by Role, Edition, and Status

Across `125` tracked files in `dag/derivations/08_succession/` (prior to adding index/ledger files):

### Role Breakdown

| Role | File Count |
|---|---|
| `derivation_text` | 38 |
| `executable_check` | 1 |
| `fixture` | 1 |
| `receipt` | 78 |
| `source_material` | 7 |

### Edition Breakdown

| Edition | File Count |
|---|---|
| `active_codex` | 112 |
| `historical_intake` | 9 |
| `recovered_source` | 4 |

### File DAG Status Breakdown

| File DAG Status | File Count |
|---|---|
| `DERIVED` | 60 |
| `DISCHARGED_PROOF_OBLIGATION` | 5 |
| `OWED` | 2 |
| `SUPPORT_ARTIFACT` | 58 |

## 3. Canonical Claim Records (Five Questions)

This folder is the primary home for **9** DAG claims (`DERIVED`: 5, `OWED`: 4; status breakdown: `DISCHARGED_PROOF_OBLIGATION`: 3, `LEAN4_AND_RUST_VERIFIED`: 5, `OPEN_PROOF_OBLIGATION`: 1). Each claim below answers the five canonical questions on its declared `holds_on` terms:

### `DER-165` · Bounded census (at most 3 terms): M1/M2 obstruction readings, refuse/perform closures, written vs class

- **Code**: `FINITE-COMPUTATION-OBSTRUCTION-READINGS-CENSUS` · **Bucket**: `DERIVED` · **Status Detail**: `LEAN4_AND_RUST_VERIFIED` · **Holds On (`holds_on`)**: `S0_lean_core_host`, `S5_additive_cost_target`, `M3_step_history_dynamics`
- **1. Statement and Terms (`holds_on`)**:
  FINITE_COMPUTATION. Enumerated all labelled one-relation states with 1 to 3 terms, both name conventions (662 loop-free, 4542 with a loop; 129 loop-free classes) and compared the local-cause reading M1 with the outcome reading M2 on every change: 8444 changes on loop-free states, 0 disagreements; 58604 changes on states with a loop, 40717 disagreements, none with M1 true and M2 false. These census counts are new. Closed the given state under A-replace and A-perform (3 terms, 6 rounds, four runs): 201 results (20, 85, 20, 76) and 1188 results (105, 486, 111, 486), no A-replace result with a loop, the two loop beginnings reached only under A-perform, 874 term-bound exits and 400 round-bound unexpanded results; one-term state at depth 2 in both. The class depth equals the least written depth (0 disagreements; a second computation sharing helper functions). Written closure (3 terms, 12 rounds): names kept 137 writings, 109 classes (28 split); names forgotten 69, 20 (15 split); orbit size times stabilizer size equals n! on all 206 reached writings. Cost measure: (state, change) pairs examined in the first census and in the closures, 100151; canonical-form, orbit and verification work is not counted, so it is no running-time bound. Negative cases: a wrong reading refused by the census comparison; a corrupted depth table refused. The M1/M2 counts instantiate m1_imp_m2, m1_iff_m2_of_loopFree, loopy_disagree and hasXrx_iff_not_loopFree, and the closures instantiate Reach17.loopFree, no_xrx_unobstructed, refusal_does_not_enter, perform_first_givenA and identify_given_eq of DER-95. A pass shows nothing beyond 3 terms and 6 or 12 rounds, and does not recompute the legacy base cost formula, remove_first_differs or refusal_changes_something. Source: H3V7N5QF@e38945d.
  *Terms required*: `S0_lean_core_host`, `S5_additive_cost_target`, `M3_step_history_dynamics`.
- **2. Input Nodes and Typed Edges**:
  - `DER-95` (`DERIVED`) via `derives` (provides a verified upstream theorem or finite construction used as a premise in the derivation) — *The finite computation instantiates 9 statements of this module at a stated bound and extends none of them beyond it.*
  - `OWE-01` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *The check is stated on the carrier of the Lean statements it instantiates, which name S0_lean_core_host.*
  - `OWE-03` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *The check is stated on the carrier of the Lean statements it instantiates, which name S5_additive_cost_target.*
  - `OWE-04` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *The check is stated on the carrier of the Lean statements it instantiates, which name M3_step_history_dynamics.*
- **3. Argument, Construction, or Counterexample**:
  Constructed and checked in Lean module `WitnessedDifference.ObstructionReadings` (`fm/lean/WitnessedDifference/ObstructionReadings.lean`) and Rust implementation none. The derivation proceeds constructively from the stated `holds_on` terms (`S0_lean_core_host`, `S5_additive_cost_target`, `M3_step_history_dynamics`) and upstream inputs without `Classical.choice` or `sorryAx`: FINITE_COMPUTATION. Enumerated all labelled one-relation states with 1 to 3 terms, both name conventions (662 loop-free, 4542 with a loop; 129 loop-free classes) and compared the local-cause reading M1 with the outcome reading M2 on every change: 8444 changes on loop-free states, 0 disagreements; 58604 changes on states with a loop, 40717 disagreements, none with M1 true and M2 false. These census counts are new. Closed the given state under A-replace and A-perform (3 terms, 6 rounds, four runs): 201 results (20, 85, 20, 76) and 1188 results (105, 486, 111, 486), no A-replace result with a loop, the two loop beginnings reached only under A-perform, 874 term-bound exits and 400 round-bound unexpanded results; one-term state at depth 2 in both. The class depth equals the least written depth (0 disagreements; a second computation sharing helper functions). Written closure (3 terms, 12 rounds): names kept 137 writings, 109 classes (28 split); names forgotten 69, 20 (15 split); orbit size times stabilizer size equals n! on all 206 reached writings. Cost measure: (state, change) pairs examined in the first census and in the closures, 100151; canonical-form, orbit and verification work is not counted, so it is no running-time bound. Negative cases: a wrong reading refused by the census comparison; a corrupted depth table refused. The M1/M2 counts instantiate m1_imp_m2, m1_iff_m2_of_loopFree, loopy_disagree and hasXrx_iff_not_loopFree, and the closures instantiate Reach17.loopFree, no_xrx_unobstructed, refusal_does_not_enter, perform_first_givenA and identify_given_eq of DER-95. A pass shows nothing beyond 3 terms and 6 or 12 rounds, and does not recompute the legacy base cost formula, remove_first_differs or refusal_changes_something. Source: H3V7N5QF@e38945d.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (9)**: `hasXrx_iff_not_loopFree`, `m1_imp_m2`, `m1_iff_m2_of_loopFree`, `loopy_disagree`, `Reach17.loopFree`, `no_xrx_unobstructed`, `refusal_does_not_enter`, `perform_first_givenA`, `identify_given_eq`
  - **Lean verification receipt**: `dag/derivations/08_succession/evidence/lean_receipts/wdp_obstruction_readings_verification.json`
  - **Executable Rust checks (2)**: `code/rust/src/checks/checks_g04/src/bin/check_obstruction_readings_census.rs`, `code/rust/src/checks/checks_g04/tests/test_check_obstruction_readings_census.rs`
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `dag/derivations/integration/legacy_2026-11-09/WAVE4_REPORT.md`, `dag/derivations/08_succession/der_165_obstruction_readings_census.md`
- **5. Conditional, Unverified, or Owed Scope**:
  Holds conditionally (`status_detail: LEAN4_AND_RUST_VERIFIED`, audit classification `PERFECTED`, gap classes: none (`ZERO_GAP`)) on upstream `OWED` terms/bridges `OWE-01`, `OWE-03`, `OWE-04`. All formal statements are scoped to the finite/constructive models checked in `fm/lean/WitnessedDifference/ObstructionReadings.lean`; no unconstructed continuum or external physical closure is claimed.

---

### `DER-168` · Bounded census: orbit preperiod and period on a 3-datum setting (192 runs) and all maps on n <= 5 points

- **Code**: `FINITE-COMPUTATION-ORBIT-PERIODICITY-CENSUS` · **Bucket**: `DERIVED` · **Status Detail**: `LEAN4_AND_RUST_VERIFIED` · **Holds On (`holds_on`)**: `S0_lean_core_host`, `S5_additive_cost_target`
- **1. Statement and Terms (`holds_on`)**:
  FINITE_COMPUTATION. Enumerated (A) the 64 deterministic programs on a recorded 3-datum, 3-operation setting from each of 3 starts, 192 runs at fuel 12 (a datum with no enabled operation halts the run), and (B) every total function on n points for n = 1..5 from every start (1, 8, 81, 1024, 15625 runs). Cost measure of the enumeration: runs examined, 16931 in all (not a bound on work). Preperiod and period computed by a visited map and by a scan over (i, k) with zero disagreements. In A the largest preperiod is 2, the largest period 3, the largest preperiod + period 3 and every sum is at most 3; the tape-repeat check compares at least one tape index on 104 of the 192 runs, with 0 failures, and is empty on the 88 runs that halt early. In B the largest preperiod + period is n for each n = 1..5 (attained by the n-cycle and by the chain; largest preperiod 4 and largest period 5 at n = 5). Bound refuted: task, find a repetition in the orbit of x under g; comparison class, every g on [0,n) and every x < n, all admissible index pairs (i, k); cost measure, i + k; the claim i + k <= n - 1 fails for the n-cycle from 0, n = 1..5, where every admissible pair with i, k <= 2n (orbit repeat checked on a window of 3n steps) has i + k >= n and the least is (0, n). Negative cases: halving the period on named runs is refused by the tape check, and that n - 1 claim. These counts instantiate orbit_eventually_periodic, cycle_period_sum_ge (on that window), cycle_period_sum_eq and cycle_fixture_four of node DER-126. A pass does not show anything for larger carriers, other operation tables or other fuels. Source: research/coherent_process_limits/limits.py, CLAIMS.md and evidence/limits.json, research/represented_execution/control.py and evidence/process.json at 19L57G1@217130a.
  *Terms required*: `S0_lean_core_host`, `S5_additive_cost_target`.
- **2. Input Nodes and Typed Edges**:
  - `DER-126` (`DERIVED`) via `derives` (provides a verified upstream theorem or finite construction used as a premise in the derivation) — *The finite computation instantiates 4 statements of this module at a stated bound and extends none of them beyond it.*
  - `OWE-01` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *The check is stated on the carrier of the Lean statements it instantiates, which name S0_lean_core_host.*
  - `OWE-03` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *The check is stated on the carrier of the Lean statements it instantiates, which name S5_additive_cost_target.*
- **3. Argument, Construction, or Counterexample**:
  Constructed and checked in Lean module `WitnessedDifference.PrefixThreads` (`fm/lean/Math/WitnessedDifference/PrefixThreads.lean`) and Rust implementation `code/rust/src/spine/succession/prefix_threads.rs`. The derivation proceeds constructively from the stated `holds_on` terms (`S0_lean_core_host`, `S5_additive_cost_target`) and upstream inputs without `Classical.choice` or `sorryAx`: FINITE_COMPUTATION. Enumerated (A) the 64 deterministic programs on a recorded 3-datum, 3-operation setting from each of 3 starts, 192 runs at fuel 12 (a datum with no enabled operation halts the run), and (B) every total function on n points for n = 1..5 from every start (1, 8, 81, 1024, 15625 runs). Cost measure of the enumeration: runs examined, 16931 in all (not a bound on work). Preperiod and period computed by a visited map and by a scan over (i, k) with zero disagreements. In A the largest preperiod is 2, the largest period 3, the largest preperiod + period 3 and every sum is at most 3; the tape-repeat check compares at least one tape index on 104 of the 192 runs, with 0 failures, and is empty on the 88 runs that halt early. In B the largest preperiod + period is n for each n = 1..5 (attained by the n-cycle and by the chain; largest preperiod 4 and largest period 5 at n = 5). Bound refuted: task, find a repetition in the orbit of x under g; comparison class, every g on [0,n) and every x < n, all admissible index pairs (i, k); cost measure, i + k; the claim i + k <= n - 1 fails for the n-cycle from 0, n = 1..5, where every admissible pair with i, k <= 2n (orbit repeat checked on a window of 3n steps) has i + k >= n and the least is (0, n). Negative cases: halving the period on named runs is refused by the tape check, and that n - 1 claim. These counts instantiate orbit_eventually_periodic, cycle_period_sum_ge (on that window), cycle_period_sum_eq and cycle_fixture_four of node DER-126. A pass does not show anything for larger carriers, other operation tables or other fuels. Source: research/coherent_process_limits/limits.py, CLAIMS.md and evidence/limits.json, research/represented_execution/control.py and evidence/process.json at 19L57G1@217130a.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (4)**: `orbit_eventually_periodic`, `cycle_period_sum_ge`, `cycle_period_sum_eq`, `cycle_fixture_four`
  - **Lean verification receipt**: `dag/derivations/08_succession/evidence/lean_receipts/wdp_prefix_threads_verification.json`
  - **Executable Rust checks (3)**: `code/rust/src/checks/checks_g07/src/bin/check_orbit_periodicity_census.rs`, `code/rust/src/checks/checks_g07/tests/test_check_orbit_periodicity_census.rs`, `code/rust/tests/spine/succession.rs`
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `dag/derivations/integration/legacy_2026-11-09/WAVE4_REPORT.md`, `dag/derivations/08_succession/der_168_orbit_periodicity_census.md`
- **5. Conditional, Unverified, or Owed Scope**:
  Holds conditionally (`status_detail: LEAN4_AND_RUST_VERIFIED`, audit classification `PERFECTED`, gap classes: none (`ZERO_GAP`)) on upstream `OWED` terms/bridges `OWE-01`, `OWE-03`. All formal statements are scoped to the finite/constructive models checked in `fm/lean/Math/WitnessedDifference/PrefixThreads.lean`; no unconstructed continuum or external physical closure is claimed.

---

### `DER-172` · Bounded census: identification undone by one change vs bare criterion, states n<=4, <=3 assertions

- **Code**: `FINITE-COMPUTATION-IDENTIFICATION-UNDO-CENSUS` · **Bucket**: `DERIVED` · **Status Detail**: `LEAN4_AND_RUST_VERIFIED` · **Holds On (`holds_on`)**: `S0_lean_core_host`, `M3_step_history_dynamics`
- **1. Statement and Terms (`holds_on`)**:
  FINITE_COMPUTATION. Enumerated all states with at most 4 terms and at most 3 assertions over two relations (8051 states) and every ordered pair of distinct terms (86850 instances). For each instance an exhaustive search over every single change after the identification, with a search over bijective renamings, found 31898 undone and 54952 not undone; the bare criterion (u or v occurs in no assertion) gave 0 disagreements. Cost measure: 1459242 single changes examined by the search (changes, not renamings; 7792395 renamings tried in the run). Leftover outcomes of the identifications: 0 nothing left, 31898 clearable, 54952 uncleared; every instance fell in exactly one outcome (at this bound coverage follows from the size change of each move plus the undone test; same for all 351365 changes: 242771, 53642, 54952). Argument order (u,v) against (v,u) differed in 0 pairs (follows from the symmetric criterion). With the two relations exchanged, the outcome differed in 0 of 86850 instances (finite observation for identifications; the legacy open item O2 is not settled in general). Exact restorations: 9670 instances, all with a bare term. Control: the empty two-term state. Negative cases: the criterion both terms bare disagrees on (2 terms, 0 r 0), pair (0,1); a non-renaming restoration is refused. These counts instantiate undone_identify_iff_bare, undone_of_bare, bare_of_undone, exact_undo_gives_bare, addition_nothing_left, removal_clearable, identify_clearable_iff, identify_uncleared_iff, outcomes_exclusive_nl_cl, outcomes_exclusive_cl_un and twoEmpty_identify_restored of DER-146. A pass does not show larger states, restoration by two or more changes, or O2 in general. Source: H3V7N5QF@e38945d.
  *Terms required*: `S0_lean_core_host`, `M3_step_history_dynamics`.
- **2. Input Nodes and Typed Edges**:
  - `DER-146` (`DERIVED`) via `derives` (provides a verified upstream theorem or finite construction used as a premise in the derivation) — *The finite computation instantiates 11 statements of this module at a stated bound and extends none of them beyond it.*
  - `OWE-01` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *The check is stated on the carrier of the Lean statements it instantiates, which name S0_lean_core_host.*
  - `OWE-04` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *The check is stated on the carrier of the Lean statements it instantiates, which name M3_step_history_dynamics.*
- **3. Argument, Construction, or Counterexample**:
  Constructed and checked in Lean module `WitnessedDifference.IdentificationUndo` (`fm/lean/WitnessedDifference/IdentificationUndo.lean`) and Rust implementation none. The derivation proceeds constructively from the stated `holds_on` terms (`S0_lean_core_host`, `M3_step_history_dynamics`) and upstream inputs without `Classical.choice` or `sorryAx`: FINITE_COMPUTATION. Enumerated all states with at most 4 terms and at most 3 assertions over two relations (8051 states) and every ordered pair of distinct terms (86850 instances). For each instance an exhaustive search over every single change after the identification, with a search over bijective renamings, found 31898 undone and 54952 not undone; the bare criterion (u or v occurs in no assertion) gave 0 disagreements. Cost measure: 1459242 single changes examined by the search (changes, not renamings; 7792395 renamings tried in the run). Leftover outcomes of the identifications: 0 nothing left, 31898 clearable, 54952 uncleared; every instance fell in exactly one outcome (at this bound coverage follows from the size change of each move plus the undone test; same for all 351365 changes: 242771, 53642, 54952). Argument order (u,v) against (v,u) differed in 0 pairs (follows from the symmetric criterion). With the two relations exchanged, the outcome differed in 0 of 86850 instances (finite observation for identifications; the legacy open item O2 is not settled in general). Exact restorations: 9670 instances, all with a bare term. Control: the empty two-term state. Negative cases: the criterion both terms bare disagrees on (2 terms, 0 r 0), pair (0,1); a non-renaming restoration is refused. These counts instantiate undone_identify_iff_bare, undone_of_bare, bare_of_undone, exact_undo_gives_bare, addition_nothing_left, removal_clearable, identify_clearable_iff, identify_uncleared_iff, outcomes_exclusive_nl_cl, outcomes_exclusive_cl_un and twoEmpty_identify_restored of DER-146. A pass does not show larger states, restoration by two or more changes, or O2 in general. Source: H3V7N5QF@e38945d.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (11)**: `undone_identify_iff_bare`, `undone_of_bare`, `bare_of_undone`, `exact_undo_gives_bare`, `addition_nothing_left`, `removal_clearable`, `identify_clearable_iff`, `identify_uncleared_iff`, `outcomes_exclusive_nl_cl`, `outcomes_exclusive_cl_un`, `twoEmpty_identify_restored`
  - **Lean verification receipt**: `dag/derivations/08_succession/evidence/lean_receipts/wdp_identification_undo_verification.json`
  - **Executable Rust checks (2)**: `code/rust/src/checks/checks_g07/src/bin/check_identification_undo_census.rs`, `code/rust/src/checks/checks_g07/tests/test_check_identification_undo_census.rs`
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `dag/derivations/integration/legacy_2026-11-09/WAVE4_REPORT.md`, `dag/derivations/08_succession/der_172_identification_undo_census.md`
- **5. Conditional, Unverified, or Owed Scope**:
  Holds conditionally (`status_detail: LEAN4_AND_RUST_VERIFIED`, audit classification `PERFECTED`, gap classes: none (`ZERO_GAP`)) on upstream `OWED` terms/bridges `OWE-01`, `OWE-04`. All formal statements are scoped to the finite/constructive models checked in `fm/lean/WitnessedDifference/IdentificationUndo.lean`; no unconstructed continuum or external physical closure is claimed.

---

### `DER-503` · OWE-41 as Worded on Listings Is Refuted: the Fixture clearedRev Meets Every Hypothesis and Misses the Cost Bound

- **Code**: `SPINE-R3-OWE41-AS-WORDED-REFUTED` · **Bucket**: `DERIVED` · **Status Detail**: `LEAN4_AND_RUST_VERIFIED` · **Holds On (`holds_on`)**: `S0_lean_core_host`
- **1. Statement and Terms (`holds_on`)**:
  In fm/lean/WitnessedDifference/Owe41Counterexample.lean (review of PR #77, item 77-C, 2026-11-13; the counterexample text was compiled by the reviewer against c4247148381623c7006717dd558b4b81ae74f9e1 and is reconstructed unchanged apart from naming; layer structural obstruction): the fixture clearedRev of WitnessedDifference.ObstructionReadings (DER-95) is well formed (clearedRev_wf), loop-free (clearedRev_loopFree), has a = 0 and b = 0 or 1 (clearedRev_hyps) and costA clearedRev = 4 (clearedRev_cost); no n has Reach17 givenA clearedRev n with n + 3 = costA clearedRev (owe41_counterexample), since that would force n = 1 and fewest_depends_on_listing excludes a one-change run through Reach17.toReachAll; hence the givenA half of OWE-41 as stated on St listings is false (owe41_as_worded_false). Not claimed: anything about the givenB half with costB, and any replacement statement; a candidate replacement (a listing hypothesis, or a conclusion up to permutation of listings) is open under OWE-41.
  *Terms required*: `S0_lean_core_host`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-01` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *DER-503 names S0_lean_core_host, provided by OWE-01.*
  - `DER-95` (`DERIVED`) via `derives` (provides a verified upstream theorem or finite construction used as a premise in the derivation) — *imports WitnessedDifference.ObstructionReadings and uses clearedRev, costA, givenA, Reach17.toReachAll and fewest_depends_on_listing.*
- **3. Argument, Construction, or Counterexample**:
  Constructed and checked in Lean module `WitnessedDifference.Owe41Counterexample` (`fm/lean/WitnessedDifference/Owe41Counterexample.lean`) and Rust implementation none. The derivation proceeds constructively from the stated `holds_on` terms (`S0_lean_core_host`) and upstream inputs without `Classical.choice` or `sorryAx`: In fm/lean/WitnessedDifference/Owe41Counterexample.lean (review of PR #77, item 77-C, 2026-11-13; the counterexample text was compiled by the reviewer against c4247148381623c7006717dd558b4b81ae74f9e1 and is reconstructed unchanged apart from naming; layer structural obstruction): the fixture clearedRev of WitnessedDifference.ObstructionReadings (DER-95) is well formed (clearedRev_wf), loop-free (clearedRev_loopFree), has a = 0 and b = 0 or 1 (clearedRev_hyps) and costA clearedRev = 4 (clearedRev_cost); no n has Reach17 givenA clearedRev n with n + 3 = costA clearedRev (owe41_counterexample), since that would force n = 1 and fewest_depends_on_listing excludes a one-change run through Reach17.toReachAll; hence the givenA half of OWE-41 as stated on St listings is false (owe41_as_worded_false). Not claimed: anything about the givenB half with costB, and any replacement statement; a candidate replacement (a listing hypothesis, or a conclusion up to permutation of listings) is open under OWE-41.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (6)**: `clearedRev_wf`, `clearedRev_loopFree`, `clearedRev_hyps`, `clearedRev_cost`, `owe41_counterexample`, `owe41_as_worded_false`
  - **Lean verification receipt**: `dag/derivations/integration/evidence/lean_receipts/wdp_owe41_counterexample_verification.json`
  - **Executable Rust checks (2)**: `code/rust/src/checks/checks_g02/src/bin/check_primitive_difference.rs`, `code/rust/src/checks/checks_g09/tests/test_owe41_counterexample_mutations.rs`
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `dag/derivations/08_succession/owe_41_obstruction_readings_cost_bound_attainment_every_target.md`
- **5. Conditional, Unverified, or Owed Scope**:
  Holds conditionally (`status_detail: LEAN4_AND_RUST_VERIFIED`, audit classification `PERFECTED`, gap classes: none (`ZERO_GAP`)) on upstream `OWED` terms/bridges `OWE-01`. All formal statements are scoped to the finite/constructive models checked in `fm/lean/WitnessedDifference/Owe41Counterexample.lean`; no unconstructed continuum or external physical closure is claimed.

---

### `OWE-3095` · For a calibrated chain with positive durations d_i, readings r_i, calibration kappa > 0 and edge budgets …

- **Code**: `INTAKE-3095` · **Bucket**: `OWED` · **Status Detail**: `DISCHARGED_PROOF_OBLIGATION` · **Discharged By**: `DER-16813` · **Holds On (`holds_on`)**: `recovered_claim_intake_2026_11_16`
- **1. Statement and Terms (`holds_on`)**:
  Discharged by DER-16813. Recovered claim (medium value): For a calibrated chain with positive durations d_i, readings r_i, calibration kappa > 0 and edge budgets beta_i with |kappa(r_{i+1} - r_i) - d_i| <= beta_i, every interval [s,t] satisfies |kappa(r_t - r_s) - sum_{s<=i<t} d_i| <= sum_{s<=i<t} beta_i. Endpoint-preserving coarsening (block sums) keeps the clock valid, and a refinement whose block budget sums are at most the coarse budgets gives identical interval discrepancies. Listed in the legacy claim map tfqm_pfprust_2026-11-11/contextuality-0.map.json as contextuality-0/chain-clock-telescoping; not found on main. Owed: state it in Lean or Rust and register it, or record why it is not needed.
  *Terms required*: `recovered_claim_intake_2026_11_16`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-3000` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *Registered by the claim intake of 2026-11-16.*
  - `DER-384` (`DERIVED`) via `motivates_bridge` (supplies an upstream derivation or boundary that motivates this bridge or obligation) — *Recovered claim that belongs next to DER-384.*
  - `DER-16813` (`DERIVED`) via `extends_to` (provides an upstream formulation or theorem that discharges, generalizes, or extends the obligation on the stated domain) — *Deduction on finite traces and exact rational checks discharge the recovered mathematical claim.*
- **3. Argument, Construction, or Counterexample**:
  Historical obligation (`bucket: OWED`, `status_detail: DISCHARGED_PROOF_OBLIGATION`), discharged on the stated terms (`recovered_claim_intake_2026_11_16`) by `DER-16813` (`DER-16813` (`Owe3095.IndexedIntervals`: `Trace.segment`, `Trace.between`, `Trace.every_interval`, `duration_positive`)). Retrieve `DER-16813` for the active formal proof, exact theorem statement, terms, and verification receipt. Record summary: Discharged by DER-16813. Recovered claim (medium value): For a calibrated chain with positive durations d_i, readings r_i, calibration kappa > 0 and edge budgets beta_i with |kappa(r_{i+1} - r_i) - d_i| <= beta_i, every interval [s,t] satisfies |kappa(r_t - r_s) - sum_{s<=i<t} d_i| <= sum_{s<=i<t} beta_i. Endpoint-preserving coarsening (block sums) keeps the clock valid, and a refinement whose block budget sums are at most the coarse budgets gives identical interval discrepancies. Listed in the legacy claim map tfqm_pfprust_2026-11-11/contextuality-0.map.json as contextuality-0/chain-clock-telescoping; not found on main. Owed: state it in Lean or Rust and register it, or record why it is not needed.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (0)**: none on historical obligation node; see discharging node(s) `DER-16813`
  - **Lean verification receipt**: `see discharging node(s) `DER-16813``
  - **Executable Rust checks (0)**: see discharging node(s) `DER-16813`
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `dag/derivations/FILE_RECEIPTS.tsv`, `dag/derivations/integration/ready_intake_100/README.md`, `dag/derivations/integration/ready_intake_100/results.json`, `dag/derivations/08_succession/owe_3095/README.md`
- **5. Conditional, Unverified, or Owed Scope**:
  Historical obligation (`bucket: OWED`, `status_detail: DISCHARGED_PROOF_OBLIGATION`), discharged on the stated terms (`recovered_claim_intake_2026_11_16`) by `DER-16813`. Retrieve `DER-16813` for its exact statement, terms, and evidence.

---

### `OWE-4079` · General exclusivity of the outcomes 'nothing left' and 'uncleared' for any change (size equations …

- **Code**: `INTAKE-4079` · **Bucket**: `OWED` · **Status Detail**: `DISCHARGED_PROOF_OBLIGATION` · **Discharged By**: `DER-31959` · **Holds On (`holds_on`)**: `recovered_claim_intake_2026_11_16`
- **1. Statement and Terms (`holds_on`)**:
  Resolved by DER-31959 (leftover_exclusive). Recovered claim (low value): General exclusivity of the outcomes 'nothing left' and 'uncleared' for any change (size equations H.size=G.size+1 and H.size+1=G.size cannot both hold); stated in prose as unformalised Read in dag/derivations/08_succession/der_146_identification_undo_bare_criterion.md (sha256 de52699d25bf), §2 Classification, §7. Found only in prose, Python or a legacy copy; no Lean in lean4/ and no Rust in code/rust states it. Owed: state it in Lean or Rust and register it, or record why it is not needed.
  *Terms required*: `recovered_claim_intake_2026_11_16`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-3000` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *Registered by the claim intake of 2026-11-16.*
  - `DER-146` (`DERIVED`) via `motivates_bridge` (supplies an upstream derivation or boundary that motivates this bridge or obligation) — *Recovered claim that belongs next to DER-146.*
  - `DER-31959` (`DERIVED`) via `extends_to` (provides an upstream formulation or theorem that discharges, generalizes, or extends the obligation on the stated domain) — *Resolved by DER-31959 (leftover_exclusive).*
- **3. Argument, Construction, or Counterexample**:
  Historical obligation (`bucket: OWED`, `status_detail: DISCHARGED_PROOF_OBLIGATION`), discharged on the stated terms (`recovered_claim_intake_2026_11_16`) by `DER-31959` (`DER-31959` (`Reasoning.RegimeControls`: `linear_price`, `multi_hole_price`, `single_hole_price`, `malformed_derivable`)). Retrieve `DER-31959` for the active formal proof, exact theorem statement, terms, and verification receipt. Record summary: Resolved by DER-31959 (leftover_exclusive). Recovered claim (low value): General exclusivity of the outcomes 'nothing left' and 'uncleared' for any change (size equations H.size=G.size+1 and H.size+1=G.size cannot both hold); stated in prose as unformalised Read in dag/derivations/08_succession/der_146_identification_undo_bare_criterion.md (sha256 de52699d25bf), §2 Classification, §7. Found only in prose, Python or a legacy copy; no Lean in lean4/ and no Rust in code/rust states it. Owed: state it in Lean or Rust and register it, or record why it is not needed.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (0)**: none on historical obligation node; see discharging node(s) `DER-31959`
  - **Lean verification receipt**: `see discharging node(s) `DER-31959``
  - **Executable Rust checks (0)**: see discharging node(s) `DER-31959`
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `dag/derivations/08_succession/der_146_identification_undo_bare_criterion.md`, `dag/derivations/integration/agent2_grade_one_remaining/README.md`
- **5. Conditional, Unverified, or Owed Scope**:
  Historical obligation (`bucket: OWED`, `status_detail: DISCHARGED_PROOF_OBLIGATION`), discharged on the stated terms (`recovered_claim_intake_2026_11_16`) by `DER-31959`. Retrieve `DER-31959` for its exact statement, terms, and evidence.

---

### `OWE-4080` · For identification of distinct in-range terms, totality follows from deciding Bare G u or Bare G v (remark …

- **Code**: `INTAKE-4080` · **Bucket**: `OWED` · **Status Detail**: `OPEN_PROOF_OBLIGATION` · **Holds On (`holds_on`)**: `recovered_claim_intake_2026_11_16`
- **1. Statement and Terms (`holds_on`)**:
  Recovered claim (low value): For identification of distinct in-range terms, totality follows from deciding Bare G u or Bare G v (remark of the paper, not carried). Read in dag/derivations/08_succession/owe_36_leftover_classification_totality.md (sha256 97529e9bd8f5), §3. Found only in prose, Python or a legacy copy; no Lean in lean4/ and no Rust in code/rust states it. Owed: state it in Lean or Rust and register it, or record why it is not needed.
  *Terms required*: `recovered_claim_intake_2026_11_16`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-3000` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *Registered by the claim intake of 2026-11-16.*
  - `OWE-36` (`OWED`) via `motivates_bridge` (supplies an upstream derivation or boundary that motivates this bridge or obligation) — *Recovered claim that belongs next to OWE-36.*
- **3. Argument, Construction, or Counterexample**:
  Open proof obligation (`status_detail: OPEN_PROOF_OBLIGATION`). The statement specifies the exact mathematical or operational target still at issue and the terms (`recovered_claim_intake_2026_11_16`) required to resolve it: Recovered claim (low value): For identification of distinct in-range terms, totality follows from deciding Bare G u or Bare G v (remark of the paper, not carried). Read in dag/derivations/08_succession/owe_36_leftover_classification_totality.md (sha256 97529e9bd8f5), §3. Found only in prose, Python or a legacy copy; no Lean in lean4/ and no Rust in code/rust states it. Owed: state it in Lean or Rust and register it, or record why it is not needed.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (0)**: none (Rust-only, prose, or open obligation)
  - **Lean verification receipt**: `none`
  - **Executable Rust checks (0)**: none
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `dag/derivations/08_succession/owe_36_leftover_classification_totality.md`
- **5. Conditional, Unverified, or Owed Scope**:
  Remains open (`bucket: OWED`, `status_detail: OPEN_PROOF_OBLIGATION`). Requires a constructive Lean 4.33.0 proof or exact finite countermodel on terms (`recovered_claim_intake_2026_11_16`) plus a source-bound verification receipt.

---

### `OWE-4081` · Outcomes nothingLeft and uncleared are mutually exclusive in general (H.size = G.size+1 contradicts …

- **Code**: `INTAKE-4081` · **Bucket**: `OWED` · **Status Detail**: `DISCHARGED_PROOF_OBLIGATION` · **Discharged By**: `DER-31959` · **Holds On (`holds_on`)**: `recovered_claim_intake_2026_11_16`
- **1. Statement and Terms (`holds_on`)**:
  Resolved by DER-31959 (leftover_exclusive). Recovered claim (low value): Outcomes nothingLeft and uncleared are mutually exclusive in general (H.size = G.size+1 contradicts H.size+1 = G.size); stated as immediate but no general Lean theorem. Read in dag/derivations/08_succession/owe_36_leftover_classification_totality.md (sha256 97529e9bd8f5), §3, §8. Found only in prose, Python or a legacy copy; no Lean in lean4/ and no Rust in code/rust states it. Owed: state it in Lean or Rust and register it, or record why it is not needed.
  *Terms required*: `recovered_claim_intake_2026_11_16`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-3000` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *Registered by the claim intake of 2026-11-16.*
  - `DER-146` (`DERIVED`) via `motivates_bridge` (supplies an upstream derivation or boundary that motivates this bridge or obligation) — *Recovered claim that belongs next to DER-146.*
  - `DER-31959` (`DERIVED`) via `extends_to` (provides an upstream formulation or theorem that discharges, generalizes, or extends the obligation on the stated domain) — *Resolved by DER-31959 (leftover_exclusive).*
- **3. Argument, Construction, or Counterexample**:
  Historical obligation (`bucket: OWED`, `status_detail: DISCHARGED_PROOF_OBLIGATION`), discharged on the stated terms (`recovered_claim_intake_2026_11_16`) by `DER-31959` (`DER-31959` (`Reasoning.RegimeControls`: `linear_price`, `multi_hole_price`, `single_hole_price`, `malformed_derivable`)). Retrieve `DER-31959` for the active formal proof, exact theorem statement, terms, and verification receipt. Record summary: Resolved by DER-31959 (leftover_exclusive). Recovered claim (low value): Outcomes nothingLeft and uncleared are mutually exclusive in general (H.size = G.size+1 contradicts H.size+1 = G.size); stated as immediate but no general Lean theorem. Read in dag/derivations/08_succession/owe_36_leftover_classification_totality.md (sha256 97529e9bd8f5), §3, §8. Found only in prose, Python or a legacy copy; no Lean in lean4/ and no Rust in code/rust states it. Owed: state it in Lean or Rust and register it, or record why it is not needed.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (0)**: none on historical obligation node; see discharging node(s) `DER-31959`
  - **Lean verification receipt**: `see discharging node(s) `DER-31959``
  - **Executable Rust checks (0)**: see discharging node(s) `DER-31959`
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `dag/derivations/08_succession/owe_36_leftover_classification_totality.md`, `dag/derivations/integration/agent2_grade_one_remaining/README.md`
- **5. Conditional, Unverified, or Owed Scope**:
  Historical obligation (`bucket: OWED`, `status_detail: DISCHARGED_PROOF_OBLIGATION`), discharged on the stated terms (`recovered_claim_intake_2026_11_16`) by `DER-31959`. Retrieve `DER-31959` for its exact statement, terms, and evidence.

---

### `DER-16813` · Calibrated clock bounds and signed discrepancy at retained endpoints

- **Code**: `CALIBRATED-CHAIN-INTERVALS` · **Bucket**: `DERIVED` · **Status Detail**: `LEAN4_AND_RUST_VERIFIED` · **Holds On (`holds_on`)**: `S0_lean_core_host`
- **1. Statement and Terms (`holds_on`)**:
  For any ordered pair of indices on one supplied finite trace, its signed calibrated reading discrepancy lies between the negative and positive sums of the intervening edge allowances. Strict endpoint partitions with summed durations give valid coarse traces. At every pair of retained indices, matching readings and block durations give identical signed discrepancies, and blockwise budget domination gives fine budget at most coarse budget. The registered Lean result uses explicit ordered arithmetic laws; the Rust check exercises the exact rational implementation. The native Lean Rat edition has a separate dependency census.
  *Terms required*: `S0_lean_core_host`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-01` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *Supplies the Lean verification host for the ordered-scale theorem.*
- **3. Argument, Construction, or Counterexample**:
  Constructed and checked in Lean module `Owe3095.IndexedIntervals` (`fm/lean/Math/Owe3095/IndexedIntervals.lean`) and Rust implementation `code/rust/src/core/measurement/src/finite_chain_clock.rs`. The derivation proceeds constructively from the stated `holds_on` terms (`S0_lean_core_host`) and upstream inputs without `Classical.choice` or `sorryAx`: For any ordered pair of indices on one supplied finite trace, its signed calibrated reading discrepancy lies between the negative and positive sums of the intervening edge allowances. Strict endpoint partitions with summed durations give valid coarse traces. At every pair of retained indices, matching readings and block durations give identical signed discrepancies, and blockwise budget domination gives fine budget at most coarse budget. The registered Lean result uses explicit ordered arithmetic laws; the Rust check exercises the exact rational implementation. The native Lean Rat edition has a separate dependency census.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (11)**: `Trace.segment`, `Trace.between`, `Trace.every_interval`, `duration_positive`, `Trace.retained_block`, `Partition.monotone`, `spanSum_append`, `sumBetween_add`, `Partition.sum_blocks`, `spanSum_mono`, `Trace.refinement_intervals`
  - **Lean verification receipt**: `dag/derivations/08_succession/owe_3095/indexed_lean_receipt.json`
  - **Executable Rust checks (1)**: `code/rust/src/checks/checks_g03/tests/finite_chain_clock.rs`
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `dag/derivations/08_succession/owe_3095/README.md`, `dag/derivations/08_succession/owe_3095/review_receipt.json`
- **5. Conditional, Unverified, or Owed Scope**:
  Holds conditionally (`status_detail: LEAN4_AND_RUST_VERIFIED`, audit classification `PERFECTED`, gap classes: none (`ZERO_GAP`)) on upstream `OWED` terms/bridges `OWE-01`. All formal statements are scoped to the finite/constructive models checked in `fm/lean/Math/Owe3095/IndexedIntervals.lean`; no unconstructed continuum or external physical closure is claimed.

