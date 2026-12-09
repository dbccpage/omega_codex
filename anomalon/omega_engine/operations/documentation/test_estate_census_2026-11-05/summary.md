# Woland and PFP Test Estate Census (Post-Remediation at `b5e905991e`)

**AuthorityEffect:** None.

## 1. Execution Environment and Verified Inventory

This report records the post-remediation per-module execution census of the tracked `omega_engine_woland/**/test_*.py` and `anomalon/omega_engine/pfp/tests/**/*.py` estates after merging remediation PRs `#1494`–`#1499`, `#1504`, `#1507`, and `#1514`.

- **Source Git SHA:** `b5e905991ebad9fee85779ae19171e98ac21e134` (`origin/main` at `b5e905991e`).
- **Execution environment:** Python `3.13.11`, pytest `9.1.1`, `Windows-11-10.0.26300-SP0`.
- **Native Symbol Game host (`OMEGA_SYMBOL_GAME_HOST`):** `omega_engine/crates_rs/target/release/omega_symbol_game.exe` (SHA-256: `11faabc118931d963b8052aa1eaab0cbd401dc7c7d41d9e2dd46c5027b261b49`).
- **Native Sandbox host (`OMEGA_SANDBOX_HOST`):** `omega_engine/crates_rs/target/release/omega-sandbox-run.exe` (SHA-256: `a2803bf1269fa1db5061bdc271dfd84b1085b20e99eb3f57466d18d6c84107ad`).
- **Command template:** `python -m pytest <module> -q -p no:cacheprovider --timeout=300`.
- **Tracked result rows:** **1,809**, matching the complete `git ls-files` inventory of `omega_engine_woland/**/test_*.py` (330) and `anomalon/omega_engine/pfp/tests/**/*.py` (1,479) at `b5e905991e`.
- **Execution coverage:** 1,791 modules were executed in isolated subprocesses (each recording `exit_code`, `output_sha256`, and `source_sha256` in `census.json`), and 18 rows under `*/evidence/*` or `retired_dossier_trials_runner_v1` were skipped per brief scope. Across all 1,809 rows, 958 report positive test collection (`collected > 0`) and 851 report zero collection (`__init__.py`, `conftest.py`, helper modules, import errors, or timeouts).
- **Tracked skipped evidence and retired runner list:** 44 tracked paths (`0` untracked paths absent from `b5e905991e`), overlapping the 18 `test_*.py` rows in `omega_engine_woland` that fall under `*/evidence/*` or `retired_dossier_trials_runner_v1`. Active regression tests `omega_engine_woland/tests/spine/test_no_retired_module_paths.py` and `omega_engine_woland/tests/test_retired_facade_removed.py` were executed rather than excluded.

### Network Isolation Discipline

All per-module subprocesses executed with `anomalon/omega_engine/pfp/tests/offline_network_guard.py` and `_census_guard_plugin` preloaded via `PYTEST_PLUGINS`, blocking `socket.socket.connect`, `socket.socket.connect_ex`, `socket.create_connection`, `urllib.request.urlopen`, `http.client.HTTPConnection.request`, and `http.client.HTTPSConnection.request`, with `OMEGA_CREDENTIAL_DISCOVERY=off` and provider API key variables stripped from the environment. Eleven modules (`6` in `omega_engine_woland` and `5` in `anomalon/omega_engine/pfp/tests`) were classified as `NEEDS_NETWORK_OR_KEY`.

## 2. Counts per Classification (with Pre-Remediation Comparison)

| Class | Total (`b5e905991e`) | `omega_engine_woland` | `anomalon/omega_engine/pfp/tests` | Prior Total (`ceb6aea037`) | Delta | Description |
|---|---:|---:|---:|---:|---:|---|
| `PASS` | **416** | 67 | 349 | 378 | +38 | Selected by root `pytest.ini`, `collected > 0`, and passes (`exit_code == 0`) |
| `NOT_COLLECTED_BY_ROOT` | **1232** | 201 | 1031 | 952 | +280 | Excluded from root `pytest.ini` (including passing standalone `demo_004` suites, 0-item helpers, and 18 skipped evidence/retired rows) |
| `IMPORT_ERROR` | **58** | 2 | 56 | 356 | -298 | Fails during module import or collection setup (`exit_code == 2`) |
| `FAIL_ASSERTION` | **68** | 41 | 27 | 109 | -41 | Collects and runs but fails assertion or runtime contract check |
| `NEEDS_HOST` | **15** | 5 | 10 | 20 | -5 | Requires additional host fixture (`PINNED_VENDOR_UNAVAILABLE`, `OMEGA_INTELLIGENCE_TEST_HOST_SHA256`, hardcoded debug binary path, or Lake) |
| `NEEDS_NETWORK_OR_KEY` | **11** | 6 | 5 | 13 | -2 | Blocked by `P0_OFFLINE_VALIDATION_NETWORK_FORBIDDEN` or requires live provider credentials/replay bundle |
| `WINDOWS_ONLY_ISSUE` | **5** | 5 | 0 | 5 | 0 | Windows `ProactorEventLoop._ssock` under offline socket guard or directory `PermissionError` on `read_bytes()` |
| `TIMEOUT` | **4** | 3 | 1 | 3 | +1 | Exceeded 300-second standalone subprocess timeout on Windows |
| **Total** | **1809** | **330** | **1479** | **1836** | **-27** | Matches `census.json` module count |

### Post-Remediation Summary Highlights

- **Root-selected passing modules (`PASS`):** Increased from `378` to `416` (`+38`), with `anomalon/omega_engine/pfp/tests` rising from `311` to `349` (`+38`) after remediating the Top 30 failure cohort in `#1504` and `#1507` (`test_mutation_catalogue.py`, `test_detector_adequacy_battery.py`, `test_documentation_strategy_doors.py`, `test_migration_fitness.py`, `test_adversarial_m1_challenger.py`, `test_pilot_scoured_types.py`, `test_p0_baseline.py`, `test_local_process_sandbox.py`, `test_mssn_catalog.py`, etc.). Every module in `PASS` has `collected > 0` and `passed > 0` (`test_pilot_models.py`, which raises module-level `SkipTest` with `0` collected items, is classified under `NOT_COLLECTED_BY_ROOT`).
- **Import errors (`IMPORT_ERROR`):** Decreased from `356` to `58` (`-298`, an 83.7% reduction) following the `demo_004` package and runtime remediation in `#1514`. Over 280 `demo_004` modules now pass standalone and are recorded under `NOT_COLLECTED_BY_ROOT` because root `pytest.ini` specifies `--ignore=anomalon/omega_engine/pfp/tests/demo_004`.
- **Assertion and runtime failures (`FAIL_ASSERTION`):** Decreased from `109` to `68` (`-41`), with `anomalon/omega_engine/pfp/tests` dropping from `58` to `27` (`-31`) and `omega_engine_woland` dropping from `51` to `41` (`-10`).
- **Secondary host requirements (`NEEDS_HOST`):** Decreased from `20` to `15` (`-5`). Setting `OMEGA_SANDBOX_HOST` resolved `test_teamwork_resource_observation.py` (now passing standalone) and the sandbox portion of `test_gate_occurrences.py`, while `#1514` resolved the four `NATIVE_BUDGET_UNAVAILABLE` `demo_004` governance tests (`c028`, `c029`, `c030`, `c041`).
- **Estate retirement (`#1514`):** Retiring `omega_engine_woland/stage/` and pruning duplicate/stale pilot tests removed 56 legacy files while adding 29 new test and package files, reducing the total tracked scope from `1,836` to `1,809` modules.

## 3. Remaining Failure Candidates to Investigate

| # | Module | Class | Failed/Err | Probable Cause |
|---:|---|---|---:|---|
| 1 | `omega_engine_woland/tests/pilots/replay_runners/dossier_capsules/test_campaign.py` | `FAIL_ASSERTION` | 160 | `FileNotFoundError: [Errno 2] No such file or directory: '<repo>/anomalon/omega_engine/pfp//domain//pilots//checker_registry.py'` |
| 2 | `anomalon/omega_engine/pfp/tests/level_engine/test_levels.py` | `NEEDS_HOST` | 152 | `anomalon.omega_engine.operations.domain.level_engine_context.ContextRefusal: PINNED_VENDOR_UNAVAILABLE: provide the read-only pinned vendor` |
| 3 | `anomalon/omega_engine/pfp/tests/level_engine/test_reach_records.py` | `NEEDS_HOST` | 118 | `anomalon.omega_engine.operations.domain.level_engine_context.ContextRefusal: PINNED_VENDOR_UNAVAILABLE: provide the read-only pinned vendor` |
| 4 | `omega_engine_woland/tests/pilots/pilot_0000047/tests/typed_engine/test_new001_typed_engine.py` | `FAIL_ASSERTION` | 54 | `ValueError: Pinned pilot21 changed: <repo>/omega_engine_woland/tests/pilots/pilot_0000046/run.py expected sha256 bc824e35a02ba476ec291cd669d909a1533c1c56792f16e` |
| 5 | `anomalon/omega_engine/pfp/tests/level_engine/test_kinds_search.py` | `NEEDS_HOST` | 42 | `anomalon.omega_engine.operations.domain.level_engine_context.ContextRefusal: PINNED_VENDOR_UNAVAILABLE: provide the read-only pinned vendor` |
| 6 | `anomalon/omega_engine/pfp/tests/level_engine/test_finite_consumer.py` | `NEEDS_HOST` | 39 | `anomalon.omega_engine.operations.domain.level_engine_context.ContextRefusal: PINNED_VENDOR_UNAVAILABLE: provide the read-only pinned vendor` |
| 7 | `anomalon/omega_engine/pfp/tests/level_engine/test_ladder.py` | `NEEDS_HOST` | 29 | `anomalon.omega_engine.operations.domain.level_engine_context.ContextRefusal: PINNED_VENDOR_UNAVAILABLE: provide the read-only pinned vendor` |
| 8 | `omega_engine_woland/tests/research/test_http_pfp_boundary.py` | `WINDOWS_ONLY_ISSUE` | 23 | `AttributeError: 'ProactorEventLoop' object has no attribute '_ssock'` |
| 9 | `omega_engine_woland/tests/test_teamwork_ide_gate.py` | `FAIL_ASSERTION` | 15 | `TypeError: 'NoneType' object is not subscriptable` |
| 10 | `anomalon/omega_engine/pfp/tests/normal_forms/test_three_role_gate.py` | `FAIL_ASSERTION` | 15 | `FileNotFoundError: [Errno 2] No such file or directory: '<repo>/anomalon/omega_engine/pfp//domain//fixtures//three_role_provenance_fi` |
| 11 | `omega_engine_woland/tests/test_mechanism_cli.py` | `FAIL_ASSERTION` | 14 | `AssertionError: assert 2 == 0` |
| 12 | `omega_engine_woland/tests/test_prior_art_native_transition_composition.py` | `FAIL_ASSERTION` | 14 | `AssertionError: assert {'ddc.jsonl',..., 'uts.jsonl'} == {'dda_actions...summary.json'}` |
| 13 | `anomalon/omega_engine/pfp/tests/test_egglog_prompt_rewriter.py` | `FAIL_ASSERTION` | 13 | `assert False is True` |
| 14 | `omega_engine_woland/tests/pilots/pilot_0000046/tests/hodge_companion/test_pilot_0000046_hodge_companion.py` | `FAIL_ASSERTION` | 11 | `pilot_0000046_hodge_companion.InvalidInput: Pinned unweighted core changed` |
| 15 | `anomalon/omega_engine/pfp/tests/test_challenge_accounted_boundary.py` | `FAIL_ASSERTION` | 10 | `ValueError: CASE_SOURCE_DRIFT` |
| 16 | `anomalon/omega_engine/pfp/tests/level_engine/test_core.py` | `NEEDS_HOST` | 10 | `anomalon.omega_engine.operations.domain.level_engine_context.ContextRefusal: PINNED_VENDOR_UNAVAILABLE: provide the read-only pinned vendor` |
| 17 | `anomalon/omega_engine/pfp/tests/level_engine/test_stage.py` | `NEEDS_HOST` | 10 | `anomalon.omega_engine.operations.domain.level_engine_context.ContextRefusal: PINNED_VENDOR_UNAVAILABLE: provide the read-only pinned vendor` |
| 18 | `omega_engine_woland/tests/test_live_configuration_cli.py` | `FAIL_ASSERTION` | 8 | `AssertionError: assert 2 == 0` |
| 19 | `omega_engine_woland/tests/test_teamwork_reporting.py` | `FAIL_ASSERTION` | 8 | `AttributeError: 'types.SimpleNamespace' object has no attribute 'retinue_coverage'` |
| 20 | `anomalon/omega_engine/pfp/tests/demo_004/f_program_synthesis/c057_sorting_network_synthesis/tests/test_c057_unknown_and_trivial_responders.py` | `FAIL_ASSERTION` | 7 | `AssertionError: assert 128 == 64` |
| 21 | `omega_engine_woland/tests/research/test_http_ingress_limits.py` | `WINDOWS_ONLY_ISSUE` | 7 | `AttributeError: 'ProactorEventLoop' object has no attribute '_ssock'` |
| 22 | `omega_engine_woland/tests/research/test_oears_host_s3_api.py` | `WINDOWS_ONLY_ISSUE` | 7 | `AttributeError: 'ProactorEventLoop' object has no attribute '_ssock'` |
| 23 | `omega_engine_woland/tests/test_teamwork_continuation.py` | `FAIL_ASSERTION` | 5 | `assert 11 == 10` |
| 24 | `omega_engine_woland/tests/test_graph_replay.py` | `NEEDS_HOST` | 5 | `FileNotFoundError: [Errno 2] No such file or directory: '<basetemp>//test_mutating_any_persisted_f` |
| 25 | `omega_engine_woland/tests/research/test_oears_host_scale_005_s3_multi_job_isolation.py` | `FAIL_ASSERTION` | 5 | `RuntimeError: CLOUD_KILL_DISPATCHER_PORT_UNREGISTERED: cloud kill dispatcher port not registered` |
| 26 | `omega_engine_woland/tests/test_teamwork_checked_query.py` | `NEEDS_HOST` | 4 | `ValueError: DDC_PROGRAM_PERSIST_FAILED: HOST_BINARY_NOT_FOUND: OMEGA_SYMBOL_GAME_HOST is set but does not point at a file` |
| 27 | `omega_engine_woland/tests/test_teamwork_ddc_host.py` | `WINDOWS_ONLY_ISSUE` | 4 | `PermissionError: [Errno 13] Permission denied on Windows directory read_bytes() for 'intelligence_community/woland/runs/.../mam'` |
| 28 | `omega_engine_woland/tests/test_skill_work_status.py` | `WINDOWS_ONLY_ISSUE` | 4 | `PermissionError: [Errno 13] Permission denied on Windows directory read_bytes() for 'intelligence_community/woland/runs/.../mam'` |
| 29 | `omega_engine_woland/tests/test_report_learning.py` | `FAIL_ASSERTION` | 4 | `ValueError: Invalid locator mode: 'new_file'. Must be one of ['insert_after', 'insert_before', 'replace']` |
| 30 | `omega_engine_woland/tests/research/test_oears_host_scale_002_s3_live_residual.py` | `FAIL_ASSERTION` | 4 | `RuntimeError: CLAIM_QUEUE_PORT_UNREGISTERED: claim queue port not registered` |

### Remaining Failure Clusters

1. **Remaining `demo_004` Judge Packet & Optional Dependency Collection Errors (`IMPORT_ERROR`, 58 modules):** 56 modules in `anomalon/omega_engine/pfp/tests` (32 `demo_004` files importing `omega_engine_projects`, 15 `c025`/`c026`/`c027` `judge_packet/checkers/*.py` modules using relative imports beyond the top-level package, 4 `level_engine/checkers/*.py` CLI scripts reading `sys.stdin` at module top level, 2 `c023` generator scripts importing `reference_solver`, 1 `c057/judge_packet/generate_mutations.py` raising `FileNotFoundError` at top-level import, `test_matrix_ownership.py` importing `setuptools`, and `test_openrouter_seat_gateway_adversarial.py` importing `hypothesis`) and 2 modules in `omega_engine_woland` (`test_retired_facade_removed.py` hitting a `RecursionError` in `omega_engine_woland/domain/__init__.py:__getattr__` for `stage_contracts`, and `test_coda_hypothesis_fuzzing.py` importing `hypothesis`) fail at collection.
2. **Pinned Vendor & Secondary Host Fixtures (`NEEDS_HOST`, 15 modules):** 10 modules under `anomalon/omega_engine/pfp/tests/level_engine/*` refuse with `PINNED_VENDOR_UNAVAILABLE` when the external pinned vendor tree is absent; in `omega_engine_woland`, `test_teamwork_checked_query.py` hardcodes `target/potato_tomato_native/debug/omega_symbol_game.exe`, `test_teamwork_cleanup.py` requires `OMEGA_INTELLIGENCE_TEST_HOST_SHA256`, `test_lean4_dual_witness_cross_verification.py` invokes `lake env lean`, `test_graph_replay.py` reports `GRAPH_HOST_UNAVAILABLE` on legacy `dda_actions.jsonl`/`novella.md` fixtures, and `test_teamwork_pilot035_gates.py` requires a certificate fixture.
3. **Windows Event Loop & Directory Read Assumptions (`WINDOWS_ONLY_ISSUE`, 5 modules):** `test_http_ingress_limits.py`, `test_http_pfp_boundary.py`, and `test_oears_host_s3_api.py` fail in `ProactorEventLoop` creation when `socket.socket.connect` is blocked on Windows (`AttributeError: 'ProactorEventLoop' object has no attribute '_ssock'`); `test_skill_work_status.py` and `test_teamwork_ddc_host.py` encounter `PermissionError: [Errno 13]` when calling `read_bytes()` on a directory entry (`mam`) on Windows (`test_local_process_sandbox.py` now passes 29/29 with `OMEGA_SANDBOX_HOST` configured).
4. **Multi-Turn Subprocess Overhead (`TIMEOUT`, 4 modules):** `test_teamwork_pfp.py`, `test_teamwork_plain_digestion.py`, and `test_teamwork_semantic_review.py` in `omega_engine_woland`, plus `test_woland_challenge_route.py` in `anomalon/omega_engine/pfp/tests` (whose 17 multi-round native challenge route tests now execute after `#1504` fixed its missing contract path), exceed the 300-second per-module timeout on Windows due to cumulative native subprocess invocations across multi-turn loops.

## 4. Heuristic Rust Mapping Candidates

Across the 1,809 rows, **1,215** contain a non-`none` `rust_twin` label. These are heuristic search candidates and do not establish symbol-level implementation or behavior parity.

| Reported Rust Candidate (`crate::module`) | Module Count |
|---|---:|
| `omega_homology::cochain` | 301 |
| `omega_quantum::stabilizer` | 279 |
| `omega_woland::providers` | 118 |
| `omega_woland::ledger` | 76 |
| `omega_symbol_game_runtime::evaluator` | 72 |
| `omega_woland::custody` | 63 |
| `omega_normal_forms::engine` | 58 |
| `omega_symbol_game_runtime::cochain` | 34 |
| `omega_solvers::combinatorial` | 31 |
| `omega_symbol_game_runtime::rewriting` | 22 |
| `omega_woland::specialization` | 21 |
| `omega_epistemic_immune_system::admission` | 17 |
| `omega_woland::stage` | 17 |
| `omega_symbol_game::host` | 15 |
| `omega_symbol_game::woland_support` | 14 |
| `omega_symbol_game_runtime::stabilizer` | 13 |
| `omega_certifiers::meron_certificate` | 12 |
| `omega_wdp::sql_normal_form` | 10 |
| `omega_symbol_game_runtime::code_change` | 8 |
| `omega_woland::council` | 5 |
| `omega_woland::primary_gates` | 5 |
| `omega_symbol_game::challenge` | 4 |
| `omega_symbol_game::epics::bytecode` | 4 |
| `omega_woland::stage::scheduler` | 3 |
| `omega_coda::pipeline` | 2 |
| `omega_woland::dialectic` | 2 |
| `omega_woland::teamwork::schedule` | 2 |
| `omega_woland::teamwork::yardstick` | 2 |
| `omega_woland::research_loop` | 1 |
| `omega_woland::stage::ddc` | 1 |
| `omega_woland::stage::evaluation` | 1 |
| `omega_woland::teamwork::adaptive_retinue` | 1 |
| `omega_woland::teamwork::operad_learning` | 1 |

### Representative Rust Mappings

| Module | Class | Reported Rust Candidate |
|---|---|---|
| `omega_engine_woland/tests/intelligence_mining/test_intelligence_miner.py` | `NOT_COLLECTED_BY_ROOT` | `omega_woland::custody` |
| `omega_engine_woland/tests/pilots/c059_sql_null_total_query_synthesis/tests/test_first_judge_ownership.py` | `NOT_COLLECTED_BY_ROOT` | `omega_woland::ledger` |
| `omega_engine_woland/tests/pilots/c059_sql_null_total_query_synthesis/tests/test_independent_judge_ownership.py` | `NOT_COLLECTED_BY_ROOT` | `omega_woland::ledger` |
| `omega_engine_woland/tests/pilots/c059_sql_null_total_query_synthesis/tests/test_null_boundaries.py` | `NOT_COLLECTED_BY_ROOT` | `omega_woland::ledger` |
| `omega_engine_woland/tests/pilots/c059_sql_null_total_query_synthesis/tests/test_result_bag_headings.py` | `NOT_COLLECTED_BY_ROOT` | `omega_woland::ledger` |
| `omega_engine_woland/tests/pilots/c059_sql_null_total_query_synthesis/tests/test_second_judge_heading_boundaries.py` | `NOT_COLLECTED_BY_ROOT` | `omega_woland::ledger` |
| `omega_engine_woland/tests/pilots/c059_sql_null_total_query_synthesis/tests/test_sql_read_boundary.py` | `NOT_COLLECTED_BY_ROOT` | `omega_woland::ledger` |
| `omega_engine_woland/tests/pilots/evidence/demo004_pfp_learning/live/c005_dev_typed_witness_v3/source_snapshot/omega_engine_education/pilots/demo_004/a_mechanism/c005_hosted_decode_controls/test_c005_bakeoff.py` | `NOT_COLLECTED_BY_ROOT` | `omega_symbol_game_runtime::evaluator` |
| `omega_engine_woland/tests/pilots/evidence/demo004_pfp_learning/live/c005_dev_typed_witness_v4/source_snapshot/omega_engine_education/pilots/demo_004/a_mechanism/c005_hosted_decode_controls/test_c005_bakeoff.py` | `NOT_COLLECTED_BY_ROOT` | `omega_symbol_game_runtime::evaluator` |
| `omega_engine_woland/tests/pilots/evidence/demo004_pfp_learning/live/c005_dev_typed_witness_v5/source_snapshot/omega_engine_education/pilots/demo_004/a_mechanism/c005_hosted_decode_controls/test_c005_bakeoff.py` | `NOT_COLLECTED_BY_ROOT` | `omega_symbol_game_runtime::evaluator` |
| `omega_engine_woland/tests/pilots/evidence/demo004_pfp_learning/live/c011_dev_baseline_v2/source_snapshot/omega_engine_education/pilots/demo_004/b_cohomology/c011_cycle_rank_ladder_coboundary_repair/judge_packet/mutation_suite/test_checker_mutations.py` | `NOT_COLLECTED_BY_ROOT` | `omega_homology::cochain` |
| `omega_engine_woland/tests/pilots/evidence/demo004_pfp_learning/live/c011_dev_typed_witness_v2/source_snapshot/omega_engine_education/pilots/demo_004/b_cohomology/c011_cycle_rank_ladder_coboundary_repair/judge_packet/mutation_suite/test_checker_mutations.py` | `NOT_COLLECTED_BY_ROOT` | `omega_homology::cochain` |
| `omega_engine_woland/tests/pilots/evidence/demo004_pfp_learning/live/c011_development_baseline_deepseek/source_snapshot/omega_engine_education/pilots/demo_004/b_cohomology/c011_cycle_rank_ladder_coboundary_repair/judge_packet/mutation_suite/test_checker_mutations.py` | `NOT_COLLECTED_BY_ROOT` | `omega_homology::cochain` |
| `omega_engine_woland/tests/pilots/evidence/demo004_pfp_learning/live/c011_development_typed_v2/source_snapshot/omega_engine_education/pilots/demo_004/b_cohomology/c011_cycle_rank_ladder_coboundary_repair/judge_packet/mutation_suite/test_checker_mutations.py` | `NOT_COLLECTED_BY_ROOT` | `omega_homology::cochain` |
| `omega_engine_woland/tests/pilots/evidence/demo004_pfp_learning/live/c011_held_out_transfer_v2/source_snapshot/omega_engine_education/pilots/demo_004/b_cohomology/c011_cycle_rank_ladder_coboundary_repair/judge_packet/mutation_suite/test_checker_mutations.py` | `NOT_COLLECTED_BY_ROOT` | `omega_homology::cochain` |
| `omega_engine_woland/tests/pilots/evidence/demo004_pfp_learning/live/c021_dev_baseline_v2/source_snapshot/omega_engine_education/pilots/demo_004/c_quantum/c021_q40_r/judge_packet/mutation_suite/test_checker_mutations.py` | `NOT_COLLECTED_BY_ROOT` | `omega_quantum::stabilizer` |
| `omega_engine_woland/tests/pilots/evidence/demo004_pfp_learning/live/c021_dev_baseline_v3/source_snapshot/omega_engine_education/pilots/demo_004/c_quantum/c021_q40_r/judge_packet/mutation_suite/test_checker_mutations.py` | `NOT_COLLECTED_BY_ROOT` | `omega_quantum::stabilizer` |
| `omega_engine_woland/tests/pilots/evidence/demo004_pfp_learning/live/c021_dev_typed_witness_v2/source_snapshot/omega_engine_education/pilots/demo_004/c_quantum/c021_q40_r/judge_packet/mutation_suite/test_checker_mutations.py` | `NOT_COLLECTED_BY_ROOT` | `omega_quantum::stabilizer` |
| `omega_engine_woland/tests/pilots/evidence/demo004_pfp_learning/live/c039_dev_baseline_v2/source_snapshot/omega_engine_education/pilots/demo_004/d_physics_mtheory/c039_lattice_z2_gauge_theory_gauss_law/judge_packet/mutation_suite/test_checker_mutations.py` | `NOT_COLLECTED_BY_ROOT` | `omega_symbol_game_runtime::stabilizer` |
| `omega_engine_woland/tests/pilots/evidence/demo004_pfp_learning/live/c039_dev_typed_witness_v2/source_snapshot/omega_engine_education/pilots/demo_004/d_physics_mtheory/c039_lattice_z2_gauge_theory_gauss_law/judge_packet/mutation_suite/test_checker_mutations.py` | `NOT_COLLECTED_BY_ROOT` | `omega_symbol_game_runtime::stabilizer` |
| `omega_engine_woland/tests/pilots/evidence/demo004_pfp_learning/live/c039_dev_typed_witness_v3/source_snapshot/omega_engine_education/pilots/demo_004/d_physics_mtheory/c039_lattice_z2_gauge_theory_gauss_law/judge_packet/mutation_suite/test_checker_mutations.py` | `NOT_COLLECTED_BY_ROOT` | `omega_symbol_game_runtime::stabilizer` |
| `omega_engine_woland/tests/pilots/evidence/pfp_ownership_migration_20261012/frozen_sources/omega_engine_education/pfp/tests/test_pilot_runner.py` | `NOT_COLLECTED_BY_ROOT` | `omega_woland::ledger` |
| `omega_engine_woland/tests/pilots/evidence/test_paper021_capture_custody.py` | `NOT_COLLECTED_BY_ROOT` | `omega_woland::custody` |
| `omega_engine_woland/tests/pilots/pilot_0000033/tests/test_sn09_budget_dependency.py` | `NOT_COLLECTED_BY_ROOT` | `omega_woland::ledger` |
| `omega_engine_woland/tests/pilots/pilot_0000033/tests/test_sn09_budget_extra.py` | `NOT_COLLECTED_BY_ROOT` | `omega_woland::ledger` |
| `omega_engine_woland/tests/pilots/pilot_0000042/tests/hodge/test_quiz11_hodge.py` | `NOT_COLLECTED_BY_ROOT` | `omega_homology::cochain` |
| `omega_engine_woland/tests/pilots/pilot_0000046/tests/hodge_companion/test_pilot_0000046_hodge_companion.py` | `FAIL_ASSERTION` | `omega_homology::cochain` |
| `omega_engine_woland/tests/pilots/pilot_0000047/tests/typed_engine/test_new001_typed_engine.py` | `FAIL_ASSERTION` | `omega_woland::custody` |
| `omega_engine_woland/tests/pilots/pilot_0000049/tests/repair/test_pilot24_bounded_repair.py` | `NOT_COLLECTED_BY_ROOT` | `omega_symbol_game::epics::bytecode` |
| `omega_engine_woland/tests/pilots/pilot_0000050/tests/templates/test_pilot25_templates.py` | `NOT_COLLECTED_BY_ROOT` | `omega_symbol_game::epics::bytecode` |
| `omega_engine_woland/tests/pilots/pilot_0000188/misc/retired_dossier_trials_runner_v1/test_campaign.py` | `NOT_COLLECTED_BY_ROOT` | `omega_woland::custody` |
| `omega_engine_woland/tests/pilots/replay_runners/dossier_capsules/test_campaign.py` | `FAIL_ASSERTION` | `omega_woland::custody` |
| `omega_engine_woland/tests/providers/test_alpha_notebook_transport.py` | `PASS` | `omega_woland::providers` |
| `omega_engine_woland/tests/providers/test_anthropic_bounded.py` | `PASS` | `omega_woland::providers` |
| `omega_engine_woland/tests/providers/test_anthropic_cached_bounded.py` | `PASS` | `omega_woland::providers` |
| `omega_engine_woland/tests/providers/test_backend_pfp_boundary.py` | `PASS` | `omega_woland::providers` |
| `omega_engine_woland/tests/providers/test_bounded_url_owner.py` | `PASS` | `omega_woland::providers` |
| `omega_engine_woland/tests/providers/test_budget.py` | `PASS` | `omega_woland::providers` |
| `omega_engine_woland/tests/providers/test_call_site_historical_contexts.py` | `PASS` | `omega_woland::providers` |
| `omega_engine_woland/tests/providers/test_completion_contracts.py` | `PASS` | `omega_woland::ledger` |

## 5. Skipped `*/evidence/*` and Retired Runner Files

- `omega_engine_woland/evidence/provider_review_repair_20261010/run_mutations.py` (under */evidence/* directory)
- `omega_engine_woland/tests/pilots/evidence/demo004_pfp_learning/live/c005_dev_typed_witness_v3/source_snapshot/omega_engine_education/pilots/demo_004/a_mechanism/c005_hosted_decode_controls/run_woland_bakeoff.py` (under */evidence/* directory)
- `omega_engine_woland/tests/pilots/evidence/demo004_pfp_learning/live/c005_dev_typed_witness_v3/source_snapshot/omega_engine_education/pilots/demo_004/a_mechanism/c005_hosted_decode_controls/test_c005_bakeoff.py` (under */evidence/* directory)
- `omega_engine_woland/tests/pilots/evidence/demo004_pfp_learning/live/c005_dev_typed_witness_v4/source_snapshot/omega_engine_education/pilots/demo_004/a_mechanism/c005_hosted_decode_controls/run_woland_bakeoff.py` (under */evidence/* directory)
- `omega_engine_woland/tests/pilots/evidence/demo004_pfp_learning/live/c005_dev_typed_witness_v4/source_snapshot/omega_engine_education/pilots/demo_004/a_mechanism/c005_hosted_decode_controls/test_c005_bakeoff.py` (under */evidence/* directory)
- `omega_engine_woland/tests/pilots/evidence/demo004_pfp_learning/live/c005_dev_typed_witness_v5/source_snapshot/omega_engine_education/pilots/demo_004/a_mechanism/c005_hosted_decode_controls/run_woland_bakeoff.py` (under */evidence/* directory)
- `omega_engine_woland/tests/pilots/evidence/demo004_pfp_learning/live/c005_dev_typed_witness_v5/source_snapshot/omega_engine_education/pilots/demo_004/a_mechanism/c005_hosted_decode_controls/test_c005_bakeoff.py` (under */evidence/* directory)
- `omega_engine_woland/tests/pilots/evidence/demo004_pfp_learning/live/c011_dev_baseline_v2/source_snapshot/omega_engine_education/pilots/demo_004/b_cohomology/c011_cycle_rank_ladder_coboundary_repair/judge_packet/mutation_suite/test_checker_mutations.py` (under */evidence/* directory)
- `omega_engine_woland/tests/pilots/evidence/demo004_pfp_learning/live/c011_dev_typed_witness_v2/source_snapshot/omega_engine_education/pilots/demo_004/b_cohomology/c011_cycle_rank_ladder_coboundary_repair/judge_packet/mutation_suite/test_checker_mutations.py` (under */evidence/* directory)
- `omega_engine_woland/tests/pilots/evidence/demo004_pfp_learning/live/c011_development_baseline_deepseek/source_snapshot/omega_engine_education/pilots/demo_004/b_cohomology/c011_cycle_rank_ladder_coboundary_repair/judge_packet/mutation_suite/test_checker_mutations.py` (under */evidence/* directory)
- `omega_engine_woland/tests/pilots/evidence/demo004_pfp_learning/live/c011_development_typed_v2/source_snapshot/omega_engine_education/pilots/demo_004/b_cohomology/c011_cycle_rank_ladder_coboundary_repair/judge_packet/mutation_suite/test_checker_mutations.py` (under */evidence/* directory)
- `omega_engine_woland/tests/pilots/evidence/demo004_pfp_learning/live/c011_held_out_transfer_v2/source_snapshot/omega_engine_education/pilots/demo_004/b_cohomology/c011_cycle_rank_ladder_coboundary_repair/judge_packet/mutation_suite/test_checker_mutations.py` (under */evidence/* directory)
- `omega_engine_woland/tests/pilots/evidence/demo004_pfp_learning/live/c021_dev_baseline_v2/source_snapshot/omega_engine_education/pilots/demo_004/c_quantum/c021_q40_r/judge_packet/mutation_suite/test_checker_mutations.py` (under */evidence/* directory)
- `omega_engine_woland/tests/pilots/evidence/demo004_pfp_learning/live/c021_dev_baseline_v3/source_snapshot/omega_engine_education/pilots/demo_004/c_quantum/c021_q40_r/judge_packet/mutation_suite/test_checker_mutations.py` (under */evidence/* directory)
- `omega_engine_woland/tests/pilots/evidence/demo004_pfp_learning/live/c021_dev_typed_witness_v2/source_snapshot/omega_engine_education/pilots/demo_004/c_quantum/c021_q40_r/judge_packet/mutation_suite/test_checker_mutations.py` (under */evidence/* directory)
- `omega_engine_woland/tests/pilots/evidence/demo004_pfp_learning/live/c039_dev_baseline_v2/source_snapshot/omega_engine_education/pilots/demo_004/d_physics_mtheory/c039_lattice_z2_gauge_theory_gauss_law/judge_packet/mutation_suite/test_checker_mutations.py` (under */evidence/* directory)
- `omega_engine_woland/tests/pilots/evidence/demo004_pfp_learning/live/c039_dev_typed_witness_v2/source_snapshot/omega_engine_education/pilots/demo_004/d_physics_mtheory/c039_lattice_z2_gauge_theory_gauss_law/judge_packet/mutation_suite/test_checker_mutations.py` (under */evidence/* directory)
- `omega_engine_woland/tests/pilots/evidence/demo004_pfp_learning/live/c039_dev_typed_witness_v3/source_snapshot/omega_engine_education/pilots/demo_004/d_physics_mtheory/c039_lattice_z2_gauge_theory_gauss_law/judge_packet/mutation_suite/test_checker_mutations.py` (under */evidence/* directory)
- `omega_engine_woland/tests/pilots/evidence/demo004_pfp_learning/live/c050_dev_baseline_v2/source_snapshot/omega_engine_education/pilots/demo_004/e_formal_math/c050_equational_theorem_proving/run_c050_matrix.py` (under */evidence/* directory)
- `omega_engine_woland/tests/pilots/evidence/demo004_pfp_learning/live/c050_dev_typed_witness_v2/source_snapshot/omega_engine_education/pilots/demo_004/e_formal_math/c050_equational_theorem_proving/run_c050_matrix.py` (under */evidence/* directory)
- `omega_engine_woland/tests/pilots/evidence/demo004_pfp_learning/live/c050_dev_typed_witness_v3/source_snapshot/omega_engine_education/pilots/demo_004/e_formal_math/c050_equational_theorem_proving/run_c050_matrix.py` (under */evidence/* directory)
- `omega_engine_woland/tests/pilots/evidence/demo004_pfp_learning/live/c055_dev_baseline_v2/source_snapshot/omega_engine_education/pilots/demo_004/f_program_synthesis/c055_assignment_with_potentials/run_c055_matrix.py` (under */evidence/* directory)
- `omega_engine_woland/tests/pilots/evidence/demo004_pfp_learning/live/c055_dev_typed_witness_v2/source_snapshot/omega_engine_education/pilots/demo_004/f_program_synthesis/c055_assignment_with_potentials/run_c055_matrix.py` (under */evidence/* directory)
- `omega_engine_woland/tests/pilots/evidence/demo004_pfp_learning/live/c055_dev_typed_witness_v5/source_snapshot/omega_engine_education/pilots/demo_004/f_program_synthesis/c055_assignment_with_potentials/run_c055_matrix.py` (under */evidence/* directory)
- `omega_engine_woland/tests/pilots/evidence/pfp_ownership_migration_20261012/frozen_sources/omega_engine_education/pfp/infrastructure/po035/test_fixtures.py` (under */evidence/* directory)
- `omega_engine_woland/tests/pilots/evidence/pfp_ownership_migration_20261012/frozen_sources/omega_engine_education/pfp/tests/test_pilot_runner.py` (under */evidence/* directory)
- `omega_engine_woland/tests/pilots/evidence/retired_type_ingress/type_ingress.py` (retired runner/helper module)
- `omega_engine_woland/tests/pilots/evidence/test_paper021_capture_custody.py` (under */evidence/* directory)
- `omega_engine_woland/tests/pilots/pilot_0000001/misc/retired_mode_trials_runner_v1/__init__.py` (retired runner/helper module)
- `omega_engine_woland/tests/pilots/pilot_0000001/misc/retired_mode_trials_runner_v1/execute.py` (retired runner/helper module)
- `omega_engine_woland/tests/pilots/pilot_0000001/misc/retired_mode_trials_runner_v1/kernels.py` (retired runner/helper module)
- `omega_engine_woland/tests/pilots/pilot_0000001/misc/retired_mode_trials_runner_v1/live_dispatch.py` (retired runner/helper module)
- `omega_engine_woland/tests/pilots/pilot_0000001/misc/retired_mode_trials_runner_v1/packet.py` (retired runner/helper module)
- `omega_engine_woland/tests/pilots/pilot_0000001/misc/retired_mode_trials_runner_v1/trials_01_12.py` (retired runner/helper module)
- `omega_engine_woland/tests/pilots/pilot_0000001/misc/retired_mode_trials_runner_v1/trials_13_25.py` (retired runner/helper module)
- `omega_engine_woland/tests/pilots/pilot_0000188/misc/retired_dossier_trials_runner_v1/__init__.py` (retired runner/helper module)
- `omega_engine_woland/tests/pilots/pilot_0000188/misc/retired_dossier_trials_runner_v1/cases.py` (retired runner/helper module)
- `omega_engine_woland/tests/pilots/pilot_0000188/misc/retired_dossier_trials_runner_v1/checking.py` (retired runner/helper module)
- `omega_engine_woland/tests/pilots/pilot_0000188/misc/retired_dossier_trials_runner_v1/learn.py` (retired runner/helper module)
- `omega_engine_woland/tests/pilots/pilot_0000188/misc/retired_dossier_trials_runner_v1/metadata.py` (retired runner/helper module)
- `omega_engine_woland/tests/pilots/pilot_0000188/misc/retired_dossier_trials_runner_v1/prepare.py` (retired runner/helper module)
- `omega_engine_woland/tests/pilots/pilot_0000188/misc/retired_dossier_trials_runner_v1/publish.py` (retired runner/helper module)
- `omega_engine_woland/tests/pilots/pilot_0000188/misc/retired_dossier_trials_runner_v1/run.py` (retired runner/helper module)
- `omega_engine_woland/tests/pilots/pilot_0000188/misc/retired_dossier_trials_runner_v1/test_campaign.py` (retired runner)

## 6. Artifact Summary

1. **What it supports:** An empirical per-module execution census of all 1,809 tracked Python files under `omega_engine_woland/**/test_*.py` (330) and `anomalon/omega_engine/pfp/tests/**/*.py` (1,479) at `b5e905991e` with `OMEGA_SYMBOL_GAME_HOST` and `OMEGA_SANDBOX_HOST` configured, offline socket/HTTP guards active, and per-module `exit_code`, `output_sha256`, and `source_sha256` digests recorded in `census.json`.
2. **What it does not support:** Does not exercise live external LLM endpoints, external pinned vendor checkouts (`PINNED_VENDOR_UNAVAILABLE`), or POSIX-only event-loop socketpairs under unconditional `socket.socket.connect` blocking, and does not establish behavioral equivalence between Python modules and heuristic `rust_twin` candidates.
3. **Narrowest defensible claim:** At commit `b5e905991ebad9fee85779ae19171e98ac21e134`, isolated per-module pytest execution on Windows with release native binaries (`omega_symbol_game.exe` and `omega-sandbox-run.exe`) and offline network guards partitions the 1,809 in-scope files into `416` `PASS`, `1,232` `NOT_COLLECTED_BY_ROOT`, `58` `IMPORT_ERROR`, `68` `FAIL_ASSERTION`, `15` `NEEDS_HOST`, `11` `NEEDS_NETWORK_OR_KEY`, `5` `WINDOWS_ONLY_ISSUE`, and `4` `TIMEOUT`.
4. **Next test needed:** Remediate the remaining 56 `anomalon/omega_engine/pfp/tests` `IMPORT_ERROR` modules (`omega_engine_projects` imports, `c025`–`c027` relative checker imports, top-level `sys.stdin` checker scripts, and optional `hypothesis`/`setuptools` dependencies) and the 2 `omega_engine_woland` `IMPORT_ERROR` modules (`stage_contracts` `__getattr__` recursion in `omega_engine_woland/domain/__init__.py` and `hypothesis` in `test_coda_hypothesis_fuzzing.py`), then re-run the `IMPORT_ERROR` and `FAIL_ASSERTION` cohorts.
