# Woland binding

AuthorityEffect: None. Anomalon paths below were checked at `604da6b3` (`origin/main` for this sprint). The plan pin was `10089f17d`. Paths are code spans, not links. A checker verdict is not a mandate.

| Cogwar object | Anomalon path | Role | Status |
|---|---|---|---|
| v2 action-set owner | `omega_engine/crates_rs/omega_wdp/src/action_observation.rs` | `solve`, `verify`, `initial_stalled`, `digest` | live owner; read only from this sprint |
| focused host | `omega_engine/crates_rs/omega_wdp_action_host/src/main.rs` | compiles the owner by `#[path]` at line 1 | live |
| P4 caller | `omega_engine_applications/wdp_products/p4_observation_budget/adapter.py:43` and `action_native.py:40` | `plan_actions`; `NativeActionHost` | live caller |
| cognitive caller | `omega_engine_cognitive_operations/use_cases/observation_budget_planner.py:21` and `infrastructure/wdp_observation_budget_adapter.py:32` | `ActionObservationRequest`; `WdpObservationBudgetAdapter` | live caller |
| caller tests | `omega_engine_cognitive_operations/tests/test_action_observation_native.py` | ACT-05 costs 1 and 11 already asserted | live |
| Woland checker seam | `omega_woland/src/checker_ports.rs:14` (`CandidateCheckerPort`) and `evidence.rs:290` (`CheckerVerdict`) | port and verdict | live |
| action-set checker | `omega_woland/src/action_observation_checker.rs` | `ActionObservationChecker` over the v2 owner | landed by wo_008 |
| Woland status word | `omega_woland/src/authorization.rs:473` | `CHECK_PASSED` (plan cited `:446` at `10089f17d`) | live |
| model channel | `omega_woland/src/pfp_gateway.rs` | PFP task turns; not a cogwar council | live, not this ledger |
| institution forces kernel | `omega_wdp/src/institution.rs` | mirrors 19L57G1 Lean, not this repository's reserve ledger | different object |

## Same name, different object

`omega_woland/src/council.rs` assembles the Master and Margarita scene council. `omega_woland/src/ledger.rs` is a JSONL call ledger. Neither is a cogwar council or an institution ledger.

`dag/derivations/institutional_decisions/fixtures/institution_cases.json` (`institution-ledger/1`) is the deleted Python suite's input. It has no reader on this tree. It is historical.

## Vocabulary

D-wo_008-1, option A. No rename.

| Word | Meaning |
|---|---|
| Woland `CHECK_PASSED` | cogwar `evaluated`: reserve verdict `supported`, or a v2 certificate that `verify` accepts with status `certified_actionable` |
| cogwar `authorized` | `CHECK_PASSED` and a caller mandate |
| Woland mandate | never supplied. `AuthorityEffect: None` |

`ACCEPTED` from `ActionObservationChecker` lets Act VII report `CHECK_PASSED`. It does not grant a mandate.

The reserve suite has no anomalon evaluator. A reserve receipt that reaches Woland is `NOT_MEASURED`.

## Frozen live harnesses

These 15 files are frozen historical runs. They are outside any Woland path. They have no PFP envelope. Do not rerun them and do not route them.

- `documentation/councils_and_sf86_stats/council_llm_harness.py`
- `documentation/councils_and_sf86_stats/run_live_paraphrase_study.py`
- `documentation/councils_and_sf86_stats/test_council_llm_harness.py`
- `runs/observer_context_2026-11-15/astra_rank.py`
- `runs/observer_context_2026-11-15/astra_review.py`
- `runs/observer_context_2026-11-15/fable_rank.py`
- `runs/observer_context_2026-11-15/opus_batch.py`
- `runs/observer_context_2026-11-15/probe_anthropic_balance.py`
- `runs/observer_context_2026-11-15/reading_batch.py`
- `runs/observer_context_2026-11-15/reading_wave2.py`
- `runs/observer_context_2026-11-15/reading_wave3.py`
- `runs/observer_context_2026-11-15/sonnet_attempts.py`
- `runs/observer_context_2026-11-15/watch_astra_response.py`
- `runs/observer_context_2026-11-15/watch_astra_review.py`
- `runs/observer_context_2026-11-15/watch_reading_batch.py`

Gating and non-gating checks are listed in `documentation/programme/woland_acceptance.json`.
