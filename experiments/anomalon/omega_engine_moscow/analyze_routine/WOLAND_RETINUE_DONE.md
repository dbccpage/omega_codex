# Woland Retinue Done

**AuthorityEffect:** None.  
**status:** The registered offline commands passed. This file is not a committed-source W-RUN certificate. Later waves stay closed.  
Writing this file does not authorize a sprint.

The test registry is [`WOLAND_RETINUE_TEST_PLAN.json`](WOLAND_RETINUE_TEST_PLAN.json). A test that is not in that file does not exist for a later sprint. Pytest files and Rust tests are added only when a sprint for that `wave_id` is named.

`MATRYOSHKA_PLAN.md` stays the invariant source. This file replaces its wave schedule.

## What a later sprint may do

A sprint starts only when Jeremy names one `wave_id`. One wave per session. The wave then:

1. Reads only the paths on its input list.
2. Adds or repairs tests in `WOLAND_RETINUE_TEST_PLAN.json` for that `wave_id` only.
3. Runs only those tests. Repair until every test on that wave is `passing`, or set the blocked test to `blocked` and stop.
4. Archives a path only when the wave has at least one test, every test on that wave is `passing`, and the path is in that wave's allowed-archive list. A wave with no test rows authorizes no archive. `archive_unlocks` on a single test is not enough.
5. Stops. The next `wave_id` stays closed.

Surviving code is `src/rust/omega_engine/woland_v013` until a later wave says otherwise. `woland_v013` is the single maintained implementation of the v001–v012 contracts. `--compat v001` through `--compat v012` select the historical command set.

## Binding rules carried forward

These stay as written in `MATRYOSHKA_PLAN.md`. This file does not restate them loosely.

- Report source coverage, faithful recovery, and operational readiness separately.
- `M-01` through `M-08`.
- `woland/002_first_consolidation.md` and `woland/003_kwik_kwio_and_matryoshka_design.md` stay outside extraction. They are compared only after the fact.
- `IG-10` (Bezdomny to Woland) against `payload_contract.py` is the first end-to-end acceptance case. Its four mutation controls are a one-byte candidate edit, an omitted receipt, a `PASS` assertion substitute, and a dropped summary field.
- No external model call unless the named sprint card says so. The default is none.

A version after v013 is added only when that wave record answers four questions: which obstruction stops a specified run, which new operation addresses it, which positive example now succeeds, and which near miss is rejected. `anomalon/omega_engine/woland_versions/roadmap_v004_v100.md` already states that rule. This ledger does not pre-assign v014 through v100, and it does not contain empty waves to reach 500.

The ledger grows in only two ways, and both edits happen in this file and in the JSON together before anyone runs them: a wave whose inputs cannot be tested in one session is split, or a new version answers the four questions.

## Forbidden in every wave

- Do not archive a path that the wave card does not list.
- Do not repeat the `live_remainder_20261213` bulk move.
- Do not treat a distillation JSON file as a finished Woland.
- Do not delete `anomalon/omega_engine`, `src/rust/omega_engine`, or `.agents`.
- Do not open the next `wave_id`.
- Do not add a version after v013 unless the four questions are answered in the wave record.
- Do not mark a test `passing` without running its `command` in that sprint.

## Custody already on disk

These moves happened before this plan existed. They are not completed waves.

| Location | What it is |
|---|---|
| `_archive/wave0_v13` | 5 Wave 0 Moscow docs. |
| `_archive/retinue_woland_v13` | 77 retinue files. The retinue tests are not written. |
| `_archive/wave1_v13` | 4,363 files from a distillation run. |
| `_archive/wave2_v13` | 10,613 files from a distillation run. |
| `_archive/live_remainder_20261213` | 31,488 files. Byte custody only. `run_completeness` is `NOT_A_DISTILLATION`. `pfp`, `symbol_game`, and `agents` had no Wave 3 distillation. |

`analyze_routine/` and `tests/` stayed live. The historical version trees stayed live.

## How a historical crate is archived

`W-001` through `W-012` may archive `anomalon/omega_engine/woland_v00N` and `src/rust/omega_engine/woland_v00N` only when both of these are `passing` on that wave: the behavior on the original crate, and the same behavior on `woland_v013 --compat v00N`. If v013 does not carry the behavior, the wave ports it or writes an explicit drop with the near-miss test. It does not archive over the gap.

`W-013` is not an archive candidate.

Family waves `W-016` through `W-029` do not unlock a new move. Their files are already under `_archive`. A sprint that needs a smaller pack writes the split into this ledger first and lists the concrete paths there. Until that split exists, those waves have an empty allowed-archive list.

## Wave ledger

| wave_id | Title | Status | Inputs | Allowed archive after every test on the wave is `passing` |
|---|---|---|---|---|
| W-RUN | Distillation runner already on disk | offline scope is not a clean-checkout certificate; live unauthorized; archive unauthorized; next wave_id stays closed | `src/omega_engine/woland`, `analyze_routine/matryoshka_distill.py`, `tests/test_matryoshka_distill_v12.py` | none |
| W-000 | Wave 0 calibration docs | custody done; re-test only | `_archive/wave0_v13` | none; do not move again |
| W-001 | v001 canon, mine, pattern, receipt | not started | `anomalon/omega_engine/woland_v001`, `src/rust/omega_engine/woland_v001` | those two directories |
| W-002 | v002 integer budget at spend 0 | not started | `anomalon/omega_engine/woland_v002`, `src/rust/omega_engine/woland_v002` | those two directories |
| W-003 | v003 eight-letter tape | not started | `anomalon/omega_engine/woland_v003`, `src/rust/omega_engine/woland_v003` | those two directories |
| W-004 | v004 two-signal quarantine | not started | `anomalon/omega_engine/woland_v004`, `src/rust/omega_engine/woland_v004` | those two directories |
| W-005 | v005 genome id | not started | `anomalon/omega_engine/woland_v005`, `src/rust/omega_engine/woland_v005` | those two directories |
| W-006 | v006 one Lean `import Init` snippet | not started | `anomalon/omega_engine/woland_v006`, `src/rust/omega_engine/woland_v006` | those two directories |
| W-007 | v007 local Symbol Game shell | not started | `anomalon/omega_engine/woland_v007`, `src/rust/omega_engine/woland_v007` | those two directories |
| W-008 | v008 twenty-two ordered seats | not started | `anomalon/omega_engine/woland_v008`, `src/rust/omega_engine/woland_v008` | those two directories |
| W-009 | v009 discharge, build, enlarge, refuse | not started | `anomalon/omega_engine/woland_v009`, `src/rust/omega_engine/woland_v009` | those two directories |
| W-010 | v010 adjacent label collapse | not started | `anomalon/omega_engine/woland_v010`, `src/rust/omega_engine/woland_v010` | those two directories |
| W-011 | v011 template-aware mine | not started | `anomalon/omega_engine/woland_v011`, `src/rust/omega_engine/woland_v011` | those two directories |
| W-012 | v012 catalog registration | not started | `anomalon/omega_engine/woland_v012`, `src/rust/omega_engine/woland_v012` | those two directories |
| W-013 | v013 surviving code and compat profiles | not an archive candidate | `src/rust/omega_engine/woland_v013` | none |
| W-014 | version roadmap and NEXT-W-1 notes | not started | `anomalon/omega_engine/woland_versions` | that directory |
| W-015 | retinue inventory | archived ahead of its tests | `wolands_retinue.yaml`, `gates/gate_register.yaml`, `scenes/`, `_archive/retinue_woland_v13` | none until the tests exist and pass; no further move in this plan |
| W-016 | Moscow `woland` family | input warehouse | prefixes `woland/` under `_archive/wave1_v13`, `_archive/wave2_v13`, and `_archive/live_remainder_20261213` | none until a split lists concrete paths |
| W-017 | Moscow `omega_engine` family | input warehouse | prefixes `omega_engine/` under those three archives | none until a split lists concrete paths |
| W-018 | Moscow `os` family | input warehouse | prefixes `os/` under those three archives | none until a split lists concrete paths |
| W-019 | Moscow `cogops` family | input warehouse | prefixes `cogops/` under those three archives | none until a split lists concrete paths |
| W-020 | Moscow `pciv` family | input warehouse | prefixes `pciv/` under those three archives | none until a split lists concrete paths |
| W-021 | Moscow `eis` family | input warehouse | prefixes `eis/` under those three archives | none until a split lists concrete paths |
| W-022 | Moscow `operads` family | input warehouse | prefixes `operads/` under those three archives | none until a split lists concrete paths |
| W-023 | Moscow `anacouncils` family | input warehouse | prefixes `anacouncils/` under those three archives | none until a split lists concrete paths |
| W-024 | Moscow `govt` family | input warehouse | prefixes `govt/` under those three archives | none until a split lists concrete paths |
| W-025 | Moscow `operations` family | input warehouse | prefixes `operations/` under those three archives | none until a split lists concrete paths |
| W-026 | Moscow `applications` family | input warehouse | prefixes `applications/` under those three archives | none until a split lists concrete paths |
| W-027 | Moscow `pfp` family | input warehouse; no distillation | prefixes `pfp/` under those three archives | none until a split lists concrete paths |
| W-028 | Moscow `symbol_game` family | input warehouse; no distillation | prefixes `symbol_game/` under those three archives | none until a split lists concrete paths |
| W-029 | Moscow `agents` family | input warehouse; no distillation | prefixes `agents/` under those three archives | none until a split lists concrete paths |

Stop line for every row: stop. Do not open the next `wave_id`.

## Mechanisms the version waves must pin

The wording comes from the crate comments and from `woland_versions/roadmap_v004_v100.md`. A sprint that finds the crate and this paragraph disagree stops and records the disagreement. It does not pick a winner silently.

- **W-001.** Seven response colours stay distinct. `mine-operads` accepts `traces` alone. The key `prompt_template_id` is refused. Stages are `INTAKE`, `PROPOSE`, `CHECK`, `CRITIQUE`, `INTEGRATE`, `MINE`, `SEAL`.
- **W-002.** Three budget states at integer spend 0. `PreflightRefused` spends 0 and releases the reservation. `OutcomeUnknown` keeps the reservation and refuses a refund. `Settled` records observed spend, and this version requires that spend to be 0. Paid dispatch stays off.
- **W-003.** The tape alphabet is `E`, `R`, `C`, `I`, `Λ`, `D`, `M`, `T`. The string `CP` is refused before a tape id is made. A stage name, a seat, and a gate id are not letters.
- **W-004.** Two-signal quarantine. Signal 2 alone does not select a lockdown. Status stays `CANDIDATE`.
- **W-005.** One genome id, no self-edge, retrieved precedent at causal weight zero.
- **W-006.** One `import Init` Lean snippet and its exit code.
- **W-007.** A local Symbol Game shell returns a typed refusal or a replay id. It has no path dependency on `symbol_host_runtime`.
- **W-008.** Bind the 22 ordered primary Teamwork seats. An extra, missing, or reordered name is refused.
- **W-009.** Moves are discharge, build, enlarge, and refuse. `authorized_by` stays null.
- **W-010.** Adjacent identical idempotent labels collapse. Distinct labels keep order. Separated repeats stay repeated. This is not a global operad simplifier.
- **W-011.** A mine body carries `traces` and `prompt_template_id`. The id is one of the twelve template slugs named in the roadmap, or `omega.pfp.finite-qm.prompt-template.v2`. A missing id, or any other string, is refused before an operad id is made. This version does not send the template to a model.
- **W-012.** One registration returns a requested stage row or mode path as data. A request for `stage_2_ideation.yaml` returns requires `1`, executor `model`, and inactive seat label `seat_begemot`. The registration does not run the pipeline, does not dispatch an inactive seat, and does not treat a mode title as a mathematical result.
- **W-013.** With no `--compat`, every v001–v012 command is callable, the mining route is the v011 route (`traces` and `prompt_template_id` both required), and refusals use `{"ok": false, "error": ..., "row": null}` with exit status 1. Each `--compat v00N` profile keeps that version's wire shape, including the v001–v004 refusal that emits `ok` and `error` only.

## Tests already named, not yet written

The handover listed these modules. They are `planned` rows in the JSON, not files on disk.

| Module | wave_id |
|---|---|
| `tests/test_woland_rewriting_domain.py` | W-027 and W-028 |
| `tests/test_woland_operads_domain.py` | W-022 |
| `tests/test_woland_antibodies_eis_domain.py` | W-021 |
| `tests/test_woland_pciv_cogops_domain.py` | W-019 and W-020 |
| `tests/test_woland_councils_govt_domain.py` | W-023 and W-024 |
| `tests/test_woland_retinue_gates_e2e.py` | W-015 |
| `tests/test_woland_trace_and_archive_domain.py` | W-017, W-018, and W-025 |
| `tests/test_woland_live_suite_offline.py` | W-RUN |

`W-026` and `W-029` have no named test yet. Their allowed-archive lists stay empty until a sprint adds the tests to both files.

The live provider mode of `woland_live_suite.py` is a `blocked` row. It is not authorized.

## W-RUN scope

The executable schedule is `src/omega_engine/woland`. That crate is not a version after v013. v013 remains the maintained v001–v012 implementation. The five historical contracts named by T-W-RUN-021 are in the committed tree and match the receipt digests. The clean checkout run is not a committed-source W-RUN certificate. `T-W-RUN-023` is blocked because live mode is unauthorized. That block is not an unresolved defect. A complete distillation run is not authorization to move files.

The Rust run recorded in `src/omega_engine/woland/receipts/w-run-closure.json` binds the clean checkout and keeps `w_run_certificate` false. That file is not a committed-source W-RUN certificate.

```
required_tests_complete = true
offline_scope_complete = true
live_scope_authorized = false
live_scope_complete = false
archive_authorized = false
w_run_allowed_archive = []
```

## Claim hygiene

**What this file supports.** It names the waves, the inputs, the surviving crate, and the tests. The 26 registered offline commands passed from committed source. `T-W-RUN-023` stays blocked because live mode is unauthorized.

**What it does not support.** It does not show that this record is a committed-source W-RUN certificate. It does not show that `_archive/live_remainder_20261213` was distilled. It does not show that v013 implements every historical behavior. It does not authorize live mode or an archive move.

**Narrowest claim.** The 26 registered offline commands passed on the clean checkout bound by `src/omega_engine/woland/receipts/w-run-closure.json`. That record is not a committed-source W-RUN certificate. Live mode and archive moves stay unauthorized.

**Next test.** A sprint named by `wave_id`, starting only when Jeremy picks one.
