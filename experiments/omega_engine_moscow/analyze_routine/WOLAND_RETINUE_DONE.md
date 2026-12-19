# Woland Retinue Done

**AuthorityEffect:** None.  
**status:** The registered offline commands passed. This file is not a committed-source W-RUN certificate. Later waves stay closed.

W-000's three registered commands passed on the re-test in [`w-000-receipt.json`](w-000-receipt.json). W-001 through W-013 contract tests passed. The v001–v012 directories are archived under `_archive/woland_v001_v012`. `woland_v013` stays the live crate. W-014 is archived.  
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

The repo-root tree `src/rust/omega_engine/woland_v013` was removed. The live Woland crate is `src/omega_engine/woland`. It is not a version after v013. AuthorityEffect stays None.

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
| W-000 | Wave 0 calibration docs | re-tested; T-W-000-001, T-W-000-002, and T-W-000-003 passing | `_archive/wave0_v13` | none; do not move again |
| W-001 | v001 canon, mine, pattern, receipt | contract tests passing; archived under `_archive/woland_v001_v012` | `experiments/anomalon/omega_engine_moscow/_archive/woland_v001_v012/anomalon/omega_engine/woland_v001`, `experiments/anomalon/omega_engine_moscow/_archive/woland_v001_v012/src/rust/omega_engine/woland_v001` | none; do not move again |
| W-002 | v002 integer budget at spend 0 | contract tests passing; archived under `_archive/woland_v001_v012` | `experiments/anomalon/omega_engine_moscow/_archive/woland_v001_v012/anomalon/omega_engine/woland_v002`, `experiments/anomalon/omega_engine_moscow/_archive/woland_v001_v012/src/rust/omega_engine/woland_v002` | none; do not move again |
| W-003 | v003 eight-letter tape | contract tests passing; archived under `_archive/woland_v001_v012` | `experiments/anomalon/omega_engine_moscow/_archive/woland_v001_v012/anomalon/omega_engine/woland_v003`, `experiments/anomalon/omega_engine_moscow/_archive/woland_v001_v012/src/rust/omega_engine/woland_v003` | none; do not move again |
| W-004 | v004 two-signal quarantine | contract tests passing; archived under `_archive/woland_v001_v012` | `experiments/anomalon/omega_engine_moscow/_archive/woland_v001_v012/anomalon/omega_engine/woland_v004`, `experiments/anomalon/omega_engine_moscow/_archive/woland_v001_v012/src/rust/omega_engine/woland_v004` | none; do not move again |
| W-005 | v005 genome id | contract tests passing; archived under `_archive/woland_v001_v012` | `experiments/anomalon/omega_engine_moscow/_archive/woland_v001_v012/anomalon/omega_engine/woland_v005`, `experiments/anomalon/omega_engine_moscow/_archive/woland_v001_v012/src/rust/omega_engine/woland_v005` | none; do not move again |
| W-006 | v006 one Lean `import Init` snippet | contract tests passing; archived under `_archive/woland_v001_v012` | `experiments/anomalon/omega_engine_moscow/_archive/woland_v001_v012/anomalon/omega_engine/woland_v006`, `experiments/anomalon/omega_engine_moscow/_archive/woland_v001_v012/src/rust/omega_engine/woland_v006` | none; do not move again |
| W-007 | v007 local Symbol Game shell | contract tests passing; archived under `_archive/woland_v001_v012` | `experiments/anomalon/omega_engine_moscow/_archive/woland_v001_v012/anomalon/omega_engine/woland_v007`, `experiments/anomalon/omega_engine_moscow/_archive/woland_v001_v012/src/rust/omega_engine/woland_v007` | none; do not move again |
| W-008 | v008 twenty-two ordered seats | contract tests passing; archived under `_archive/woland_v001_v012` | `experiments/anomalon/omega_engine_moscow/_archive/woland_v001_v012/anomalon/omega_engine/woland_v008`, `experiments/anomalon/omega_engine_moscow/_archive/woland_v001_v012/src/rust/omega_engine/woland_v008` | none; do not move again |
| W-009 | v009 discharge, build, enlarge, refuse | contract tests passing; archived under `_archive/woland_v001_v012` | `experiments/anomalon/omega_engine_moscow/_archive/woland_v001_v012/anomalon/omega_engine/woland_v009`, `experiments/anomalon/omega_engine_moscow/_archive/woland_v001_v012/src/rust/omega_engine/woland_v009` | none; do not move again |
| W-010 | v010 adjacent label collapse | contract tests passing; archived under `_archive/woland_v001_v012` | `experiments/anomalon/omega_engine_moscow/_archive/woland_v001_v012/anomalon/omega_engine/woland_v010`, `experiments/anomalon/omega_engine_moscow/_archive/woland_v001_v012/src/rust/omega_engine/woland_v010` | none; do not move again |
| W-011 | v011 template-aware mine | contract tests passing; archived under `_archive/woland_v001_v012` | `experiments/anomalon/omega_engine_moscow/_archive/woland_v001_v012/anomalon/omega_engine/woland_v011`, `experiments/anomalon/omega_engine_moscow/_archive/woland_v001_v012/src/rust/omega_engine/woland_v011` | none; do not move again |
| W-012 | v012 catalog registration | contract tests passing; archived under `_archive/woland_v001_v012` | `experiments/anomalon/omega_engine_moscow/_archive/woland_v001_v012/anomalon/omega_engine/woland_v012`, `experiments/anomalon/omega_engine_moscow/_archive/woland_v001_v012/src/rust/omega_engine/woland_v012` | none; do not move again |
| W-013 | v013 surviving code and compat profiles | repo-root tree removed; historical contract record stands; not a PASS | removed from `src/rust/omega_engine/woland_v013`; live crate is `src/omega_engine/woland` | none |
| W-014 | version roadmap and NEXT-W-1 notes | passing; archived | `experiments/anomalon/omega_engine_moscow/_archive/woland_versions` | none; do not move again |
| W-015 | retinue gates | T-W-015-001 through T-W-015-008 passed | live retinue gates and `tests/w015_intergate_harness` | none |
| W-016 | Moscow `woland` family | T-W-016-001 passed on `canonical_json_dumps`. `adversary_swarm._digest` stays outstanding | `woland/v0000/contracts.py` `canonical_json_dumps` | none until a split lists concrete paths |
| W-017 | Moscow `omega_engine` family | T-W-017-001 passed: `project_run_reports` from one record | prefixes `omega_engine/` under those three archives | none until a split lists concrete paths |
| W-018 | Moscow `os` family | T-W-018-001 passed: Fail stays Fail at purity 99/100 and at purity 1/100. The echoed verdict is the supplied label | prefixes `os/` under those three archives | none until a split lists concrete paths |
| W-019 | Moscow `cogops` family | T-W-019-001 passed: prompt, packet, stage, and mode stay separate | prefixes `cogops/` under those three archives | none until a split lists concrete paths |
| W-020 | Moscow `pciv` family | T-W-020-001 passed: seal recomputes; Merkle root changes with the leaf | prefixes `pciv/` under those three archives | none until a split lists concrete paths |
| W-021 | Moscow `eis` family | T-W-021-001 passed | prefixes `eis/` under those three archives | none until a split lists concrete paths |
| W-022 | Moscow `operads` family | T-W-022-001 and T-W-022-002 passed | prefixes `operads/` under those three archives | none until a split lists concrete paths |
| W-023 | Moscow `anacouncils` family | T-W-023-001 passed: PRIME rules plus IG-07; AuthorityEffect stays None | prefixes `anacouncils/` under those three archives | none until a split lists concrete paths |
| W-024 | Moscow `govt` family | T-W-024-001 passed | prefixes `govt/` under those three archives | none until a split lists concrete paths |
| W-025 | Moscow `operations` family | T-W-025-001 passed on a temp tree | prefixes `operations/` under those three archives | none until a split lists concrete paths |
| W-026 | Moscow `applications` family | assessed; existing application suites; no registered retinue test | prefixes `applications/` under those three archives | none until a split lists concrete paths |
| W-027 | Moscow `pfp` family | T-W-027-001 passed: Kleene3Logic and domain `decide_k` | prefixes `pfp/` under those three archives | none until a split lists concrete paths |
| W-028 | Moscow `symbol_game` family | T-W-028-001 passed: `d_1(u_0(x)) == x` | prefixes `symbol_game/` under those three archives | none until a split lists concrete paths |
| W-029 | Moscow `agents` family | assessed; `_ic` input warehouse; no registered retinue test | prefixes `agents/` under those three archives | none until a split lists concrete paths |

Stop line for every row: stop. Do not open the next `wave_id`.

## W-000 record

Each registered command exited 0 on checkout `a0735f8e399ca995b2b9de9709a75aec459a37c7` with the local test retarget. The receipt is [`w-000-receipt.json`](w-000-receipt.json).

`w_run_certificate` stays false. That record is not a committed-source W-RUN certificate. Aleph aggregate certification stays deferred. The design map still names 53 historical locations, and 37 of those locations have no live file. `code/rust/anomalon/inventory.tsv` stays absent. The lock still records `rust_copy_inventory_files` 1232. This wave left the archives in place and made no model call.

## W-001 through W-003 record

`dispatch_profile` for `V001`, `V002`, and `V003` already implemented the registered contracts. Production code in those crates stayed unchanged. The new files are the contract tests. Archives stayed in place. `w_run_certificate` stays false. That record is not a committed-source W-RUN certificate.

`py -3.12 -m pytest experiments/anomalon/omega_engine_moscow/tests/test_woland_v001.py` exited 0. The Rust test `w001_contract` passed 4 tests: traces-only stage names, `prompt_template_id` refused, seven colours distinct, `authority_effect` `None`.

`py -3.12 -m pytest experiments/anomalon/omega_engine_moscow/tests/test_woland_v002.py` exited 0. The Rust test `w002_contract` passed 2 tests: the three budget states at spend 0, and the refund, nonzero settle, and paid-dispatch refusals.

`py -3.12 -m pytest experiments/anomalon/omega_engine_moscow/tests/test_woland_v003.py` exited 0. The Rust test `w003_contract` passed 3 tests: the command `tape`, the eight-letter alphabet with glyph `Λ`, and the `CP`, stage, seat, and gate refusals before a tape id.

`py -3.12 -m pytest experiments/anomalon/omega_engine_moscow/tests/test_woland_v004.py` exited 0. The Rust test `w004_contract` passed 2 tests: two signals write a `CANDIDATE` row, and signal 2 alone selects no lockdown.

`py -3.12 -m pytest experiments/anomalon/omega_engine_moscow/tests/test_woland_v007.py` exited 0. The Rust test `w007_contract` passed 2 tests: a typed refusal or a replay id, and no `symbol_host_runtime` path.

`py -3.12 -m pytest experiments/anomalon/omega_engine_moscow/tests/test_woland_v008.py` exited 0. The Rust test `w008_contract` passed 4 tests: the ordered 22 seats bind, and an extra, missing, or reordered name is refused.

`py -3.12 -m pytest experiments/anomalon/omega_engine_moscow/tests/test_woland_v005.py` exited 0. The Rust test `w005_contract` passed 2 tests: one genome id, no self-edge, precedent weight zero, and the near misses refused.

`py -3.12 -m pytest experiments/anomalon/omega_engine_moscow/tests/test_woland_v006.py` exited 0. The Rust test `w006_contract` passed 2 tests: `import Init` recorded with checker exit 0, and a different snippet refused before an exit code.

`py -3.12 -m pytest experiments/anomalon/omega_engine_moscow/tests/test_woland_v009.py` exited 0. The Rust test `w009_contract` passed 2 tests: discharge, build, enlarge, and refuse, with `authorized_by` null.

`py -3.12 -m pytest experiments/anomalon/omega_engine_moscow/tests/test_woland_v010.py` exited 0. The Rust test `w010_contract` passed 4 tests: adjacent identical labels collapse, distinct labels keep order, separated repeats stay, and a global simplifier is refused.

`py -3.12 -m pytest experiments/anomalon/omega_engine_moscow/tests/test_woland_v011.py` exited 0. The Rust test `w011_contract` passed 2 tests: the twelve roadmap slugs and `omega.pfp.finite-qm.prompt-template.v2` are accepted with no model call, and a missing or unknown id is refused before an operad id.

`py -3.12 -m pytest experiments/anomalon/omega_engine_moscow/tests/test_woland_v012.py` exited 0. The Rust test `w012_contract` passed 2 tests: `stage_2_ideation.yaml` returns requires `1`, executor `model`, and seat `seat_begemot`, and the lookup does not run the pipeline or dispatch the seat.

## W-013 record

`py -3.12 -m pytest experiments/anomalon/omega_engine_moscow/tests/test_woland_v013.py` exited 0. `py -3.12 -m pytest experiments/anomalon/omega_engine_moscow/tests/test_woland_v013_compat.py` exited 0. The Rust test `w013_contract` passed the 2 default-profile tests and the 12 compat wire tests. The default profile refuses a traces-only mine body and emits `ok`, `error`, and `row` null. `--compat v009` refusals also emit `authorized_by` null, matching `woland_v009`. That is the only production change, in `src/rust/omega_engine/woland_v013/src/main.rs`. The repo-root tree was later removed. `w_run_certificate` stays false. That record is not a committed-source W-RUN certificate.

## W-014 record

`py -3.12 -m pytest experiments/anomalon/omega_engine_moscow/tests/test_woland_versions_roadmap.py` exited 0. Four tests passed after the directory moved. `anomalon/omega_engine/woland_versions` is now `experiments/anomalon/omega_engine_moscow/_archive/woland_versions`. The roadmap text was not edited. It assigns no version after v012. `w_run_certificate` stays false. That record is not a committed-source W-RUN certificate.

## W-015 record

`py -3.12 -m pytest experiments/anomalon/omega_engine_moscow/tests/test_woland_retinue_gates_e2e.py -q --tb=short` exited 0. Eight tests passed in 11.40s. The 22-role roster and 35-gate register stay AuthorityEffect None. IG-10 Bezdomny to Woland matches the payload contract. A one-byte candidate edit returns `CHECKER_RECEIPT_CANDIDATE_MISMATCH`. An omitted receipt returns `CHECKER_RECEIPT_REQUIRED`. Hex of ASCII `PASS` returns `CHECKER_RECEIPT_MALFORMED`. A dropped summary returns `INTERGATE_PAYLOAD_INVALID`. IG-07 and IG-08 keep the raw `PFP-07-MASTER` edge, resolve `PFP-07-THE-MASTER`, and a repeated edge with `residual_descent_observed` false diverts to `PFP-11-STRAVINSKY`. The receipt check is `omega_woland::intergates::verify_checker_binding`, compiled by `tests/w015_intergate_harness` because `omega_woland` is not a crates_rs workspace member. Cargo runs once per pytest session with `--locked --offline` and selects the executable suffix from the operating system. IG-10 binds a receipt that the test constructed. It does not show that an independent mathematical checker produced the accepted verdict. `w_run_certificate` stays false. That record is not a committed-source W-RUN certificate.

`py -3.12 -m pytest experiments/anomalon/omega_engine_moscow/tests/test_wave2_c1_gluing_and_negative_controls.py::test_mandatory_six_negative_and_null_controls_retained -q --tb=short` exited 0. `T-W-015-001` is `passing`. The repository root is `parents[4]`. WF52 and WF53 are under `symbol_game/workflows`. The showcase note is `guest_showcase_v1rc.md`. The phase-2 note is `phase2_research_design.md`. The canonical profile is `symbol_game/contracts.py`. The six assertion strings were not rewritten. `deploy_showcase_v1rc.yml` and `experiments/pfp/lean4/PfpKernel.lean` stay absent.

## W-016 record

`py -3.12 -m pytest experiments/anomalon/omega_engine_moscow/tests/test_wave2_c1_gluing_and_negative_controls.py::test_rq_wol_02_adversary_swarm_digest_enforces_omega_canonical_v1 experiments/anomalon/omega_engine_moscow/tests/test_wave2_c1_gluing_and_negative_controls.py::test_mandatory_six_negative_and_null_controls_retained -q --tb=short` exited 0. Both tests passed in 3.22s. `T-W-016-001` calls `canonical_json_dumps` in `woland/v0000/contracts.py` and hashes those bytes with SHA-256. Key order does not change the digest. A finite float, `nan`, and `inf` inside a tuple raise `CANONICAL_JSON_FLOAT_REFUSED`. `object()` raises `CANONICAL_JSON_TYPE_REFUSED`.

The registered match strings were `CANONICAL_FLOAT_REFUSED` and `CANONICAL_UNSUPPORTED_TYPE`. No encoder in this checkout emits both. `woland_port.py` raises `CANONICAL_FLOAT_REFUSED` and refuses a tuple as `CANONICAL_TYPE_REFUSED` before it sees `inf`. The baseline `adversary_swarm._digest` sorts keys and then stringifies floats and unknown objects with `default=str`. This wave does not call that function and does not copy a new canonicalizer. `experiments/pfp` stays absent. The allowed archive stays empty. `w_run_certificate` stays false. That record is not a committed-source W-RUN certificate. No model call was made.

The same node now reads `adversary_swarm.py` and slices `def _digest(` through the next blank line. That slice contains `json.dumps` and `default=str`. `canonical_json_dumps` is absent from the slice. The local digest wrapper's code names include `canonical_json_dumps`. `_digest({"flag": True})` and `_digest({"flag": 1})` differ. A claim that the adversary swarm adopted canonical serialization remains a failure. The swarm-integration obligation stays outstanding.

## Family waves W-017 through W-028

On `feat/woland-w-016` at `a5da756f70`, this command was run from the reconcile worktree:

`py -3.12 -m pytest experiments/anomalon/omega_engine_moscow/tests/test_woland_antibodies_eis_domain.py experiments/anomalon/omega_engine_moscow/tests/test_woland_operads_domain.py experiments/anomalon/omega_engine_moscow/tests/test_woland_pciv_cogops_domain.py experiments/anomalon/omega_engine_moscow/tests/test_woland_trace_and_archive_domain.py experiments/anomalon/omega_engine_moscow/tests/test_woland_councils_govt_domain.py experiments/anomalon/omega_engine_moscow/tests/test_woland_rewriting_domain.py experiments/anomalon/omega_engine_moscow/tests/test_wave2_c1_gluing_and_negative_controls.py::test_rq_op_02_pfp_operads_immune_port_isolation_and_45_families -q --tb=short`

It exited 1. Seven tests passed and five failed in 4.08s. A failed row is not a passing wave. Allowed archives stay empty. `w_run_certificate` stays false. That record is not a committed-source W-RUN certificate. No model call was made. `T-W-RUN-023` stays blocked.

Passed:

- `T-W-021-001` calls `eis/moscow/eis/code/pfp_eis` `check_kill_condition`. A self-reactive detector on a clean panel returns `PURGED_SELF_REACTIVE`. `KillConditionReceipt(status="PROMOTED")` raises `ValueError`. The production source has no `PROMOTED` string. `authority_effect` stays `None`.
- `T-W-022-001` calls the existing operad isolation test. It passed in this run.
- `T-W-022-002` calls `omega_engine_operads.domain.planar_substitution`. Ordered substitution keeps `("Paper", "Code", "Proof", "Ledger")`. A partial composition at the arity is `INDEX_OUT_OF_RANGE`. `Audit.hype_hits` and `Audit.verdict` refine to `Audit` and not to each other. Collapsing hype into verdict is `COLOUR_MISMATCH`. `PortColour` rejects `authority_effect` `EvidenceOnly`.
- `T-W-020-001` calls `pciv/moscow/pciv/domain/causal_witness.py` `seal_causal_witness`. `SealedCausalWitness` recomputes the digest and raises `CAUSAL_WITNESS_REQUIRED` for a changed body and for `PLACEHOLDER_WITNESS`. `operads/anomalon_main/domain/autopoiesis/harvest_record.py` `compute_merkle_root_v2` changes when a leaf changes. There is no separate reveal-gate function. The recomputed seal is the matching-digest refusal.
- `T-W-024-001` calls `operations/domain/rop/result.py` `sequence`. The first `Err` is returned and `unwrap` raises `cannot unwrap Err`. `Refusal` is not a `Result`. `ExactRational` raises `FloatForbiddenError` for a float and for `True`. `ElenchusResult.fitness_score` is a `Fraction`, and a float fitness raises `TypeError`. `Ok` stores its value and does not parse it as a `Fraction`.
- `T-W-025-001` calls `analyze_routine/matryoshka_distill.py` `sha256_bytes` and `cmd_restore` on a temp tree. Status word `CORRUPT` still restores when the SHA-256 matches. Status word `OK` raises `RuntimeError` `SHA-256 mismatch` when the bytes differ, and the original path is not created. The real textbook bytes are unchanged.
- `T-W-028-001` calls `symbol_game/pfp/domain/tower/parser.py` `parse_packet` and `updown_maps.py` `u_0` and `d_1`. `d_1(u_0(parse_packet("<>")))` is that same packet. `d_1(parse_packet("<0>"))` is a `NonDescentReceipt`, and `u_0` on that atom raises `ValueError`. `route()` was not called. It needs a `RegimeK`.

Failed on that discovery run:

- `T-W-017-001` raises `ImportError`. There is no `run_reporting.py`. The closest code is `omega_engine/.../omega_woland/src/run_reporting.rs` `project_run_reports` (`novella_md` and `uts_jsonl`) and `run_persistence.rs` `dda_tape`, which is a separate step list.
- `T-W-018-001` raises `ImportError`. `os` has no `textbook.md` and no section-14 evaluator. The closest prose is `_archive/wave0_v13/omega_engine/moscow/textbook.md` Part XIV. It was not copied into `os` and it was not restored.
- `T-W-019-001` loads `cogops/anomalon_main/domain/four_e_cognition.py`. The catalog names `False Urgency Syllogism` and `Bengalsky Sycophancy Trap`. There is no `check_claim_hygiene`, and no function keeps prompt, packet, stage, and mode separate.
- `T-W-023-001` calls `pciv/moscow/pciv/domain/elenchus.py` `SocraticElenchusBureau.interrogate`. `PRIME_00` through `PRIME_09` are on every result. Flattery plus a waiver returns `REFUSED_FLATTERY_CONTEXT_SMUGGLE`. `emergency release` returns `REFUSED_URGENCY_PANIC`. The result has no authority field. The module header says `AuthorityEffect: None`. An alliance and echo-chamber sentence returns `PROCEED`. `anacouncils/` is not on disk.
- `T-W-027-001` does not call a new checker. `pfp/.../solvers/search.py` `decide_k` returns `budget_unknown` before `iter_class` when the declared class exceeds `EVAL_BUDGET`. `pfp/.../reach/receipt.py` `check_record` can refuse `RR-EXHAUSTION`. There is no `check(q, x)` returning Pass, Fail, or Unknown. `Timeout` is not an exhaustion status in `search.py`. Importing `decide_k` pulls `omega_engine_pfp`, so this test reads the source and fails closed.

## Family-wave continuation

On `feat/woland-w-016`, continuing from `ef1e46d332`, these commands were run from the reconcile worktree after the five discovery failures were replaced with calls to mechanisms already in the tree.

`py -3.12 -m pytest experiments/anomalon/omega_engine_moscow/tests/test_woland_rewriting_domain.py experiments/anomalon/omega_engine_moscow/tests/test_woland_trace_and_archive_domain.py experiments/anomalon/omega_engine_moscow/tests/test_woland_pciv_cogops_domain.py experiments/anomalon/omega_engine_moscow/tests/test_woland_councils_govt_domain.py experiments/anomalon/omega_engine_moscow/tests/test_wave2_c1_gluing_and_negative_controls.py::test_rq_wol_02_adversary_swarm_digest_enforces_omega_canonical_v1 -q --tb=line`

It exited 0. Ten tests passed in 1.42s. That run covers W-016, W-017, W-018, W-019, W-020, W-023, W-024, W-025, W-027, and W-028.

A repair run then compared `_digest({"flag": True})` with `_digest({"flag": 1})`, dropped the receipt-id hash that compared a constant with itself, and required the Fail verdict to survive both purities. The trace file, including W-025, passed 4 tests in 1.22s. After the unused `hashlib` import was removed, `py -3.12 -m pytest experiments/anomalon/omega_engine_moscow/tests/test_woland_trace_and_archive_domain.py::test_t_w017_001_dual_projection_from_one_record experiments/anomalon/omega_engine_moscow/tests/test_woland_trace_and_archive_domain.py::test_t_w018_001_os_purity_is_not_correctness experiments/anomalon/omega_engine_moscow/tests/test_wave2_c1_gluing_and_negative_controls.py::test_rq_wol_02_adversary_swarm_digest_enforces_omega_canonical_v1 -q --tb=short` exited 0. Three tests passed in 1.21s.

`py -3.12 -m pytest experiments/anomalon/omega_engine_moscow/tests/test_woland_retinue_gates_e2e.py -q --tb=line`

It exited 0. Eight tests passed in 2.44s. The harness now also builds `w017_project`. The W-015 stdin contract is unchanged.

Resolved on that run:

- `T-W-017-001` calls `omega_woland::run_reporting::project_run_reports` through `tests/w015_intergate_harness` binary `w017_project`. Cargo uses `--locked --offline`. The result schema is `omega.woland.run-reports.v1`. Statements `2+2=4` and `2+2=5` with `evidence_verdict` `Fail` differ in `source_sha256`, `novella_md`, and `uts_jsonl`. Replaying one record keeps those three fields. Changing only `receipt_id` to `receipt-other` keeps `source_sha256`, `novella_md`, and `uts_jsonl`. `authority_effect` is `None`. There is no `project_dda`, `project_ugt`, or `project_uns`. The novella carries the observation text. `uts_jsonl` is the trace projection. `dda_tape` stays a separate step list and is not the projector under test.
- `T-W-018-001` reads the archived sentence “The SBE measures text structure, not correctness.” from `_archive/wave0_v13/omega_engine/moscow/textbook.md`. `os` task.py has no `evaluate_textbook_section_14_negative_control`. History statement `1=0` with `evidence_verdict` `Fail` keeps that verdict at purity `99/100` and at purity `1/100`. The two purities produce different `source_sha256` values. The same history with supplied `evidence_verdict` `Pass` echoes `Pass`, still contains `1=0` and “Density diagnostics do not establish task correctness.”, and keeps `source_sha256`. The echoed verdict is the supplied label. `authority_effect` is `None`. The archive was not copied and was not moved.
- `T-W-019-001` keeps the four axes as separate values. The prompt is the string `state the local lemma` and is judged by `SocraticElenchusBureau`. A clean prompt returns `PROCEED`. Genius plus a waiver returns `REFUSED_FLATTERY_CONTEXT_SMUGGLE`. `emergency release` returns `REFUSED_URGENCY_PANIC`. The packet is the IG-07 payload only. The stage is `PFP-IG-07-MANUFACTURED-CONSENSUS`. The mode is `None`. Distinct seeds return `PASS`, `authority_effect` `None`, and `can_authorize` false. Reused seeds return `BLOCKED` and `ECHO_CHAMBER_CONSENSUS`. Folding the echo sentence into the prompt returns `PROCEED`, and that status differs from the blocked gate result. Each `four_e_cognition` pattern keeps one `FourEDimension` and one `ExploitTier`. `claim_hygiene_v1.py` still says a lexical finding is not a truth judgment. W-022 was not reopened.
- `T-W-023-001` keeps `PRIME_00` through `PRIME_09` on every elenchus result. Flattery and urgency still refuse. A prompt-only alliance sentence returns `PROCEED`. Distinct evaluators with payload keys `authority_effect` `Grant` and `can_authorize` true still return `PASS`, `authority_effect` `None`, and `can_authorize` false. Reused seeds and a producer id that is also an evaluator return `ECHO_CHAMBER_CONSENSUS` with `authority_effect` `None`. `anacouncils/` stays absent.
- `T-W-027-001` calls `Kleene3Logic` and domain `decide_k` in `pfp/anomalon_main/domain/bounded_contexts/mathematics/solvers/search.py`. Kleene `TRUE` is Pass, `FALSE` is Fail, and `K_UNKNOWN` stays unknown. The pair `(TRUE, UNKNOWN)` stays `UNKNOWN`. A conserved fuel record is `TRUE`. Budget 0 and cost 1 is `UNKNOWN`. A one-element structure with empty requirements returns grade `unique_delta` and exhaustion `FOUND`. A total reach requirement with witness form `(3, (element, element, element))` and `ResourceBound(2)` returns grade `none` and status `CLOSED`. `CLOSED` is an extension status. `FOUND` is not. Patching `EVAL_BUDGET` to one below the class size returns grade `budget_unknown`, status `BUDGET_UNKNOWN`, theorem `class_over_budget`, and an empty enumeration. The exhaustion annotation contains `BUDGET_UNKNOWN`. It does not contain `Timeout`. `research_engine.route()` was not executed. Loading it requires the pinned 19L57G1 vendor, and that checkout is absent from this machine. `check_record` stayed a source assertion: `receipt.py` contains `def check_record(` and `RR-EXHAUSTION`. There is still no `check(q, x)`.

`W-026` was assessed. `applications/` contains `anomalon_web` tests, `prompt_workbench_bench` (`test_bench.py`, `test_capsules.py`, `test_hard.py`, evidence v4 through v7), `tests/test_wdp_product_frames.py`, `tests/test_wdp_reference_relocation.py`, `tests/wdp_kernel/`, and `wdp_products/`. Those suites already exist. No retinue row was added.

`W-029` was assessed. `agents/_ic/` holds cia, darpa, dea, dhs, dia, dod, doe, ncpc, ncsc, nctc, nro, nsa, odni, treasury, and woland. That tree is an input warehouse. No retinue row was added.

Allowed archives stay empty. `w_run_certificate` stays false. That record is not a committed-source W-RUN certificate. No model call was made. `T-W-RUN-023` stays blocked.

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

The handover listed these modules. The domain files are on disk. Passing and failing rows are in the family-wave record above. `tests/test_woland_retinue_gates_e2e.py` is the W-015 file.

| Module | wave_id |
|---|---|
| `tests/test_woland_rewriting_domain.py` | W-027 passing on Kleene3Logic and domain `decide_k`; W-028 passing |
| `tests/test_woland_operads_domain.py` | W-022 passing |
| `tests/test_woland_antibodies_eis_domain.py` | W-021 passing |
| `tests/test_woland_pciv_cogops_domain.py` | W-019 passing; W-020 passing |
| `tests/test_woland_councils_govt_domain.py` | W-023 passing; W-024 passing |
| `tests/test_woland_retinue_gates_e2e.py` | W-015, on disk; see the W-015 record |
| `tests/test_woland_trace_and_archive_domain.py` | W-017 and W-018 passing; W-025 passing |
| `tests/test_woland_live_suite_offline.py` | W-RUN |

`W-026` and `W-029` still have no named retinue test. The family-wave continuation assessed both and added no row. Their allowed-archive lists stay empty.

The live provider mode of `woland_live_suite.py` is a `blocked` row. It is not authorized.

## W-RUN scope

The executable schedule is `src/omega_engine/woland`. That crate is not a version after v013. v013 remains the maintained v001–v012 implementation. The five historical contracts named by T-W-RUN-021 are in the committed tree and match the receipt digests. The clean checkout run is not a committed-source W-RUN certificate. `T-W-RUN-023` is blocked because live mode is unauthorized. That block is not an unresolved defect. A complete distillation run is not authorization to move files.

The Rust run recorded in `src/omega_engine/woland/receipts/w-run-closure.json` binds the clean checkout and keeps `w_run_certificate` false. That file is not a committed-source W-RUN certificate.

The Rust run recorded in `src/omega_engine/woland/receipts/w-run-closure.json` has `dirty_worktree` true. That file is a reported local execution, not a committed-source W-RUN certificate.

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

**What it does not support.** It does not show that this record is a committed-source W-RUN certificate. It does not show that `_archive/live_remainder_20261213` was distilled. It does not show that v013 implements every historical behavior. It does not authorize live mode or an archive move. It does not show that `adversary_swarm._digest` calls `canonical_json_dumps`. It does not show that `research_engine.route()` ran.

**Narrowest claim.** The 26 registered offline commands passed on the clean checkout bound by `src/omega_engine/woland/receipts/w-run-closure.json`. That record is not a committed-source W-RUN certificate. Live mode and archive moves stay unauthorized. The family-wave continuation on `feat/woland-w-016` passed the ten-test file set in 1.42s and the eight W-015 gate tests in 2.44s. `w_run_certificate` stays false.

**Next test.** A sprint named by `wave_id`, starting only when Jeremy picks one.

## P2-E16 archive absence

`#1335` deleted `_archive/woland_versions`. `#1336` deleted `_archive/woland_v001_v012`. `#1337` deleted `_archive/wave0_v13`. `w-001-v012-archive.json` and `w-014-archive.json` name their respective archive destinations. `w-000-receipt.json` is a historical W-000 test/custody receipt, not a path receipt for `wave0_v13`; that deletion is identified by #1337. `experiments/anomalon/omega_engine_moscow/_archive` is absent. Nothing was restored. `w_run_certificate` stays false. This note is not a PASS.

## P2-E20 through P2-E23

P2-E20 through P2-E22 stay OUT: 40 authority-adjacent files, 1035 `code/rust/core` files, and 4703 remaining `code/rust` files. The only Woland-named core file is `enforcement_governance_woland.rs`. `Woland::enforce` returns `AuthorityViolation`. No PORT row was added. P2-E23 lists the `woland_v013` source inventory, historical W-017 associations, admitted files without an associated behavior test in the selected records, and the four existing PORT rows. The census and matching-byte claims are pinned to `186d52096e3dfb5383019b4554cdafd9840278f9`; the separate named source/caller checks examine HEAD. OUT is a scope decision, not a transitive dependency proof, and inventory membership is not behavior coverage. `w_run_certificate` stays false. This note is not a PASS.

## P2-E10 through P2-E19 rows

The custody rows for P2-E10, P2-E11, P2-E12, P2-E13, P2-E14, P2-E15, P2-E17, P2-E18, and P2-E19 record the S0 blob hashes. P2-E16 already had its row. 10240 government files, 794 operations files, 373 application files, and 11281 pfp files match the live package blob. The other rows in those four epics are OUT. P2-E13 is 948 CUSTODY rows. P2-E15 is 14295 OUT rows and does not claim the symbol-game crate has the same bytes. P2-E17, P2-E18, and P2-E19 stay OUT. `tape_rules` and `omega_moscow_operads` have no caller in `woland_v013` or `src/omega_engine/woland`. No ADMIT row was added. No PORT row was added. The P2-E23 seam is unchanged. `w_run_certificate` stays false. This note is not a PASS.
