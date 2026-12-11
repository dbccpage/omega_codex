# B2 survey: Woland, Moscow seams, Swarm3, non-Woland

**AuthorityEffect:** None.
**authorized_by:** None.
**Terms:** inspection `holds_on` the lines opened in this pass. This note `supplies_terms` for a later losing-ideas register. It is not a `Receipt` of a test run, a compile, or a full tree walk.

**What this supports:** Nineteen losing items whose cited lines were opened on this checkout.
**What this does not support:** A full pass over `000_oepfp` through `009_oeops`, a recount of every `BoundaryRecord` scaffold, or a fresh pytest or cargo run.
**Narrowest defensible claim:** The items below still conflict with one shared scheduler, one exact canonical digest, one stimulus allowlist, one operand token ceiling, or one stage count, on the opened lines.
**Next test needed:** A single exact-integer replay that refuses each witness below and records a `Receipt` with `AuthorityEffect: None`.

`finding_count`: 19.

## Losing items

### B2-01 Three-scheduler conflation

One `DeterministicScheduler` is drawn as the unification of `WF_RESEARCH_PFP`, `OEARS`, and `Teamwork` in `experiments/anomalon/WOLAND_RETINUE_V01_OUTLINE.md` lines 70–71 and 99–100, with cardinalities written there as `7-act` vs `8-stage` vs `11/12-stage`. `experiments/anomalon/PHASE2_RESEARCH_DESIGN.md` line 63 assigns `WF_RESEARCH_PFP` the `7-act` count, `OEARS` the `8-stage` count, and `Teamwork` `11/12`. `experiments/anomalon/GROK_WOLAND_SWARM_CONSOLIDATION_PROMPT.md` line 81 assigns the opposite pair: `WF_RESEARCH_PFP` `8-stage`, `OEARS` `7-stage`. `experiments/anomalon/woland/design/P5_CROSS_PILLAR_SEAM_GLUING.md` line 159 assigns Symbol Game `11`, `WF_RESEARCH_PFP` `8` (`research_loop/mod.rs:3` in that note), and `SwarmSpecialization` `7` acts. `experiments/anomalon/woland/tests/test_wave1_woland.py` lines 410–414 accepts four separate envelopes, `(WF_RESEARCH_PFP, 7)`, `(OEARS, 8)`, `(Teamwork, 11)`, `(Teamwork, 12)`, without one transition table. A clean merge under `max_parallelism == 1` is not established on these lines. `experiments/anomalon/architecture_review/non_woland_swarm_design.md` lines 9 and 91–93 is a separate five-seat controller; it does not repair this cardinality clash.

### B2-02 `BoundaryRecord` scaffolds

`experiments/anomalon/WOLAND_CRATE_BOUNDARY_REVIEW.md` lines 69–72 and 87 states `223` scaffolds and `84` `BoundaryRecord<8hex>` structs in `omega_woland/src/` with `0` cross-file production callers, and names one generic `BoundedAdmitter` as the replacement. This seat did not re-count that tree. `code/rust/anomalon/crates_rs/omega_woland` is not a directory here. A live copy is open at `code/rust/core/wire_primitives/refusal.rs` lines 45–51: `BoundaryRecord29844fd0` is marked `dead_code` and carries only `admitted_items` and `capacity_bound`. The same `BoundaryRecord` plus eight hex digits pattern also appears under `code/rust/anomalon/omega_engine/crates_rs/` (opened via search, not fully read). Keeping one generated struct per file loses to one shared bound type. The `84` and `223` figures stay review claims, not a new census.

### B2-03 `HIDDEN_KEYS` denylist

`experiments/pfp/pfp/use_cases/pfp_prompt.py` lines 22–51 strips a fixed set (`held_out_terms`, `test_databases`, `ground_truth`, `optimal_cost`, `solution`, `category`, `note`, `oracle_answer`, `host_diagnostics`, `judge_diagnostics`, `checker_diagnostics`, `expected`, plus `expected_*` and `*_expected`). Keys outside that set stay in `stimulus()`. `experiments/anomalon/pfp/contracts.py` lines 7–8 and 37–54 defines `StimulusProjectionV1` / `ALLOWED_STIMULUS_KEYS` and a larger `FORBIDDEN_NESTED_KEYS` set. That contract file does not replace `stimulus()`. A denylist that omits a synonym still projects the synonym.

### B2-04 `json.dumps` string default (`OBS-02` remainder)

`experiments/anomalon/PHASE2_RESEARCH_DESIGN.md` line 61 still says `experiments/pfp/ops/adversary/use_cases/base_swarm/adversary_swarm.py` lines 113–116 use `json.dumps(..., default=str)`. Opened lines 113–141 of that file now refuse `float` inside `_canonicalize_omega_v1` and call `json.dumps` without `default`. The cited line range is stale. The same coercion remains at `experiments/pfp/ops/adversary/use_cases/software_dev_bout_use_case.py` line 542: `json.dumps(evidence_payload, sort_keys=True, ensure_ascii=False, default=str)` is the evidence digest. Lines 600–601 of that summary also store `float(valuation.phi_1)` and `float(valuation.gamma_2)`. `experiments/anomalon/woland/design/P5_CROSS_PILLAR_SEAM_GLUING.md` line 123 still pins `OBS-02` to `woland_swarm.py` and `gluing_wal.rs` at `anomalon@1ccfd859cc`; those two files were not opened here. The losing pattern is the surviving `default=str` digest, not the repaired `_digest`.

### B2-05 `p=5` census versus `p=7` family exit

`experiments/anomalon/architecture_review/swarm3/review_293.md` lines 39–65 records `Wxy=(sigma(y)-sigma(x))^2 mod 5` with `sigma=(0,2,1,3,4)`. Mixed differences along `x=0` are `(2,4,2,1,1)`, while `a(y-x)^2+b(y-x)+f(y)-f(x)+g(x)` has constant mixed difference `-2a`. Lines 90–92 and 126–134 limit the completed census to `p=5` (`144` dephased tables, `90,000` canonical cases, `480` accepted representatives) and say the `p=7` question does not inherit that completeness. Lines 146–155 set `p=7`, `Wxy=xy+2y^2`, and record `K^2=G(2)K'` with `W'xy=6x^2+5xy+y^2` and `(K')^2=7J`, so the square leaves the all-entry-phase class. `experiments/anomalon/architecture_review/swarm3/problems/phase_kernels_place_cost.md` lines 36–49 repeats that no `p=7` completeness follows. `experiments/anomalon/architecture_review/non_woland_swarm_design.md` line 123 tells the controller to replay the `p=5` counterexample before a normalization and does not state this `p=7` exit. Treating the `p=5` census as a classification of the `p=7` family loses.

### B2-06 W3 skill labels without runs

`experiments/anomalon/005_oewoland/00_index.md` line 40 says `use_cases/software_dev_bout_use_case.py:587` writes `techne_skills_invoked` from `mapped_skills`, and that one label is `.agents/quarantine` at `:220`. On this tree, `experiments/pfp/ops/adversary/use_cases/software_dev_bout_use_case.py` lines 217–225 still put `".agents/quarantine"` in `mapped_skills`. Line 522 sets `skills_executed` to `[]`. Lines 593–594 copy labels into `techne_skills_declared` and set `techne_skills_invoked` to `[]`. The index line number does not match the current write. The labels are still not runs.

### B2-07 W4 route ids without those skill folders

`experiments/anomalon/005_oewoland/00_index.md` line 41 lists seven ids with no skill folder, including `paper-redteam-dialogue`, `paper-improver`, `paper-adversary`, `paper-proof-signoff`, `paper-release`, `paper-build`, and `omega-old-man-chatgpt-red-team`, at historical `stage_routes.py:136-162`. Opened `experiments/pfp/ops/adversary/infrastructure/research/stage_routes.py` lines 150–156 still route the six `paper-*` ids. `.agents/skills/paper-redteam-dialogue/SKILL.md` is not on this checkout. `.agents/skills/omega-old-man-red-team/SKILL.md` line 14 only aliases `omega-old-man-chatgpt-red-team`. `experiments/pfp/ops/adversary/infrastructure/research/skill_resolution.py` lines 9–18 and 35 map those paper ids to other package names and sets `executed` to `False`. Resolution is not a run. The historical `7/18` ratio was not re-counted.

### B2-08 W5 `/research` and `/deep-research` labels

`experiments/anomalon/005_oewoland/00_index.md` lines 30–34 and 42, and `experiments/anomalon/005_oewoland/09_woland_retinue_v0_1_oewas_ingress.md` lines 23–29, pin missing `/research` and `/deep-research` skills and a `pytest.ini` collection failure to revision `201dc8d` under `omega_engine_woland`. That gate file and that `pytest.ini` were not opened. `experiments/pfp/ops/adversary/infrastructure/research/skill_resolution.py` lines 17–18 and 35 map `research` and `deep-research` to other ids and still set `executed` to `False`. The losing item is the unexecuted label. This pass does not restate the old pytest stop as a current run result. `test_swarm_specialization_gate.py` stays outside this checkout.

### B2-09 Stale `000_oepfp` catalog note

`experiments/anomalon/000_oepfp/00_current_source_map.md` lines 9–13 says there is no top-level `pfp/` directory, that caller feedback lives at `omega_engine_pfp/workflows/families/caller_feedback.py`, and that `eis/antibodies/pharmacy_catalog.json` is not on disk. Repo-root `eis/antibodies/pharmacy_catalog.json` is absent. `experiments/pfp/eis/antibodies/pharmacy_catalog.json` is present (opened at its first record). `experiments/pfp/pfp_core/__init__.py` line 20 sets `REPO_ROOT` to the parent of `pfp_core`, which is `experiments/pfp`. `experiments/pfp/eis/domain/pharmacy_catalog.py` lines 36–44 then resolves `repo_root / "eis" / "antibodies" / "pharmacy_catalog.json"`, i.e. the deposited file, unless a byte source selects `_ic/cdc/antibodies/pharmacy_catalog.json`. `experiments/pfp/pfp_core/caller_feedback.py` line 22 imports that repository. The education map still teaches the World C miss and does not name the deposited path.

### B2-10 Renderer `error` key

`experiments/anomalon/000_oepfp/00_current_source_map.md` line 13 says `NativeImmuneFenceRenderer` reads a v1 `error` field on a v2 refusal envelope and that this is an unfixed report. `experiments/pfp/pfp/infrastructure/immune_fence.py` lines 25–30 calls `immune_fence_render` and, when `reply.value["success"]` is false, raises `ImmuneFenceRefusal(str(reply.value["error"]))`. The Rust envelope that would show a v2 field name was not opened. On the opened Python, refusal still keys `success` and `error`.

### B2-11 `OBS-03` open colour constructor

`experiments/anomalon/woland/design/P5_CROSS_PILLAR_SEAM_GLUING.md` line 130 names `OperadColour::new` as an unvalidated `String`. `code/rust/math/operad_theory/foundation/colour.rs` lines 16–24 accepts any non-empty trimmed string. No closed ten-colour check is in that function.

### B2-12 `OBS-04` `"CP"` motif

`experiments/anomalon/woland/design/P5_CROSS_PILLAR_SEAM_GLUING.md` line 131 flags `operand_ddc_motif: "CP"`. `code/rust/protocol/operad_canon/types.rs` lines 528–534 still lists values `CE`, `CM`, `CP`, `CR`, `EM`, `ID`, and the same record says `P` is not a DDC letter. The `OearsV1` trailing-`T` half of that obstruction was not re-opened.

### B2-13 `OBS-05` silent operand skip still exported

`code/rust/runtime/symbol_host_runtime/operand.rs` lines 109–154 adds `select_operands_for_injection_checked`, which returns `UnpromotedOperandRefused`. Lines 165–176 of `select_operands_for_injection` still `continue` when status is not `Promoted`. `code/rust/runtime/symbol_host_runtime/lib.rs` lines 153–155 exports both functions. The checked path does not retire the silent path.

### B2-14 `OBS-06` token-ceiling name collision

`code/rust/runtime/symbol_host_runtime/operand.rs` lines 17–19 sets `MAX_OPERAND_TOKENS` to `400` and `MAX_TOTAL_INJECTED_TOKENS` to `1200`. `code/rust/anomalon/omega_engine/crates_rs/omega_woland_bench/src/learn/warm.rs` lines 19–20 sets `MAX_OPERANDS` to `3` and `MAX_OPERAND_TOKENS` to `1200`. The same name is a per-operand ceiling in one file and a total ceiling in the other.

### B2-15 `OBS-07` Hill coefficient `1024`

`experiments/anomalon/woland/design/P5_CROSS_PILLAR_SEAM_GLUING.md` line 149 contrasts `allostery.rs` `1..=16` with `pfp_turn_loop.rs` `1024`. `code/rust/protocol/epistemic_immune_system/pfp_turn_loop.rs` lines 25–26 still sets `MAX_HILL_COEFFICIENT` to `1024`. The `1..=16` file was not opened in this pass.

### B2-16 `OBS-08` stage-count schemas

`experiments/pfp/pfp/infrastructure/yaml/stages/controller.yaml` line 3 sets `public_stage_count: 11`. `experiments/pfp/pfp/infrastructure/yaml/pfp_data_types.yaml` line 1668 sets stage `maximum: 8`, and lines 1716–1726 describe an 8-stage controller with `public_stage_count` default `8`. `experiments/pfp/pfp/infrastructure/yaml/contracts/pfp_stage_transition_contract.yaml` lines 23–24 says all 8 stages execute. `experiments/anomalon/000_oepfp/_how_to_play/10_eight_stage_pipeline.md` lines 1–19 teaches stages 1–8 and points at `pfp/domain/stages/stages.py`, a path that is not the `experiments/pfp/...` tree. `P5` line 159 already marks this clash. These schemas do not name one stage count.

### B2-17 `OBS-09` float parse remains; opened colour strings do not

`code/rust/runtime/symbol_host_runtime/prompt_artifact.rs` lines 770–777 still `parse::<f64>()` inside `float_repr` for magnitudes that contain `.`, `e`, or `E`. `code/rust/runtime/symbol_host_runtime/driver.rs` lines 213–247, in the window opened here, sets `residual_colour` to `Open`, `Closed`, or `Exact` and passes `state.current_phi1` and `state.current_gamma2` without an `as f64` cast on those lines. The colour mismatch named in older notes is not what these opened driver lines show. The float parse in `float_repr` is the remaining loss.

### B2-18 `OBS-10` `f64` in skill-garden promotion

`code/rust/protocol/operads/skill_garden.rs` line 18 types `max_candidate_fraction` as `f64`. Line 159 computes `span_days` with `as f64`. Line 171 compares that `f64` to `minimum_ledger_days as f64`. Promotion gating on this path is not exact `int` or `fractions.Fraction`.

### B2-19 `OBS-11` Signal-2-alone lockdown

`code/rust/protocol/epistemic_immune_system/pfp_turn_loop.rs` lines 138–152, branch `(false, Some(s))`, returns `DEFENSIVE_LOCKDOWN` when `severe(&s.severity)` is true and Signal 1 count is zero. No `assert_signals_independent` call is in that function. The `Rational64` / `DdcTapeEvaluator` half of `OBS-11` in `P5` line 166 was not re-opened. `OBS-01` (`P5` line 122, `mcp.rs` and `kernel::canonical`) was not re-opened and is not counted.

## Claim hygiene

1. **What this supports:** Nineteen disk-opened conflicts among scheduler cardinalities, scaffold structs, stimulus keys, digest coercion, the `p=5`/`p=7` split, unexecuted skill labels, a stale catalog map, a renderer `error` key, and `OBS-03` through `OBS-11` except the unopened halves noted above.
2. **What this does not support:** That `BoundedAdmitter` or a wired `StimulusProjectionV1` already replaces the live paths, that the `84`/`223` scaffold census was repeated, or that `OBS-01` and the `Rational64` half of `OBS-11` still match current bytes.
3. **Narrowest defensible claim:** On these `Terms`, each numbered item is a losing mechanism relative to one exact, non-coercing, non-silent host check with `AuthorityEffect: None`.
4. **Next test needed:** Replay the witnesses in B2-04, B2-05, B2-13, and B2-19 with exact integers only, and record predecessor digests.

## Directories not opened

This pass did not open these directories as trees: `experiments/anomalon/001_oelggr`, `experiments/anomalon/002_oeop`, `experiments/anomalon/003_oeeis`, `experiments/anomalon/004_oepciv`, `experiments/anomalon/006_oecogops`, `experiments/anomalon/007_oegov`, `experiments/anomalon/008_oeos`, `experiments/anomalon/009_oeops`, `experiments/anomalon/000_oepfp/curriculum`, `experiments/anomalon/000_oepfp/encyclopedia`, `experiments/anomalon/000_oepfp/grammar`, `experiments/anomalon/000_oepfp/rewriting`, `experiments/anomalon/000_oepfp/lean4`, `experiments/anomalon/000_oepfp/math`, `experiments/anomalon/005_oewoland/curriculum`, `experiments/anomalon/005_oewoland/documentation`, `experiments/anomalon/woland/design` aside from `P5_CROSS_PILLAR_SEAM_GLUING.md`, `experiments/anomalon/architecture_review/swarm3/families`, `experiments/anomalon/architecture_review/swarm3/tfq2520_vector_pilot`, `code/rust/anomalon/omega_engine/crates_rs/omega_woland`, and `C:/Users/a343o/source/repos/anomalon`.
