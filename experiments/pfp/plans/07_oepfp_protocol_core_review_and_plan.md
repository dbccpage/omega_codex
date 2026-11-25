# Review & Migration Plan: `004_oepfp` and `anomalon/omega_engine_pfp` Protocol Core

**AuthorityEffect:** None.  
**GenesisEffect:** None.  
**Status:** `PROPOSED` (awaiting human review — no execution started).  
**Terms (`holds_on`):** Read-only inspection of `education/9_omega_engine_documentation/004_oepfp/`, `anomalon@98fca6ef5ee7468797c4f3f7a36b639bf0ab1303:omega_engine_pfp/`, `proposal_fidelity_protocol_pfp@7f3eb7d14e7a02b032844f34680acd3e8ba2655a:pfp/`, and `anomalon@98fca6ef:omega_engine/crates_rs/{omega_symbol_game,omega_symbol_game_runtime}`; zero new runtime code written outside `pfp_data/` move updates and `experiments/pfp/README.md`.

---

## 1. Source Inventory & Scale Comparison

| Source Tree | Pinned Snapshot | Observed Size | Notable Contents & Delta |
|---|---|---:|---|
| Local [`004_oepfp/`](../../../education/9_omega_engine_documentation/004_oepfp/README.md) | Checked-in `omega_codex` tree (`00_current_source_map.md` review date `2026-11-16`) | Hub, `_how_to_play/`, `curriculum/` (`000_beginners` + master specs), `levels/`, `math/`, `grammar/`, `docs/`, `rewriting/`, `lean4/` (`2` `.lean` files) | Records pilot defects, `pilot_001`/`pilot_002` falsifications vs `pilot_003` (`c054`), `CarrierOrigin.lean` (`81` lines), and `ThymusScreening.lean` (`264` lines). |
| `proposal_fidelity_protocol_pfp` (`pfp/`) | `7f3eb7d14e7a02b032844f34680acd3e8ba2655a` | `5,790` files (`infrastructure/` 4,572, `tests/` 451, `domain/` 440, `workflows/` 115, `use_cases/` 50, `documentation/` 50, `entrypoints/` 34, `fixtures/` 21, `packet_schemas/` 14, `regimes/` 5, `formal/` 4) | Original PFP package before Anomalon relocation; includes `formal/` (`4` files) not duplicated verbatim in `omega_engine_pfp/formal/` (empty). |
| `anomalon` (`omega_engine_pfp/`) | `98fca6ef5ee7468797c4f3f7a36b639bf0ab1303` | `11,557` files (`tests/` 6,322, `infrastructure/` 4,443, `domain/` 371, `workflows/` 175, `use_cases/` 51, `documentation/` 49, `entrypoints/` 35, `fixtures/` 25, `experiments/` 14, `packet_schemas/` 14, `regimes/` 5, `convergence/` 6, `ffi.py`, `shelf.py`, `projection.py`, `RETIRED_TESTS.json`, `PILOT_CORPUS_RETIRED.md`) | Expanded Anomalon live package; explicitly retires the old fixed pilot grid (`PILOT_CORPUS_RETIRED.md`, `RETIRED_TESTS.json`), adds `convergence/`, `projection.py`, `shelf.py`, `workflows/wf52_offline..wf54_offline`, and `workflows/port_from_pfp.py`. |
| `anomalon` Rust (`omega_symbol_game`, `omega_symbol_game_runtime`) | `98fca6ef5ee7468797c4f3f7a36b639bf0ab1303` | `omega_symbol_game` + `omega_symbol_game_runtime` | Host-side Rust verifiers (`verify_phi2..4`, `verify_wall_functionals`, `packet_wire.rs`, `immune_fence.rs`, `cochain.rs`, `lean_verify.rs`, `aggregate_rules/`). |

---

## 2. Core Protocol Elements Extracted from `004_oepfp` & `omega_engine_pfp`

1. **Four-Axis Separation & Non-Authority:** `prompt`, `packet`, `stage`, and `mode` are orthogonal; a prepared prompt, schema-valid reply, or pre-stage-5 prefix never constitutes mathematical acceptance (`AuthorityEffect: None`).
2. **Domain Aggregates & Kernel Contracts (`omega_engine_pfp/domain/`):**
   - `cochain.py`, `evaluator.py`, `packet_codec.py`, `pfp_ingress.py`, `carrier_decoding.py`, `glyph_calculus.py`, `calculus_receipt.py`, `survivor_dedup.py`, `row_rederivation.py`, `modes.py`, `presentation_pins.py`, `admission.yaml` (legacy name; reconstructed under `terms` in `omega_codex`).
3. **Eight-Stage Pipeline & Turn Orchestration (`omega_engine_pfp/use_cases/`):**
   - `drive_turn.py`, `execute_stage_pipeline.py`, `abstention_governor.py`, `evaluate_gates.py`, `pfp_stages.py`, `pfp_proposal.py`, `pfp_mode_checks.py`, `symbol_turn_service.py`, `verify_contracts.py`, `verify_glyph_reply.py`.
4. **Twelve Packet Schemas (`omega_engine_pfp/packet_schemas/`):**
   - `packet_envelope_v2.schema.json`, `prompt_artifact_v1.schema.json`, `candidate_artifact_v1.schema.json`, `evaluation_receipt_v1.schema.json`, `elimination_receipt_v1.schema.json`, `coboundary_score_v1.schema.json`, `code_change_proposal_v1.schema.json`, `llm_turn_v1.schema.json`, `kill_condition_refusal_map_v1.json`, `rust_prime_host_description_v1.schema.json`, `rust_prime_host_request_v1.schema.json`, `rust_prime_host_outcome_v1.schema.json`.
5. **Four Bounded Regimes (`omega_engine_pfp/regimes/`):**
   - `regime_branch_o_observational.v1.txt`, `regime_branch_q_opaque_normalizer.v1.txt`, `regime_branch_u_undecidable.v1.txt`, `regime_fence_only.v1.txt`, indexed by `regime_manifest.json`.
6. **Two Existing Core-Only Lean 4 Modules (`004_oepfp/lean4/`):**
   - [`CarrierOrigin.lean`](../../../education/9_omega_engine_documentation/004_oepfp/lean4/CarrierOrigin.lean) (`81` lines): formalizes `CarrierOriginStatus`, the 7 `ProtoSupport` obligations (`has_support` .. `has_markability`), `Simplex1`, `no_difference_without_distinguishability`, and `nilpotency_composition`.
   - [`ThymusScreening.lean`](../../../education/9_omega_engine_documentation/004_oepfp/lean4/ThymusScreening.lean) (`264` lines, zero imports): mechanizes Lemma C (`sound_all_iff`, `never_rejects_all_iff`, `both_all_iff`, `thymus_admit_iff`, `self_panel_soundness`, `self_panel_sound_for_every_panel`) and the exact negative control (`control_not_sound`, `control_implication_fails`) demonstrating that when screened predicate `P` and executed predicate `E` differ, a detector can pass self-panel screening yet still fire on a self record. **Direct reuse target:** import/reconcile Lemma C directly into `experiments/pfp/eis/lean4/`!

---

## 3. Six Documented Defects in `004_oepfp` / `omega_engine_pfp` (Must Fix During Migration)

Directly recorded in [`004_oepfp/README.md`](../../../education/9_omega_engine_documentation/004_oepfp/README.md) and [`00_current_source_map.md`](../../../education/9_omega_engine_documentation/004_oepfp/00_current_source_map.md):

1. **Stale Pharmacy Path (`caller_feedback.py`):** Default store resolves `eis/antibodies/pharmacy_catalog.json` (absent in `anomalon`), rather than the live catalog path. *Fix:* Explicit injected catalog path failing closed (`CATALOG_MISSING`) instead of silent fallback.
2. **Envelope Version Skew (`NativeImmuneFenceRenderer`):** Reads a v1 `error` field on a v2 refusal envelope. *Fix:* Strict versioned envelope schema (`packet_envelope_v2`) with typed decode errors.
3. **Accounting & Budget Bypass (`model_backends.py` & `openrouter_seat_gateway.py`):** Unconditional `BudgetExceeded` at `:206`, missing token counts defaulting to `0` (`:283`), unguarded `choices` (`:285`), omitted `seed` (`:222`), and `openrouter_seat_gateway.py:243-248` booking transport errors after send as `0 µUSD` before falling back. *Fix:* Integer micro-USD accounting with non-zero booked-on-send invariants and strict schema checks before decoding replies.
4. **Refusal Accepted as Pass (`pilot_runner.py:562-563`) & Unpopulated Lineage:** Grade function accepted `{"answer":3,"status":"REFUSED"}`, and `prompt_types.yaml` lineage stayed empty in run receipts. *Fix:* Explicit refusal-separation gate (inspired by `ThymusScreening.lean` + `wf07_typed_refusal`) and mandatory lineage binding.
5. **Evaluator Leakage (`pilot_001`, `pilot_002`) & Circular Certificates:** Regex-grading prompt vocabulary (`"decoy"`, `"witness"`), hardcoded `score=5.0`, and synthetic arithmetic errors in R7/A4. *Fix:* Independent exact-arithmetic host oracles (`c054`-style blind grading) with zero prompt-echo grading.
6. **Prompt Version Drift:** `versioned/README.md` cited `v1.0.3` while `numbered_prompts.py:33` selected `v1.0.4`, alongside nonexistent `golden_prompts/`/`examples/`/`originals/` paths. *Fix:* Content-addressed manifest pinning exact active version bytes.

---

## 4. Distribution Map into `experiments/pfp/`

| `omega_engine_pfp` / `004_oepfp` Component | Target Location in `experiments/pfp/` | Rationale |
|---|---|---|
| `pfp_data/` (`28` `.md` + `5` `.yaml`, moved from `experiments/pfp_data/`) | [`../pfp_data/`](../pfp_data/owe_200.md) | **Done** — combined Symbol-Game runs & seed packets now sit inside `experiments/pfp/pfp_data/` (`fugu/` updated). |
| `ThymusScreening.lean` (Lemma C `P = E` theorem) & `NativeImmuneFenceRenderer` fixes | [`../eis/`](../eis/README.md) | Strengthens `eis/` Day 1–2 Thymus screening and v2 refusal rendering. |
| `prompt_artifact_v1`, prompt lineage binding, `pilot_003` blind grading discipline | [`../pciv/`](../pciv/README.md) | Prevents `pilot_001`/`pilot_002` grading leakage and unpopulated prompt lineage. |
| `packet_envelope_v2`, `evaluation_receipt_v1`, `elimination_receipt_v1`, 4-regime manifest, `abstention_governor`, `drive_turn`, `execute_stage_pipeline` | [`../workflows/`](../workflows/README.md) (or shared `protocol/` — see **C-01**) | Governs bounded 8-stage turn execution, regime selection, and accounting without `model_backends.py` leaks. |
| `CarrierOrigin.lean` (`ProtoSupport`, `Simplex1` non-degeneracy, `d1 ∘ d0 = 0`) & `cochain.py` | [`../workflows/`](../workflows/README.md) / [`../operads/`](../operads/README.md) | Connects PFP stage packets to finite cochain/difference witnesses (`PrimitiveDifference`). |
| `RETIRED_TESTS.json`, `PILOT_CORPUS_RETIRED.md`, `4572`–`6322` historical `infrastructure`/`tests` files | **Excluded (pinned by SHA only)** | Never bulk-copy retired pilot corpora (`204` legacy folders) or `6,322` unmigrated tests. |

---

## 5. Human Review Checkpoints (`C-01`–`C-04`)

| Checkpoint | Question for Human Review | Options | Default Recommendation |
|---|---|---|---|
| **C-01** | Where should the shared `omega_engine_pfp` turn/packet/stage/regime core (`packet_envelope_v2`, `drive_turn`, 4 regimes, `abstention_governor`, `CarrierOrigin.lean`) live? | **(A)** Inside [`workflows/`](../workflows/README.md) as the protocol turn-loop & packet-runtime pillar; **(B)** Create a dedicated `experiments/pfp/protocol/` (or `core/`) sibling folder alongside the 6 existing pillars. | **(A)** Keeps the 6-pillar folder taxonomy intact (`operads`, `eis`, `pciv`, `actors`, `institutions`, `workflows`) plus `pfp_data/`. |
| **C-02** | How should `ThymusScreening.lean` from `004_oepfp/lean4/` be handled? | **(A)** Port/integrate Lemma C (`sound_all_iff`, `self_panel_soundness`, `control_not_sound`) directly into `experiments/pfp/eis/lean4/`; **(B)** Keep it only in `004_oepfp/lean4/`. | **(A)** Directly closes the `P != E` screen-vs-matcher gap in `eis/`. |
| **C-03** | Should `experiments/pfp/actors/` (`011_oewoland`) and `experiments/pfp/institutions/` (`013_oegov`) / `workflows/` (`019_oeops`) also receive dedicated 2-file `v0.0` + 7-day plan docs before any execution begins? | **(A)** Yes, write matching detailed plans for `actors/`, `institutions/`, and `workflows/` next; **(B)** Review and begin `eis/` (and/or `operads/` Day 2) first using `02_sibling_pillars_migration_plans.md`. | **(B)** `02_sibling_pillars_migration_plans.md` already covers them at blueprint depth; expand only if you want full 7-day per-file schedules for those three before starting `eis/`. |
| **C-04** | Confirm [`fugu/`](../../../fugu/README.md) future integration | **(A)** Keep `fugu/` as the live API runner emitting into `experiments/pfp/pfp_data/`; **(B)** Eventually fold `fugu/` runners into `experiments/pfp/workflows/` during `v1.0RC`. | **(A)** for `v0.0`, **(B)** at `v1.0RC` once `workflows/` turn loop is verified. |

---

## 6. Claim Discipline Summary

1. **What this document supports:** A source-grounded review of `education/9_omega_engine_documentation/004_oepfp/` (including `CarrierOrigin.lean` and `ThymusScreening.lean`), `anomalon@98fca6ef:omega_engine_pfp/` (`11,557` files), `pfp@7f3eb7d1:pfp/` (`5,790` files), and Anomalon's `omega_symbol_game*` crates, plus six documented legacy defects and a pillar placement map.
2. **What it does not support:** Implementation of `omega_engine_pfp` runtime/stage code under `experiments/pfp/`, execution of legacy `anomalon` tests, or promotion to `dag/derivation_dag.json`.
3. **Narrowest defensible claim:** Maps the verified structure and recorded defects of `004_oepfp` and `omega_engine_pfp` onto the `experiments/pfp/` workspace, with `pfp_data/` (`33` files) moved cleanly inside `experiments/pfp/pfp_data/`.
4. **Next step needed:** Review Checkpoints **C-01**–**C-04** (together with plans `00`–`06`) and indicate which pillar `/swarm` to launch first.
