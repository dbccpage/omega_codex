# P0 — Shared $C^0$ Contract Spine Lock (`PROMPT_0_SHARED_SPINE_LOCK`)

**`policy_id`:** `SPK-001`  
**`AuthorityEffect`:** `None`  
**`prompt_id`:** `PROMPT_0_SHARED_SPINE_LOCK`  
**`generation_id`:** `0`  
**Document Role:** Phase 0 Shared Contract Spine & Leaf Spec Boundary (`experiments/woland/design/`)  
**Target Path:** `experiments/woland/design/P0_SHARED_SPINE_LOCK.md`

**Terms (`holds_on`, `supplies_terms`, `Receipt`):**
- **`holds_on`:**
  - `C:\Users\a343o\source\repos\anomalon` @ `1ccfd859ccfd9f074571f4a463ada4dd6c7b280e` (branch `fix/reconcile-local-wip-security-ea049b0a`, inspected read-only)
  - [`../90_DECOMPOSITION_AND_RECOMPOSITION_BLUEPRINT.md`](../90_DECOMPOSITION_AND_RECOMPOSITION_BLUEPRINT.md)
  - [`./00_DESIGN_INDEX.md`](./00_DESIGN_INDEX.md) and [`./05_AUTOPOIETIC_SWARM_ARCHITECTURE_AND_PROMPTS.md`](./05_AUTOPOIETIC_SWARM_ARCHITECTURE_AND_PROMPTS.md) (Section 4.1)
  - `anomalon/omega_engine_pfp/infrastructure/yaml/pfp_data_types.yaml`
  - `anomalon/omega_engine/crates_rs/omega_symbol_game/src/{invoke.rs,daemon.rs,mcp.rs,woland_support.rs}`
  - `anomalon/omega_engine/crates_rs/omega_contracts/{Cargo.toml,build.rs,src/council_canon.rs}`
- **`supplies_terms`:** Frozen $C^0$ cross-pillar contract lock consumed verbatim by `PROMPT_1_MODERN_SYMBOL_GAME_PFP` through `PROMPT_4_DDC_COHOMOLOGY_AND_WOLAND_TASKS` and checked at the `PROMPT_5_CROSS_PILLAR_SEAM_GLUING` seam review.
- **`non_authority_rule`:** All designs, schemas, cuts, and contract tables in this document carry `AuthorityEffect: None`. No automated step promotes any candidate to `PROMOTED` or `ACCEPT`.
- **`Receipt` & Legacy Identifier Rule:** A result has force only on declared `Terms` verified by a machine-checked `Receipt`. Prose uses `Terms` rather than legacy `admission` identifiers (`admission` is allowed only inside explicit code symbols) and avoids the prohibited substitute terms listed in `AGENTS.md`. Existing Rust, Python, and YAML code identifiers containing `admission` (`CandidateAdmission`, `PromptColour::admit`, `HumanAdmissionApplierV1`, `ADMISSION_RULE_A_SHA256`, `EmptyAdmission`) remain verbatim in backticks until dedicated rename changesets.

**Scope Fence Tags:**
- **`[EXISTING_OBSERVED]`**: Symbols, line spans, schemas, refusal codes, and file layouts directly inspected on disk in `anomalon@1ccfd859cc` and `experiments/woland/design/`.
- **`[PROPOSED_DESIGN]`**: Target $C^0$ consolidations, envelope unifications, build-time schema generators, and leaf crate boundaries not yet implemented in `anomalon`.
- **`[OPEN_RESIDUAL]`**: Unresolved discrepancies, compatibility aliases, or runtime gaps retained explicitly without omission.
- **`[MISSING_SOURCE_SYMBOL]`**: Prompt-cited symbols, filenames, or counts that are absent, relocated, or drifted on disk at `anomalon@1ccfd859cc`.

---

## 1. `summary`

```yaml
derived_under_policy: SPK-001
authority_effect: None
narrowest_defensible_thesis: >
  Direct inspection of anomalon@1ccfd859cc confirms that sovereign host custody
  (RuntimeOutcomeV2, RuntimeRefusalV1, InputBinding, zero-reqwest omega_context_verify,
  and omega_contracts/build.rs compile-time BCNF enforcement) already exists on disk,
  while exposing concrete $C^0$ drift (RuntimeRequestV2 absent on disk, invoke/mod.rs
  absent in favor of invoke.rs, DdcOp owned by omega_types rather than omega_operad_canon,
  4 canonical JSON encodings, generic mcp.rs schemas, woland_support / woland_support_file
  multiplexed dispatch, 36 byte-identical gate YAML duplicates, PFP-07-THE-MASTER vs
  PFP-07-MASTER drift, pfp_data_types.yaml 8-vs-11 ceiling drift, and type_register
  106/12 vs 101/7 vs 102/4 drift). Locking the 2-profile JSON cut, unified
  RuntimeRequestV2 / RuntimeOutcomeV2 / RuntimeRefusalV1 wire, omega_retinue_specs leaf
  crate boundary, and verbatim C^0 Shared Contract Table gives Prompts 1-4 a single
  consistent contract spine without touching omega_contracts/build.rs or weakening
  omega_context_verify replay isolation.
evidence_scope: >
  Read-only source, YAML, TOML, and test inspection of C:\Users\a343o\source\repos\anomalon
  at commit 1ccfd859ccfd9f074571f4a463ada4dd6c7b280e cross-checked against
  experiments/woland/design/00_DESIGN_INDEX.md through 05_AUTOPOIETIC_SWARM_ARCHITECTURE_AND_PROMPTS.md.
  No Rust or Python compilation or test execution was performed in anomalon during Prompt 0.
next_concrete_test: >
  In woland_retinue_review: check git status --short, Claim Hygiene zero-hit scan, and
  relative Markdown link resolution on P0_SHARED_SPINE_LOCK.md and 00_DESIGN_INDEX.md.
  In anomalon (implementation phase): run cargo test --offline across the core crates,
  verify omega_context_verify has zero reqwest dependency, verify cargo tree -p
  omega_contracts excludes omega_retinue_specs, and run pytest on
  test_teamwork_native_gates.py and test_type_register_types.py.
```

### 1.1 Claim Hygiene Summary

1. **What this artifact supports:**
   - A source-verified $C^0$ architectural lock reconciling the five `required_inspections` on `anomalon@1ccfd859cc`, exposing exact `[MISSING_SOURCE_SYMBOL]` and count-drift findings on disk, defining the 4-to-2 canonical JSON consolidation + versioned legacy replay decoder boundary (Task 1), specifying the `RuntimeRequestV2` / `RuntimeOutcomeV2` / `RuntimeRefusalV1` / `InputBinding` envelope and `woland_support` / `woland_support_file` retirement + build-generated `--mcp` JSON Schemas (Task 2), isolating `omega_retinue_specs` as a pure leaf crate off `omega_contracts/build.rs` (Task 3), and publishing a copy-pasteable Frozen $C^0$ Shared Contract Table for Prompts 1–4 (Task 4).
2. **What this artifact does not support:**
   - Compiled or runtime execution evidence inside `anomalon@1ccfd859cc` after any `[PROPOSED_DESIGN]` edit (Prompt 0 is a read-only design lock in `woland_retinue_review`; `anomalon` was not modified or compiled).
   - That `RuntimeRequestV2` already compiles on disk (`[MISSING_SOURCE_SYMBOL]` in `anomalon@1ccfd859cc`), or that `type_register` entries assert schema equivalence or mathematical soundness.
   - Any automated authority promotion (`AuthorityEffect: None`; `Stage10Response.authorized_by: Literal[None]`).
3. **Narrowest defensible claim:**
   - The inspected files at `anomalon@1ccfd859cc` establish the exact symbol locations, byte ceilings, closed vocabularies, `omega_contracts/build.rs` reverse dependencies, and spec drifts required to freeze a single $C^0$ spine across Tasks 1–4 while surfacing `[MISSING_SOURCE_SYMBOL]` discrepancies transparently for downstream implementation.
4. **Next test needed:**
   - Verify Prompt 0 deliverable hygiene in `woland_retinue_review` (`git status --short`, 14-term Claim Hygiene scan, banned `Terms` substitute scan, link resolution), then execute the `anomalon` offline Cargo and pytest verification suite listed in Section 5 once implementation slices begin.

### 1.2 Required Inspections Verification Ledger (`anomalon@1ccfd859cc`)

| # | Cited Inspection Target | Exact Disk Reality (`anomalon@1ccfd859cc`) | Verified Symbols & Line Spans | Honest Drift / Refusal Status |
|---|---|---|---|---|
| **1** | `omega_engine/crates_rs/omega_symbol_game/src/invoke.rs` (`RUNTIME_ACTIONS`, `RuntimeRequestV1`, `RuntimeOutcomeV2`, `RuntimeRefusalV1`, `InputBinding`) | `src/invoke.rs` (808 lines) and `src/invoke/` directory (`ports.rs`, `requests.rs`, `presentations.rs`, `wire.rs`, `woland_domain.rs`, etc.) both exist; **`src/invoke/mod.rs` does NOT exist** (`Test-Path ...invoke\mod.rs` = `False`). | `RUNTIME_REQUEST_SCHEMA` (L64), `RUNTIME_OUTCOME_SCHEMA` (L65), `RUNTIME_REQUEST_SCHEMA_V2` (L67), `RUNTIME_OUTCOME_SCHEMA_V2` (L68), byte ceilings (L71–80), `InputBinding` (L105–110), `RuntimeRequestV1` (L185–189), `RUNTIME_ACTIONS` with `"woland_support"` & `"woland_support_file"` (L329–330), `RuntimeRefusalV1` (L567–572), `RuntimeOutcomeV2` (L576–589), `classify_runtime_error` (L611–639), `dispatch_runtime_request_v2` (L642–680). | **`[MISSING_SOURCE_SYMBOL]`:** (a) **`RuntimeRequestV2` does NOT exist anywhere in `anomalon`** (`git grep RuntimeRequestV2` returns 0 matches); `daemon.rs:43-49` defines `DaemonRequest` (`request_id: Option<String>`) and lowers it into `RuntimeRequestV1` (`daemon.rs:139-143`). (b) **`src/invoke/mod.rs` does NOT exist**; module root is `src/invoke.rs`. |
| **2** | `omega_engine/crates_rs/omega_symbol_game/src/daemon.rs` & `mcp.rs` | Both files exist (`daemon.rs`: 393 lines; `mcp.rs`: 514 lines). | `daemon.rs`: `UNIVERSAL_INPUT_DOMAIN` (L23), `MAX_LINE_BYTES` (L24), `DaemonRequest` (`#[serde(deny_unknown_fields)]`, L43–49), `compute_input_digest` (L89–93), `handle_daemon_request` with `catch_unwind` -> `PANIC_UNCAUGHT` (L170). `mcp.rs`: `MAX_MCP_MESSAGE_BYTES = 1_048_576` (L40), `MAX_ARTIFACT_MCP_MESSAGE_BYTES` (L41), `PROTOCOLS = &["2025-06-18", "2025-03-26", "2024-11-05"]` (L42), `TOOL_SET_DIGEST_CANON = "omega.canonical_json.v1"` (L45), `ANY_JSON` (L47), `tool_actions()` excluding `run_folder_seal` / `run_folder_verify` / `public_run_replay` (L51–61), `unsupported_protocol` (L75–81), `payload_schema` (L86–94), `tool_catalog` (L114–130), `tool_set_digest` (L135+), `handle_tools_call` calling v1 `dispatch_runtime_request` (L38, L248). | **`[OPEN_RESIDUAL]`:** `mcp.rs:86-94` returns generic `{"type": "object"}` for almost all actions (N44 deferred) and `mcp.rs:248` still constructs v1 `RuntimeRequestV1` instead of `RuntimeOutcomeV2`. |
| **3** | `omega_engine/crates_rs/omega_contracts/build.rs` (rebuild impact boundary) | `omega_contracts/build.rs` (767 lines) and `src/council_canon.rs` exist. | `audit::PILOT_SPEC` (`observation_cost_pilot.evidence_spec.json`, L66–79), `registry::projections::verify_projected_corpus` (L84–94), `check_council_canon` validating `council_relations.v1.yaml` BCNF via `omega_category_theory::finite_functional_dependencies` (L97, L157–199), `load_v1_dir` (L127). Cargo manifest scan across `crates_rs/` finds **8 direct dependents**: `omega_certifiers`, `omega_context_verify`, `omega_homology`, `omega_id_run`, `omega_mub`, `omega_policy`, `omega_state`, `omega_symbol_game`. | `[EXISTING_OBSERVED]`: High transitive blast radius across `crates_rs/`. Any gate/prompt/mode YAML watch in `omega_contracts/build.rs` triggers workspace-wide rebuilds. |
| **4** | `omega_engine/crates_rs/omega_operad_canon/src/lib.rs` (`OperadColour`, `DdcOp`) | `omega_operad_canon/src/lib.rs` exists; `omega_types/src/ddc_op.rs` owns `DdcOp`. | `omega_operad_canon/src/lib.rs:89` defines closed 10-variant `OperadColour` (`Audit`, `Code`, `Contract`, `Diagram`, `Ledger`, `Paper`, `Post`, `Proof`, `Receipt`, `State`; `ALL` at L103–113). Line 16 is only `pub use omega_types::ddc_op::DdcOp;`. Canonical `pub enum DdcOp` lives at `omega_types/src/ddc_op.rs:21` with `pub type DdaOp = DdcOp;` (L44) and `CANONICAL_LETTERS = ["E", "R", "C", "I", "Λ", "D", "M", "T"]` (L77). | **`[MISSING_SOURCE_SYMBOL]` (Relocation):** `DdcOp` is **not defined** in `omega_operad_canon`; it is only re-exported from `omega_types::ddc_op::DdcOp`. Legacy `omega_operad_theory::foundation::OperadColour` open string newtype also coexists (`[OPEN_RESIDUAL]`). |
| **5** | `omega_engine_pfp/infrastructure/yaml/pfp_data_types.yaml` (`SPK-001`, `AuthorityEffect`, `EvaluationStatus`) + cross-checked gate/type specs | `pfp_data_types.yaml` exists on disk alongside `stages/controller.yaml`, `modes/modes_manifest.yaml`, `gates/`, and `type_register/`. | `SPK-001` (`L9`, `L327`, `L345`, `L349`, `L684`, `L687`, `L1679`, `L1721`), `AuthorityEffect` (`L19–23`, `None`), `EvaluationStatus` (`L54–63`), `PfpStageName` 11 variants (`L1618–1633`), `PfpStageFile.stage` `minimum: 1, maximum: 8` (`L1668`), `PfpStageController.public_stage_count` `default: 8` (`L1726`). | **`[MISSING_SOURCE_SYMBOL]` / `[COUNT_DRIFT]`:** (a) `pfp_data_types.yaml:1668,1726` retains stale `8` vs `11` stages (`stages/controller.yaml` = `11`); (b) `type_register/README.md:10` claims `106` modules / `12` collisions vs `type_register.yaml` **`101` / `7`** vs AST census **`102` / `4`** problems; (c) `PFP-07-THE-MASTER` vs `PFP-07-MASTER` drift in `gate_register.yaml:30,127,132`. |

---

## 2. `process_integrity`

```yaml
derived_under_policy: SPK-001
authority_effect: None
seed_allows_theory_refutation: true
detected_prompt_biases:
  - "Prompt 0 text cites RuntimeRequestV2, invoke/mod.rs (implicitly via invoke.rs expectations), DdcOp inside omega_operad_canon, 12 type_register collisions, and 8-vs-11 stage descriptions; direct inspection refutes those exact path/count assumptions on disk and records them explicitly rather than smoothing over them."
  - "Downstream Pillar 1-4 designs risk overclaiming code parity before RuntimeRequestV2, 4->2 JSON consolidation, and omega_retinue_specs are implemented in anomalon; every unimplemented cut is fenced [PROPOSED_DESIGN] or [OPEN_RESIDUAL]."
  - "Compatibility bias could accidentally delete PFP-07-MASTER or legacy JSON replay arms; Section 3.2 and Section 4 enforce explicit versioned preservation so historical bundles and test_teamwork_native_gates.py do not regress."
should_continue: true
```

### 2.1 Explicit Refusal Path Execution (`MISSING_SOURCE_SYMBOL` & `CONTRACT_BOUNDARY_REGRESSION`)

1. **`MISSING_SOURCE_SYMBOL` Handling (Triggered & Logged Explicitly):**
   - **Rule:** *"If any cited symbol or path is absent on disk, stop and emit `MISSING_SOURCE_SYMBOL` with exact path."*
   - **Observed Triggers at `anomalon@1ccfd859cc`:**
     - `MISSING_SOURCE_SYMBOL`: `RuntimeRequestV2` is absent from `omega_engine/crates_rs/omega_symbol_game/src/` (and all of `anomalon`). On disk, `daemon.rs:43-49` defines `DaemonRequest` and lowers to `invoke.rs:185` `RuntimeRequestV1`. In this specification, `RuntimeRequestV2` is tagged `[PROPOSED_DESIGN]` + `[MISSING_SOURCE_SYMBOL]` so downstream implementation prompts create it cleanly rather than assuming it already exists.
     - `MISSING_SOURCE_SYMBOL`: `omega_engine/crates_rs/omega_symbol_game/src/invoke/mod.rs` does not exist; `src/invoke.rs` is the module root alongside `src/invoke/*.rs` submodules.
     - `MISSING_SOURCE_SYMBOL` (ownership correction): `DdcOp` is not defined in `omega_operad_canon/src/lib.rs` (L16 is a `pub use` re-export); its canonical owner is `omega_engine/crates_rs/omega_types/src/ddc_op.rs:21`.
     - `MISSING_SOURCE_SYMBOL` / `COUNT_DRIFT`: `omega_engine_pfp/type_register/README.md:10` states `106` modules and `12` public-name collisions, whereas `type_register/type_register.yaml` records `101` modules and `7` `name_collisions`, and AST inspection finds `102` modules and `4` `census_problems`.
   - **Continuation Justification (`should_continue: true`):** In accordance with `ORIGINAL_REQUEST.md` follow-up instructions, these findings are recorded in Section 1.2, Section 3, and Section 4 as explicit `[MISSING_SOURCE_SYMBOL]` and `[PROPOSED_DESIGN]` anchors rather than silently guessing symbols, allowing Prompt 0 to complete the $C^0$ contract lock honestly.
2. **`CONTRACT_BOUNDARY_REGRESSION` Handling (Fail-Closed Guard):**
   - **Rule:** *"If a proposed cut weakens `omega_context_verify` zero-`reqwest` isolation or `omega_contracts` compile-time BCNF checks, emit `CONTRACT_BOUNDARY_REGRESSION`."*
   - **Diagnostic Sub-Labels Locked into $C^0$ (`RuntimeRefusalV1.details`):**
     - `CONTEXT_VERIFY_NETWORK_DEP`: Emitted if `omega_context_verify/Cargo.toml` gains `reqwest` or any HTTP/socket dependency, or drops empty-environment (`command.env_clear()`) / `ParentDir` (`..`) refusal.
     - `HISTORICAL_REPLAY_BROKEN`: Emitted if `omega_context_verify` or `omega_replay` fails to verify archived `anomalon@1ccfd859cc` bundles under `Mode::{Historical, Evidence, CrossVersion}` after the 4-to-2 JSON canonicalization cut.
     - `CONTRACT_BCNF_REBUILD_RISK`: Emitted if `omega_contracts` depends on `omega_retinue_specs`, if `omega_contracts/build.rs` watches any gate/stage/mode/`type_register` YAML, or if `council_canon::check` BCNF verification on `council_relations.v1.yaml` is bypassed or modified.

---

## 3. `frozen_c0_contract_table`

### 3.1 Task 1 — Consolidating 4 JSON Canonicalizations to 2 + Versioned Legacy Replay Decoder `[PROPOSED_DESIGN]`

#### Inventory & Consolidation Cut

| # | Current Profile (`[EXISTING_OBSERVED]`) | Disk Locations (`anomalon@1ccfd859cc`) | Encoding & Number Rules | $C^0$ Disposition (`[PROPOSED_DESIGN]`) |
|---|---|---|---|---|
| **1** | **`omega-sorted-json-no-float-v1`** + sibling **`omega.canonical_json.v1`** | `omega_operad_theory/src/kernel/canonical.rs` (332 lines); `omega_contracts/src/improvement_canonical_json.rs` (`omega.canonical_json.v1`, used by `mcp.rs::tool_set_digest`); Python `level_engine/outward/bundles.py:553`, `coboundary_score.py:231` | Sorted keys, rejects floats and non-ASCII (`omega_operad_theory` wraps `{"domain": ..., "payload": ...}` -> `sha256:<hex>`; `omega_contracts` uses compact UTF-8 no-float). | **Retire for new envelopes:** Fold new digests onto **Profile A (`omega-canonical-v1`)** or **Profile B (`rfc8785-jcs`)** as tagged; keep read-only verification arm inside Legacy Replay Decoder for archived artifacts carrying `omega-sorted-json-no-float-v1` / `omega.canonical_json.v1`. |
| **2** | **`omega-canonical-v1`** (**Profile A**) | `omega_symbol_game_runtime/src/canonical.rs` (690 lines) + `packet_wire.rs::sorted_json_bytes` (used by `daemon.rs`, `protocol.rs`); Python `omega_engine_pfp/domain/shared_kernel/canonical.py` (505 lines) | `CanonicalValue` tagged array `["omega-canonical-v1", tag, body]`, domain-framed `framed_sha256`, rejects floats and raw U+2028/U+2029. | **RETAIN — Canonical Profile A (`omega-canonical-v1`):** Authoritative profile for domain-framed digests, exact-rational/tagged artifacts, `daemon.rs` input digests, and PFP envelopes. |
| **3** | **RFC 8785 `JCS`** (**Profile B**) | `omega_symbol_game_runtime/src/jcs.rs` (584 lines), `omega_woland/src/jcs.rs` + `crates_rs/jcs_subset.rs` (548 lines), `omega_woland/src/abstention_receipt.rs` (`strict_jcs`), Python `omega_engine_pfp/domain/services/canonical.py::rfc8785_canonical_json` | UTF-16 code-unit key order, duplicate-key rejection, ES6 number serialization bounded to safe integers `\|n\| <= 2^53 - 1` (or number-free `strict_jcs`), depth/node/byte ceilings. | **RETAIN — Canonical Profile B (`rfc8785-jcs`):** Authoritative cross-language external wire, abstention receipt, and signed bundle canonicalization profile. |
| **4** | **Python `sorted_ascii_json`** & spaced **`python_ascii_json`** | `omega_symbol_game_runtime/src/pfp_task_turn.rs:81` (`sorted_ascii_json`); `omega_woland/src/wire_json.rs:36` (`python_ascii_json`) | `json.dumps(sort_keys=True, ensure_ascii=True, separators=(',', ':'))` (integers only in `pfp_task_turn.rs`) or `(', ', ': ')` with `\uXXXX` escaping in `wire_json.rs`. | **Retire for new emissions:** Migrate `PreparedTaskTurn` & `omega_woland` new receipts onto Profile A or Profile B; preserve read-only decoding strictly in the **Versioned Legacy Replay Decoder**. |

#### Versioned Legacy Replay Decoder & `omega_context_verify` Boundary

1. **Sealed New-Emission Rule:** Every newly emitted envelope, receipt, or `tool_set_digest` stamps `canonicalization_profile: "omega-canonical-v1" | "rfc8785-jcs"`. Any new emitter requesting `omega-sorted-json-no-float-v1`, `sorted_ascii_json`, or `python_ascii_json` for a fresh bundle refuses with `LEGACY_CANON_WRITE_RETIRED`.
2. **Versioned Legacy Replay Decoder (`omega_context_verify` & `omega_replay`):**
   - `omega_context_verify` (`omega_engine/crates_rs/omega_context_verify/Cargo.toml` & `src/lib.rs`) MUST keep **zero `reqwest` or HTTP/network dependencies**, run child processes in an empty environment (`command.env_clear()`), and reject any `ParentDir` (`..`) path traversal across `Mode::{Historical, Evidence, CrossVersion}`.
   - Both `omega_context_verify` and `omega_replay` (`T3Verifier`, `RunFolder`) route hash verification exclusively by the bundle's recorded `schema_version` / `canonicalization_profile` header:
     - `"omega-canonical-v1"` -> Profile A verifier.
     - `"rfc8785-jcs"` -> Profile B verifier.
     - Legacy tags (`"omega-sorted-json-no-float-v1"`, `"omega.canonical_json.v1"`, `"sorted_ascii_json"`, `"python_ascii_json"`) -> **read-only legacy replay arms** (never re-hashed or migrated in place; failing closed with `CONTRACT_BOUNDARY_REGRESSION` / `HISTORICAL_REPLAY_BROKEN` if an archived `anomalon@1ccfd859cc` bundle diverges).

---

### 3.2 Task 2 — Unified `RuntimeRequestV2` / `RuntimeOutcomeV2` / `RuntimeRefusalV1`, `woland_support` Retirement & Build-Generated `--mcp` Schemas `[PROPOSED_DESIGN]`

#### A. Envelope Unification (`RuntimeRequestV2` `[MISSING_SOURCE_SYMBOL]` -> `[PROPOSED_DESIGN]`)

- **Current Split (`[EXISTING_OBSERVED]`):** `invoke.rs:185` defines `RuntimeRequestV1 { schema_version, action, payload }`; `daemon.rs:43-49` defines `DaemonRequest { schema_version, request_id, action, payload }`; `mcp.rs:248` bypasses `RuntimeOutcomeV2` and calls v1 `dispatch_runtime_request`. `RuntimeRequestV2` does not yet exist on disk. Additionally, `omega_symbol_game/build.rs:21` enforces `omega_engine_governance/contracts/contracts_pfp/host_runtime_request.contract.yaml` (`rust_type: "RuntimeRequestV1"`) and `host_runtime_outcome_v2.contract.yaml` (`rust_type: "RuntimeOutcomeV2"`) via `contract_shapes_build.rs`, so retiring `RuntimeRequestV1` requires updating `contracts_pfp/host_runtime_request.contract.yaml` atomically alongside the Rust struct cutover.
- **Frozen Target Contract (`[PROPOSED_DESIGN]`):**
  - **`RuntimeRequestV2`** (`#[serde(deny_unknown_fields)]` in `omega_symbol_game::invoke`, re-exported by `lib.rs` and used directly by `daemon.rs` and `mcp.rs`):
    - `schema_version: String` — fixed `RUNTIME_REQUEST_SCHEMA_V2 = "omega.symbol-game.runtime-request.v2"` (explicit `"v1"` CLI callers stay isolated behind `RuntimeRequestV1` ingress adapter until `host_runtime_request.contract.yaml` is retired).
    - `request_id: Option<String>` — optional caller correlation ID hashed to `request_id_sha256` in `daemon.rs:95-100`.
    - `action: String` — must appear in `RUNTIME_ACTIONS` (else `RUNTIME_ACTION_UNSUPPORTED`).
    - `payload: Value` — validated against the action's build-generated JSON Schema before handler dispatch.
  - **`RuntimeOutcomeV2`** (`invoke.rs:576-589`, `[EXISTING_OBSERVED]`):
    - `schema_version: String` (`"omega.symbol-game.runtime-outcome.v2"`), `action: String`, `success: bool`, `result: Option<Value>`, `refusal: Option<RuntimeRefusalV1>`, `authority_effect: String` (fixed `"None"`), `request_id_sha256: Option<String>`, `input_digest: Option<String>`, `binary_sha256: Option<String>`.
    - **Invariant:** `success == false` requires `refusal.is_some()` and `result.is_none()`; both `daemon.rs` and `mcp.rs::handle_tools_call` emit `RuntimeOutcomeV2`.
  - **`RuntimeRefusalV1`** (`invoke.rs:567-572`, `[EXISTING_OBSERVED]`):
    - `#[serde(deny_unknown_fields)]`: `code: String`, `message: String`, `locus: String`, `details: Value`.
  - **`InputBinding`** (`invoke.rs:105-110`, `[EXISTING_OBSERVED]`):
    - `action: &'static str`, `subject: Option<&'static str>`, `domain: &'static str` (binding every `RUNTIME_ACTIONS` entry to `UNIVERSAL_INPUT_DOMAIN` or a declared domain such as `port_host::REQUEST_DOMAIN = "omega.native.port-input.v1"`).

#### B. Retiring `woland_support` and `woland_support_file` Multiplexed Dispatch

- **Current State (`[EXISTING_OBSERVED]`):** `invoke.rs:329-330`, `invoke/ports.rs:38-39`, and `port_host.rs:408-409` expose `"woland_support"` and `"woland_support_file"`. Inside `src/woland_support.rs` (981 lines), `execute` (L597–613) multiplexes on `payload["operation"]` across 7 handler groups (`dispatch_finite_and_prompt`, `dispatch_gates_and_skills`, `dispatch_evidence_and_family`, `dispatch_specialization_and_routing`, `dispatch_persistence_and_receipts`, `dispatch_journal`, `omega_woland::teamwork::yardstick::execute`), while `execute_file` (L31–51) reads `{"request_file", "size", "sha256"}` with `size <= 64 * 1024 * 1024` (64 MiB), reading `size + 1` bytes and verifying `sha256:<hex>`. Observed callers, bindings, contracts, and test fixtures across `anomalon@1ccfd859cc`:
  - **Python callers & gate adapters:** `omega_engine_pfp/infrastructure/seat_transport/routing.py:28`, `omega_engine_woland/domain/native.py:42`, `omega_engine_woland/infrastructure/coda_adapter.py:1057-1059`, `omega_engine_woland/infrastructure/researcher/native_research_host.py:39`, `omega_engine_woland/infrastructure/teamwork_native_gates.py:368`, `omega_engine_pfp/infrastructure/adapters/rust_density_adapter.py:70,111`, `omega_engine_woland/entrypoints/cli.py:774`, `omega_engine_woland/domain/native_gate_check.py:254,256`, and `omega_engine_operating_system/adapters/rust_host/ffi.py:694-695`.
  - **Governance law contract twin:** `omega_engine_governance/_law/20_execution/omega_symbol_game_woland_support_contract.py` (plus sibling contract twins `omega_symbol_game_research_host_contract.py`, `tests_omega_symbol_game_lggr_joint_kernel_host_contract.py`, and `tests_omega_woland_support_candidate_audit_identity_v2_contract.py`).
  - **Rust & Python test fixtures:** `omega_engine/crates_rs/tests/omega_symbol_game/{fixtures/runtime_actions_v1.json:68,72, lggr_joint_kernel_host.rs:12, research_host.rs:22}` and `omega_engine_woland/tests/{native_boundary/test_woland_r52_03_support_port_boundary.py, test_gate_contracts.py:223, test_prior_art_native_transition_composition.py:70-77,258,273, test_teamwork_process_observation.py:37}`.
- **Retirement Plan (`[PROPOSED_DESIGN]`):**
  1. Promote each `woland_support::execute` operation (`coda_finite_evaluate`, `lggr_finite_evaluate`, `lggr_joint_kernel_soundness`, `prompt_density_observe`, `prompt_density_compare`, `forge_organize_prompt`, `forge_verify_preparation`, `project_run_reports`, `gate_schemas`, `gate_evaluate`, `native_gate_summary`, `native_gate_residual_census`, `descent_gate_evaluate`, `descent_gate_repair_cycle`, `descent_gate_jcs_canonicalize`, `skill_actions`, `skill_persist`, `council`, `scheduler_start`, `scheduler_advance`, `carrier`, `critique`, `checker_receipt`, `measurement`, `candidate_check`, `rational`, `family_validate`, `family_shape`, `family_digest`, `family_links`, `specialization_validate`, `specialization_base`, `routing_*`, `research_*`, `scene_plan_*`, `render`, `run_name`, `tape`, `trace_digest`, `receipt_id*`, `verify_reported_bundle`, `recompute_receipt`, `persist*`, `unterminated`, `crashed_entry`, `journal_*`, and `yardstick`) into explicit typed actions in `RUNTIME_ACTIONS` with individual `InputBinding`s and `#[serde(deny_unknown_fields)]` payload structs.
  2. Replace `"woland_support_file"` with a typed `RuntimeRequestV2` file-envelope wrapper (`file_ref: { request_file, size, sha256 }` bounded at `size <= 67_108_864` bytes with `size + 1` read guard and `sha256:<hex>` check) dispatched by the target `action` name rather than an untyped `"woland_support_file"` multiplexer.
  3. Update all 9 Python caller/adapter sites, the governance contract twin (`omega_symbol_game_woland_support_contract.py`), and all Rust/Python test fixtures onto the typed actions, then remove `"woland_support"` and `"woland_support_file"` from `RUNTIME_ACTIONS`, `invoke/ports.rs`, `port_host.rs`, and `mcp.rs::tool_actions()` (returning `RUNTIME_ACTION_UNSUPPORTED` on retired names).

#### C. Build-Generated Per-Action `--mcp` JSON Schemas (`omega_symbol_game/build.rs`)

- **Current Gap (`[EXISTING_OBSERVED]`):** `mcp.rs:86-94` returns generic `{"type": "object", "description": format!("the {action} request object")}` for almost every action (`parse_unified_diff` and `canonical_*` are the only exceptions), and `mcp.rs:122-128` exposes `omega_prime_host` with generic `inputSchema: {"request": {"type": "object"}}` and `outputSchema: {"type": "object"}`.
- **Target Generator (`[PROPOSED_DESIGN]`):**
  1. Generate a static Rust match table in `OUT_DIR/generated_mcp_schemas.rs` inside **`omega_symbol_game/build.rs`** (never `omega_contracts/build.rs`) using ONLY workspace-locked `[build-dependencies]` already in `omega_symbol_game/Cargo.toml:78-80` (`serde = "1.0"`, `serde_yaml = "0.9"` plus `std`), keeping `cargo build --offline` / `cargo test --offline` 100% network-free with zero new crate downloads.
  2. Extract per-action required/optional field names, JSON types, and enum sets from the action schema catalog / typed Rust request definitions and emit strict `"additionalProperties": false` JSON Schema objects for every action in `tool_actions()` (`run_folder_seal`, `run_folder_verify`, `public_run_replay` remain excluded from MCP) AND for `omega_prime_host` (`mcp.rs:122-128` `inputSchema.properties.request` and `outputSchema`).
  3. Fail the build (`panic!` in `omega_symbol_game/build.rs`) if any action in `tool_actions()` or `omega_prime_host` lacks a generated schema or falls back to bare `{"type": "object"}` outside the explicit `ANY_JSON` allow-list (`canonical_wire`, `canonical_unwire`, `canonical_json`, `canonical_bytes_hex`).
  4. Update `mcp.rs::runtime_output_schema()` (and `omega_prime_host` `outputSchema`) to match `RuntimeOutcomeV2` (`refusal` object replacing v1 `error` string) and keep `tool_set_digest` deterministic across `PROTOCOLS = &["2025-06-18", "2025-03-26", "2024-11-05"]` (migrating digest serialization from `omega.canonical_json.v1` to `omega-canonical-v1` / `rfc8785-jcs` under Task 1).

---

### 3.3 Task 4 — Verbatim Copy-Pasteable Frozen $C^0$ Shared Contract Table (For Prompts 1–4)

> **Instructions for Prompts 1–4:** Paste this entire Section 3.3 block verbatim as your authoritative $C^0$ boundary reference. Any cross-pillar change requires revising Prompt 0 (`P0_SHARED_SPINE_LOCK.md`) rather than inventing local aliases in Pillars 1–4.

#### A. Shared Types, Exact Fields & Closed Vocabularies (`C^0`)

| Contract Symbol | Canonical Owner (`anomalon@1ccfd859cc`) | Exact Fields / Closed Variants (`C^0`) | Frozen Invariant |
|---|---|---|---|
| **`RuntimeRequestV2`** `[PROPOSED_DESIGN]` *(`[MISSING_SOURCE_SYMBOL]` at `1ccfd859cc`)* | `omega_symbol_game/src/{invoke.rs, daemon.rs, mcp.rs}` | `schema_version: String` (`"omega.symbol-game.runtime-request.v2"`), `request_id: Option<String>`, `action: String`, `payload: Value` (`#[serde(deny_unknown_fields)]`) | Replaces split `DaemonRequest` + `RuntimeRequestV1` on v2 CLI, daemon, and MCP; retires `"woland_support"` & `"woland_support_file"`. |
| **`RuntimeOutcomeV2`** | `omega_symbol_game/src/invoke.rs:576-589` | `schema_version: String` (`"omega.symbol-game.runtime-outcome.v2"`), `action: String`, `success: bool`, `result: Option<Value>`, `refusal: Option<RuntimeRefusalV1>`, `authority_effect: String` (`"None"`), `request_id_sha256: Option<String>`, `input_digest: Option<String>`, `binary_sha256: Option<String>` (`#[serde(deny_unknown_fields)]`) | `authority_effect` fixed `"None"`; `success == false` requires `refusal.is_some()` and `result.is_none()`. |
| **`RuntimeRefusalV1`** | `omega_symbol_game/src/invoke.rs:567-572` | `code: String`, `message: String`, `locus: String`, `details: Value` (`#[serde(deny_unknown_fields)]`) | Deterministic `classify_runtime_error` (`SCREAMING_SNAKE`, `<ADAPTER>_REFUSED`, `RUNTIME_ACTION_UNSUPPORTED`, `PANIC_UNCAUGHT`). |
| **`InputBinding`** | `omega_symbol_game/src/invoke.rs:105-110` | `action: &'static str`, `subject: Option<&'static str>`, `domain: &'static str` | Every `RUNTIME_ACTIONS` entry binds to a declared domain (`UNIVERSAL_INPUT_DOMAIN` or adapter domain). |
| **`SwarmSpecialization`**, **`PortName` (11)** & **`ACTS` (7)** | `omega_woland/src/specialization.rs:20-100` | `WOLAND_ANCESTOR = "omega.woland.swarm.v1"`, `WOLAND_SKILL = "/woland"`, `ACTS = ["I","II","III","IV","V","VI","VII"]`; **`PortName` (11):** `WolandRuntime`, `NativeBout`, `SeatTransport`, `SgtEmission`, `ImmuneAntibodies`, `OeopLearning`, `OeopAntiSkill`, `PromptGenealogy`, `CodaEvaluation`, `LggrGluing`, `EnvelopeStore`; `BudgetDefaults { max_rounds: 1..=10, compute_budget >= 1, max_cost_microusd }` | Narrowing-only child specialization (`within` parent ports, terminals, and budget); mirrored by `OmegaEngineWolandSwarm` (`woland_swarm.py`). |
| **`RoutingTerminal` (7)** & **`PfpTerminal` (10)** | `omega_types/src/routing.rs:15-100` | **`RoutingTerminal` (7):** `CheckPassed`, `RequiresLift`, `Repair`, `Refusal`, `NoRule`, `BudgetUnknown`, `Refused`. **`PfpTerminal` (10):** `Exact`, `Verified`, `VerifiedWithResiduals`, `StabilizedSurvivor`, `NeedsExternalOracle`, `OpenObstruction`, `BlockedByEvidence`, `InfrastructureFailure`, `Refused`, `BudgetExhausted` | `OpenObstruction`, `BlockedByEvidence`, `InfrastructureFailure`, `Refused` project to `Refusal`/`Refused`; `BudgetExhausted` projects to `BudgetUnknown`. |
| **`Disposition` (11)** | `omega_woland/src/research_loop/routing.rs:18-45` | `Verified`, `VerifiedWithResiduals`, `StabilizedSurvivor`, `NeedsExternalOracle`, `RepairNextRound`, `InvalidateAndRecheck`, `InfrastructureFailure`, `BlockedByEvidence`, `Refused`, `OpenObstruction`, `BudgetExhausted` | Only `RepairNextRound` & `InvalidateAndRecheck` continue rounds; 9 variants are terminal; full `Disposition` retained alongside lossy `RoutingTerminal` projection. |
| **`BudgetLedger` & `Limits` (13)** | `omega_woland/src/research_loop/{budget.rs, mission.rs:32-66}` | `ReservationState = {Pending, Settled, Reconciled, Released}`; **`Limits` (all 13 fields + defaults):** `max_rounds: 3`, `max_model_calls: 32`, `max_total_tokens: 120_000`, `max_cost_microusd: 0`, `max_tool_calls: 64`, `max_parallel_readers: 3`, `max_questions: 8`, `max_sources: 24`, `max_tool_attempts: 2`, `max_stalled_rounds: 2`, `max_wall_seconds: 2700`, `max_model_response_bytes: 131_072`, `max_source_bytes: 16_777_216` | Never resets across retries/repairs/releases; `max_cost_microusd == 0` disables paid dispatch (never unlimited); `release` still increments `model_calls`. |
| **`PromptColour` (7 + `Custom`)** | `omega_symbol_game_runtime/src/operad.rs:23-60` | `RawTextSpan`, `Equation`, `IsolatedVariable`, `SubstitutionStep`, `RationalValue`, `InvariantWitness`, `TargetResult`, `Custom(AdmittedColour)` | `Custom` accepted solely via `PromptColour::admit` against `omega_operad_theory/src/catalog/operad_colours.v1.json` (`UNDECLARED_COLOUR` otherwise). |
| **`OperadColour` (10)** | `omega_operad_canon/src/lib.rs:89-113` | `Audit`, `Code`, `Contract`, `Diagram`, `Ledger`, `Paper`, `Post`, `Proof`, `Receipt`, `State` | Closed 10-sort meta-operad canon (`Status::{Settled, Proposed}`). |
| **`SkillOperandV1` (12 fields)** & **`OperandStatus` (3)** | `omega_symbol_game_runtime/src/operand.rs:16-45,113` | `OperandStatus = {Candidate, Promoted, Suppressed}`; **`SkillOperandV1` (12):** `operand_id: String`, `title: String`, `description: String`, `source_colour: String`, `target_colour: String`, `ddc_motif: String`, `content_bytes_len: u64`, `token_estimate: u64`, `status: OperandStatus`, `prompt_injection_text: String`, `replay_evidence_hash: String`, `authority_effect: String` | `select_operands_for_injection` injects iff `status == OperandStatus::Promoted` (`Candidate`/`Suppressed` refused with `UnpromotedOperandRefused`). |
| **`PromptGenomeV1` (8 fields)** & **`CustodyTier` (6)** | `omega_prompt_civilization/src/record.rs:70-80` | `CustodyTier = {Wild, Candidate, Reviewed, Admitted, Suspended, Revoked}`; **`PromptGenomeV1` (8):** `prompt_id`, `source_packet_refs`, `domain_model`, `parents`, `generation`, `birth_custody`, `protected_spans`, `authority_effect` *(where `prompt_id` holds `"genome_<sha256>"` computed by `compute_id` at L83–103)* | Immutable genome; execution mints `ExecutionOccurrenceV1`; protected spans enforced fail-closed (`PROTECTED_BOUNDARY_UNRESOLVED`). |
| **`AntiSkillSpecV2`**, **`AntiSkillStatus` (5)**, **`FailureClass` (12 + 12)** & **`IndependentDangerSignal` (7)** | `omega_epistemic_immune_system/src/{anti_skill.rs:15-28, danger_gate.rs}` & `omega_prompt_civilization/src/pharmacy.rs:33-58` | `AntiSkillStatus = {Proposed, Candidate, Admitted, Suspended, Retired}`; `IndependentDangerSignal = {NonZeroDualityGap, FloatInExactChannel, InvalidSignature, BoundaryLeakageDetected, TestRegressionObserved, UnmechanizedProofClaim, AdversarialPromptInfiltration}`; **`anti_skill::FailureClass` (12):** `SemanticHallucination`, `ApproximateContradiction`, `ToyPromotion`, `UnmechanizedProofClaim`, `SelfContradiction`, `DualityGapNonZero`, `BoundaryLeakage`, `UnboundPortAssumption`, `CounterfeitExactness`, `SycophanticAgreement`, `StructuralNonFit`, `StaleCensusReference`; **`pharmacy::FailureClass` (12):** `SelfCertification`, `FakeReceipt`, `ConclusionPreload`, `SchemaSemanticLaundering`, `TheoremNameLaundering`, `OptimalityHallucination`, `ComplexityHallucination`, `BranchDropExhaustion`, `PersonaAuthorityLeak`, `PrivateCotDependency`, `VersionDuplication`, `DetectRepairCoupling` | Activation requires 4-part conjunction: `Admitted` AND Signal 1 match AND independent host Signal 2 AND not `Suspended`. Signal-1-only yields `HoldUncorroborated`; model-authored Signal 2 yields `TWO_SIGNAL_COLLAPSE`. |
| **`AllostericConsensusGate`** & **`TregSupervisor`** | `omega_epistemic_immune_system/src/{allostery.rs, regulation.rs}` | `HillParameters { coefficient: 1..=16, constant > 0 }`; `AllostericConsensusGate { threshold in (0,1), cap > 0, <= 4096 sensors }`; `TregSupervisor` default `1/10`, `min_samples = 10` (`POLICY_ID = "omega.eis.false-discovery-proportion.v1"`) | Exact `BigRational` / `Ratio<u64>` / `BigUint` cross-multiplication (`FP/(TP+FP) > threshold`); zero `f64`. |
| **`DdcOp` (8)**, **`DdcDialect` (3)**, **`EpisodeStatus` (4)** & **`BinaryCochainSegment`** | `omega_types/src/ddc_op.rs:21`, `omega_woland/src/stage/ddc_tape_evaluator.rs:29`, `omega_wdp/src/ddc/{episode.rs, degree_tower.rs, parser.rs}` | `DdcOp = {ExactRepair ("E"), ResidualProjection ("R"), ContextExposure ("C"), Integration ("I"), Lift ("Λ"), Descent ("D"), Refusal ("M"), Terminalize ("T")}`; `DdcDialect = {LegacyV1, OearsV1, ExperimentalZV1}`; `EpisodeStatus = {OpenObstruction, Resolved, Refused, Terminalized}` | Canonical `DdcOp` single owner in `omega_types`; `Gamma2 > 0` forbids `Resolved` and forbids `E` (remains `OpenObstruction`); `BinaryCochainSegment` checks `d_k o d_{k-1} == 0` over `GF(2)`. |
| **`Stage10Response`** | `omega_engine_pfp/domain/bounded_contexts/symbol_game/stages/stages.py:387-395` | `stage: Literal[10]`, `terminal: StrictStr`, `routing_terminal: StrictStr`, `remaining_obligations`, `authorized_by: Literal[None]` | Human promotion firewall: `authorized_by` MUST stay `None`; automated stages never emit `PROMOTED` or `ACCEPT`. |

#### B. Exact Arithmetic vs `f64` Demarcation (`C^0`)

| Channel / Computation | Required Exact Type (`C^0`) | Prohibited Type | Refusal on Violation |
|---|---|---|---|
| **Residuals (`Phi1`, `Gamma2`, `Xi`), `DdcTapeParser`, `StepReceipt`, LGGR `Q * D`, `AllostericConsensusGate`, `TregSupervisor`, Python score/consensus** | Rust `num_rational::BigRational`, `Rational64`, `Ratio<u64>`, `Ratio<u128>`, `BigInt` / `BigUint`; Python `fractions.Fraction`, strict `int` (`type(x) is int`, rejecting `bool`) | `f32`, `f64`, Python `float`, `bool` in numeric slots | `NOT_EXACT`, `INVALID_RESIDUAL_TEXT`, `FloatInExactChannel`, `SIGNAL_OUT_OF_RANGE` (`> MAX_EXACT_BITS = 256`) |
| **Cochain Complexes (`BinaryCochainSegment`, `BinaryLinearMap`)** | `GF(2)` (`F_2` bit-packed / exact integers `<= MAX_SIMPLEX_DEGREE = 62`) | Floating-point linear algebra | `CochainIdentityViolation` (`d_k o d_{k-1} != 0`) |
| **JSON Canonicalization Numbers** | Profile A (`omega-canonical-v1`): integral / string-tagged rational only (floats refused). Profile B (`rfc8785-jcs`): safe integers `\|n\| <= 2^53 - 1` (number-free `strict_jcs` in `abstention_receipt.rs`). | Arbitrary floats in hashed verification payloads | `PFP_TASK_INVALID`, integer-safe range refusal, `FloatInExactChannel` |
| **Permitted `f64` Boundary (Explicit Isolation)** | Advisory display telemetry, approximate heuristic SBE density ordering *before* exact verification (`prompt_geometry.py` strips SBE density before digesting); `[OPEN_RESIDUAL]` `LittleDisksConfiguration` in `omega_operad_theory` | Any verdict, gate decision, digest, budget, or residual contraction | Gate refuses any `f64` input entering exact channels |

#### C. Closed Refusal Code Table & Bounded Budgets (`C^0`)

| Refusal Code | Owner Module | Trigger Condition |
|---|---|---|
| `TWO_SIGNAL_COLLAPSE` | `omega_epistemic_immune_system/src/{activation.rs, independence.rs, danger_gate.rs}` | Signal 2 authored by model, by Signal-1 matcher, shares digest/span with Signal 1, or lacks independent host observation |
| `UNPROMOTED_OPERAND_REFUSED` (`UnpromotedOperandRefused`) | `omega_symbol_game_runtime/src/operand.rs` | `OperandStatus::Candidate` or `Suppressed` attempted for prompt injection |
| `UNDECLARED_COLOUR` | `omega_symbol_game_runtime/src/operad.rs` | `PromptColour::admit` receives name absent from `operad_colours.v1.json` |
| `FORBIDDEN_AUTHORITY_FIELD` | `omega_symbol_game_runtime/src/prompt_artifact.rs:82-89` | Payload contains `passed`, `verified`, `promotion_eligible`, or `trusted` |
| `DERIVED_FIELD_MISMATCH` / `PROTECTED_BOUNDARY_UNRESOLVED` | `omega_prompt_civilization/src/record.rs:6` | Prompt genome re-derivation disagrees or protected span crosses/breaks boundary |
| `NOT_EXACT` / `SIGNAL_OUT_OF_RANGE` | `omega_epistemic_immune_system/src/allostery.rs` | Float/bool in exact sensor, `> MAX_EXACT_BITS (256)`, or `> 4096` sensors |
| `INVALID_RESIDUAL_TEXT` | `omega_wdp/src/ddc/parser.rs:83` | Malformed rational or exponent `> MAX_DECIMAL_EXPONENT (4096)` |
| `SWARM_PROVIDER_REPLY_TOO_LARGE` / `TRANSPORT_ERROR` | `omega_woland/src/providers/transport.rs` | Provider HTTP body exceeds `MAX_REPLY_BYTES` (`1_048_576`) or stream interrupts |
| `BUDGET_ARITHMETIC_OVERFLOW` / `BUDGET_INVALID` | `omega_woland/src/{research_loop/budget.rs, specialization.rs}` | `u64` spend overflow or `max_rounds` outside `1..=10` |
| `PANIC_UNCAUGHT` / `RUNTIME_REQUEST_TOO_LARGE` / `RUNTIME_ACTION_UNSUPPORTED` / `DAEMON_REQUEST_INVALID` | `omega_symbol_game/src/{daemon.rs, invoke.rs}` | Daemon panic, frame size violation, unregistered action, or invalid JSON/schema |
| `MISSING_SOURCE_SYMBOL` / `CONTRACT_BOUNDARY_REGRESSION` | Prompt 0 / `omega_context_verify` / `omega_contracts` | Cited source/symbol absent on disk, zero-`reqwest` or historical replay weakened, or `omega_contracts/build.rs` BCNF boundary breached |
| `REFUSE_EMPTY_HOLDS_ON` / `CLAIM_NO_TERMS` / `RefusalCode::EmptyHoldsOnTerms` *(Lean `DER-13000` `no_terms_refused`)* | `omega_solvers/src/cert_claim_terms_gate.rs:178,195`, `omega_woland/src/claim_terms.rs:251`, `omega_solvers/src/cert_reasoning_gates.rs:137-138` | Claim or candidate verdict submitted with empty `holds_on` term list |

**Bounded Budgets (`C^0`):**
- `COMPACT_CHAR_BUDGET = 1300` (`omega_engine_pfp/projection.py:19`)
- `MAX_OPERAND_BYTES = 1600`, `MAX_OPERAND_TOKENS = 400`, `MAX_INJECTED_OPERANDS = 3`, `MAX_TOTAL_INJECTED_TOKENS = 1200` (`omega_symbol_game_runtime/src/operand.rs:16-19`)
- `MAX_SAFE_PATTERN_CHARS = 256` (`omega_epistemic_immune_system/src/thymus.rs:12`)
- `MAX_EXACT_BITS = 256`, max consensus sensors `= 4096`, `HillParameters.coefficient in 1..=16` (`allostery.rs:29,63,164`)
- `MAX_DECIMAL_EXPONENT = 4096` (`omega_wdp/src/ddc/parser.rs:79`)
- `MAX_LGGR_CELLS = 4096` (`omega_local_green_global_red_lggr/src/lggr_v.rs:40`)
- `MAX_SIMPLEX_DEGREE = 62` (`omega_wdp/src/ddc/degree_tower.rs:7`)
- Wire ceilings: `MAX_RUNTIME_REQUEST_BYTES = 65_536`, `MAX_MCP_MESSAGE_BYTES = 1_048_576`, `MAX_REPLY_BYTES = 1_048_576`, `MAX_ARTIFACT_MCP_MESSAGE_BYTES = 12_587_008` (`12 MiB + 4096`), `execute_file` / file-relay ceiling `= 67_108_864` (`64 MiB`, `woland_support.rs:34`)

#### D. `Terms` Invariants & Legacy Identifier Retention (`AGENTS.md`, `DER-13000`)

- **Force Only on `Terms`:** A result has force only on its declared `Terms` (`holds_on` list, linked via `supplies_terms`) verified by a machine-checked `Receipt` (`omega_solvers/src/cert_claim_terms_gate.rs`; `omega_woland/src/claim_terms.rs`).
- **Non-Empty `holds_on` Gate (`REFUSE_EMPTY_HOLDS_ON` / `CLAIM_NO_TERMS` / `EmptyHoldsOnTerms`; Lean `DER-13000` `no_terms_refused`):** Any claim or verdict with an empty `holds_on` list is refused by the Rust gates (`cert_claim_terms_gate.rs:178,195`, `claim_terms.rs:251`, `cert_reasoning_gates.rs:137-138`).
- **Two-Party Agreement / No Outside Viewer:** What two observers distinguish, the records they keep, and how records cross boundaries must match on shared rows (`holds_on`); differing criteria indicate unaligned terms rather than disagreement on shared terms.
- **Prose vs Legacy Identifier Discipline:** Prose MUST use `"terms"` rather than legacy `admission` identifiers (`admission` is allowed only in explicit code symbols) and MUST avoid the prohibited substitute terms listed in `AGENTS.md`. Existing code and DAG identifiers containing `admission` (`CandidateAdmission`, `PromptColour::admit`, `immune_admission`, `HumanAdmissionApplierV1`, `ADMISSION_RULE_A_SHA256`, `EmptyAdmission`) remain verbatim in backticks until dedicated rename changesets.
- **Constitutional Non-Authority:** Every $C^0$ spec, receipt, operand, genome, and stage hand-off carries `AuthorityEffect: None` (`Stage10Response.authorized_by: Literal[None]`); automated loops never emit `PROMOTED` or `ACCEPT`.

---

## 4. `leaf_spec_crate_boundary`

### 4.1 Audited Spec Drifts & Asset Inventory Absorbed by `omega_retinue_specs`

1. **36 Duplicate Gate YAMLs (`[EXISTING_OBSERVED]`):**
   - `omega_engine_pfp/infrastructure/yaml/gates/` and `omega_engine_woland/the_master_and_margarita/gates/` each contain **36** `.yaml` files with **0 SHA-256 differences**: `22` primary gates (`01_hella_cold_syntax.yaml`..`22_ratslayer_hardware_constraint.yaml`), `10` intergates (`intergates/01_...`..`10_...`), `3` empirical gates (`empirical/01_...`..`03_...`), and `gate_register.yaml`.
   - **`[PROPOSED_DESIGN]`:** `omega_retinue_specs` owns the canonical 36-file gate spec bundle (`gates/`). The duplicate copy under `omega_engine_woland/the_master_and_margarita/gates/` is retired (or gated by an explicit byte-identical CI check during transition) while `omega_woland` and `omega_symbol_game` read gate tables directly from `omega_retinue_specs`.
2. **`PFP-07-THE-MASTER` vs `PFP-07-MASTER` Alias Preservation (`[OPEN_RESIDUAL]`):**
   - `gate_register.yaml:30` and `07_the_master_manuscript_truth.yaml` declare `"PFP-07-THE-MASTER"`.
   - `gate_register.yaml:127,132` and `intergates/{07_manufactured_consensus_audit,08_quarantine_recovery_containment}.yaml` declare `transition_to: "PFP-07-MASTER"`.
   - `omega_woland/src/native_gate_summary.rs:46-52` (`canonical_target`) and `omega_engine_woland/domain/native_gate_check.py` map `"PFP-07-MASTER" -> "PFP-07-THE-MASTER"`.
   - **Compatibility Fence:** `omega_engine_woland/tests/test_teamwork_native_gates.py:68-69` asserts BOTH `full["transitions"][6]["target_gate"] == "PFP-07-MASTER"` AND `full["transitions"][6]["canonical_target_gate"] == "PFP-07-THE-MASTER"`. `omega_retinue_specs` MUST expose canonical `"PFP-07-THE-MASTER"` alongside the explicit legacy transition alias `"PFP-07-MASTER"` until all Python/Rust tests and wire consumers migrate atomically.
3. **11 Stages & `pfp_data_types.yaml` Ceiling Fix (`[COUNT_DRIFT]`):**
   - `omega_engine_pfp/infrastructure/yaml/stages/controller.yaml:3` (`public_stage_count: 11`), `stages.py` (`STAGE_COUNT = 11`), and `pfp_data_types.yaml:1618-1633` (`PfpStageName`) declare **11 stages** (`admit`, `ideation`, `audit`, `l2_extraction`, `evaluation`, `adversarial`, `challenge_replay`, `selection`, `receipt`, `hand_off`, `evidence_plan`).
   - `pfp_data_types.yaml:1668` (`maximum: 8`) and `L1726` (`default: 8`) lag at `8`. Prompt 0 locks the canonical Symbol Game stage count at **11** inside `omega_retinue_specs` (distinct from `7` `ACTS` in `SwarmSpecialization` and `8` PFP stages in `WF_RESEARCH_PFP`).
4. **20 Modes in 5 Clusters (`[EXISTING_OBSERVED]`):**
   - `omega_engine_pfp/infrastructure/yaml/modes/modes_manifest.yaml:1-108` enumerates `20` modes grouped into `5` clusters (`cluster_1_carrier_representation` `[1,2,6,15]`, `cluster_2_internal_steering` `[3,4,5]`, `cluster_3_group_cochain_structure` `[7,8,12,13]`, `cluster_4_dialectical_adversarial` `[10,11,14,16,17,20]`, `cluster_5_foundational_mechanization` `[9,18,19]`), absorbed as typed data in `omega_retinue_specs`.
5. **`type_register` Reconciliation (`106`/`12` vs `101`/`7` vs `102`/`4`, `[MISSING_SOURCE_SYMBOL]`):**
   - `omega_engine_pfp/type_register/README.md:10` states `"106 model/enum modules and 12 existing public-name collisions"`, whereas `type_register/type_register.yaml` lists **101** modules and **7** `name_collisions`:
     1. `AuthorityEffect` (`modes.py`, `stages.py`, `authority_effect.py`)
     2. `ModeCluster` (`mode_catalog.py`, `modes.py`)
     3. `PromptPacket` (`prompts.py`, `mssn_models.py`)
     4. `PromptTemplate` (`prompts.py`, `prompt_templates.py`)
     5. `RefusalCode` (`mssn_research/packets/value_objects.py`, `shared_kernel/result.py`, `retained_profile_cec_bridge.py`)
     6. `TaskFamilyDefinition` (`symbol_game/task_families.py`, `taxonomy/task_families.py`)
     7. `TerminalStatus` (`projection_receipt.py`, `shared_kernel/result.py`)
   - AST census via `omega_engine_pfp/infrastructure/type_register.py` reports **102** modules and **4** active `census_problems`:
     1. `UNREGISTERED_TYPE_MODULE domain/prompts/pfp_prompt.py: PfpPrompt`
     2. `UNREGISTERED_TYPE_MODULE infrastructure/adapters/retained_profile_cec_types.py: ClosurePolicy, RefusalCode, TerminalKind`
     3. `REGISTERED_MODULE_DEFINES_NO_TYPE infrastructure/adapters/retained_profile_cec_bridge.py`
     4. `COLLISION_MODULES_DIFFER RefusalCode` across `mssn_research/packets/value_objects.py`, `shared_kernel/result.py`, and `retained_profile_cec_types.py`
   - **Target Fix in `omega_retinue_specs`:** Register `pfp_prompt.py` and `retained_profile_cec_types.py`, drop/reclassify `retained_profile_cec_bridge.py`, reconcile `RefusalCode` collision owners, update `type_register/README.md:10` to match the verified AST count (`102` modules and exact verified collision count), and ship a compiled collision-check invariant in `omega_retinue_specs`.
6. **Retiring Cross-Repo Relative `include_bytes!` / `include_str!` Embeds (`[EXISTING_OBSERVED]` -> `[PROPOSED_DESIGN]`):**
   - Replace relative `../../../../omega_engine_pfp/...` and `../../../../omega_engine_woland/...` embeds in `omega_woland/src/primary_gates.rs:57-81` (25 embeds), `omega_woland/src/intergates.rs:49-121` (10 embeds), `omega_woland/src/scene_plan.rs:34-36`, `omega_symbol_game/src/mssn_tower.rs:361`, and sibling relative presentation/anti-skill/custody embeds (`anti_skill_host.rs:54-56,428`, `review.rs:45`, `woland_custody.rs:191`, `invoke/presentations.rs:35`) with typed accessors exported by `omega_retinue_specs` (using workspace-internal canonical spec tables or crate-local `OUT_DIR` constants).

### 4.2 Crate Dependency Graph & `omega_contracts/build.rs` Anti-Rebuild Fence

```text
  [omega_contracts]  <-- Build.rs checks ONLY contract_canonical_definitions, PILOT_SPEC,
         |               projections, & council_relations.v1.yaml (BCNF). 100% UNTOUCHED.
         | (8 direct dependents: omega_certifiers, omega_context_verify, omega_homology,
         |  omega_id_run, omega_mub, omega_policy, omega_state, omega_symbol_game)
         v
  (ZERO edge from omega_contracts -> omega_retinue_specs!)

  [omega_retinue_specs] (Pure leaf data crate; AuthorityEffect: None; deps: std / serde only; 0 reqwest)
         ^
         | (consumed solely by runtime/spec/gate crates)
         +--- omega_woland (gates, intergates, scene plans)
         +--- omega_symbol_game (mssn_tower, generated --mcp schemas, runtime spec checks)
         +--- Python bridges (via omega_symbol_game / PyO3)
```

- **Strict Anti-Rebuild Invariant (`CONTRACT_BOUNDARY_REGRESSION` if violated):**
  1. `omega_contracts/Cargo.toml` MUST NOT depend on `omega_retinue_specs`.
  2. `omega_contracts/build.rs` and `omega_contracts/src/council_canon.rs` MUST stay **100% unmodified** — no gate YAML, stage YAML, mode YAML, or `type_register.yaml` `rerun-if-changed` lines may enter `omega_contracts/build.rs`, preserving all 8 direct reverse-dependents (`omega_certifiers`, `omega_context_verify`, `omega_homology`, `omega_id_run`, `omega_mub`, `omega_policy`, `omega_state`, `omega_symbol_game`) and transitive workspace crates from spec-edit rebuild storms.
  3. `council_canon::check` compile-time BCNF checks (`omega_category_theory::finite_functional_dependencies` on `council_relations.v1.yaml`) continue executing untouched on every `omega_contracts` build.

---

## 5. `falsifiable_gate_checks`

### 5.1 Prompt 0 Deliverable & Workspace Checks (in `woland_retinue_review`)

1. **Owned-File & Untouched-Fence Check:**
   - Run `git status --short` in `C:\Users\a343o\.gemini\antigravity\worktrees\omega_codex_1\woland_retinue_review`: only `experiments/woland/design/P0_SHARED_SPINE_LOCK.md` (untracked/added) and `experiments/woland/design/00_DESIGN_INDEX.md` (modified) may appear. `01`–`05`, `../00`–`../90`, `../_archive/`, and `C:\Users\a343o\source\repos\anomalon` MUST have zero changes.
2. **Claim Hygiene & `Terms` Automated Scan:**
   - Scan `experiments/woland/design/P0_SHARED_SPINE_LOCK.md` and `experiments/woland/design/00_DESIGN_INDEX.md` diffs against the 14-token Claim Hygiene ban list in `AGENTS.md` / `ab_coda_claim_hygiene_unhedged_verbs.json` and the banned `Terms` substitutes in `AGENTS.md` (excluding exact backticked legacy identifiers such as `CandidateAdmission` and `UNIVERSAL_INPUT_DOMAIN`): **0 hits required**.
3. **Section & Link Integrity Check:**
   - Verify all 5 `output_contract.required_sections` headings (`summary`, `process_integrity`, `frozen_c0_contract_table`, `leaf_spec_crate_boundary`, `falsifiable_gate_checks`) are present and every relative Markdown link in `P0_SHARED_SPINE_LOCK.md` and `00_DESIGN_INDEX.md` resolves on disk.

### 5.2 Downstream `anomalon` Implementation Falsification Gates (`[PROPOSED_DESIGN]`)

| Gate ID | Target Invariant | Executable Command / Assertion (`anomalon`) | Falsifier (What Turns It Red) |
|---|---|---|---|
| **G-P0-01** | Core Rust Workspace & Zero-`reqwest` Replay | `cargo test --offline --manifest-path omega_engine/crates_rs/Cargo.toml -p omega_contracts -p omega_policy -p omega_sandbox -p omega_context_verify -p omega_symbol_game_runtime -p omega_symbol_game -p omega_woland -p omega_epistemic_immune_system -p omega_prompt_civilization -p omega_wdp -p pfp_operads` | Any compilation/test failure, any `reqwest` edge inside `cargo tree -p omega_context_verify`, or failure of an archived `anomalon@1ccfd859cc` bundle under `Mode::Historical`. |
| **G-P0-02** | `omega_contracts/build.rs` Anti-Rebuild Fence | `git diff -- omega_engine/crates_rs/omega_contracts/build.rs omega_engine/crates_rs/omega_contracts/src/council_canon.rs` + `cargo tree -p omega_contracts` | Non-empty diff on `omega_contracts/build.rs` / `council_canon.rs`, or appearance of `omega_retinue_specs` inside `cargo tree -p omega_contracts`. |
| **G-P0-03** | Task 2 Envelope & `--mcp` Schema Completeness | `omega_symbol_game --mcp` `tools/list` + `invoke` / `daemon` v2 tests | Any `tool_actions()` entry outside `canonical_*` returning `{"type": "object"}` without `"properties"`/`"additionalProperties": false`, `"woland_support"` / `"woland_support_file"` still accepted on v2 `RUNTIME_ACTIONS`, or `mcp.rs` returning v1 outcome shape without `RuntimeOutcomeV2`. |
| **G-P0-04** | Task 3 `PFP-07` Alias & `type_register` Census | `py -3.12 -m pytest omega_engine_woland/tests/test_teamwork_native_gates.py omega_engine_pfp/tests/types/test_type_register_types.py` | Breakage of `target_gate == "PFP-07-MASTER"` / `canonical_target_gate == "PFP-07-THE-MASTER"`, stage ceiling `< 11`, or non-empty AST `census_problems` (`UNREGISTERED_TYPE_MODULE`, `REGISTERED_MODULE_DEFINES_NO_TYPE`, `COLLISION_MODULES_DIFFER`). |

### 5.3 Relative Link Integrity Table (`experiments/woland/design/P0_SHARED_SPINE_LOCK.md`)

| Link Target | Resolved Path in `woland_retinue_review` |
|---|---|
| [`./00_DESIGN_INDEX.md`](./00_DESIGN_INDEX.md) | `experiments/woland/design/00_DESIGN_INDEX.md` |
| [`./05_AUTOPOIETIC_SWARM_ARCHITECTURE_AND_PROMPTS.md`](./05_AUTOPOIETIC_SWARM_ARCHITECTURE_AND_PROMPTS.md) | `experiments/woland/design/05_AUTOPOIETIC_SWARM_ARCHITECTURE_AND_PROMPTS.md` |
| [`../90_DECOMPOSITION_AND_RECOMPOSITION_BLUEPRINT.md`](../90_DECOMPOSITION_AND_RECOMPOSITION_BLUEPRINT.md) | `experiments/woland/90_DECOMPOSITION_AND_RECOMPOSITION_BLUEPRINT.md` |
