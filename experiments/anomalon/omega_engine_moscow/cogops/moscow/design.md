# Cognitive Operations Component Design & Architecture (`cog_ops`)

**AuthorityEffect:** None.  
**GenesisEffect:** None.  
**Terms (`holds_on`, `supplies_terms`, `Receipt`):** This component design document holds only on its declared inspection **terms**: direct read-only inspection of `experiments/pfp/ops/adversary/domain/intergates/cogwar_shield.py`, `experiments/pfp/pfp/infrastructure/yaml/gates/intergates/`, `experiments/pfp/docs/04_CRITIQUE_AND_DISSENT_RECORD.md`, `experiments/woland/`, `code/rust/wdp/`, `education/anomalon/006_oecogops/`, and `C:\Users\a343o\source\repos\anomalon\omega_engine_cognitive_operations/`. Markdown prose carries zero operational authority.

---

## 1. Component Identity & Three-Source Provenance (AC-1)

**Cognitive Operations (`cog_ops`)** implements static and structural cognitive-exploitation/defense probes, fictional-apparatus/bureau taxonomy catalogs, Witnessed Difference Programme (`WDP`) mutation/budget/provenance adapters, and deterministic bout dispatch into Woland (`AuthorityEffect: None`).

| Source Root | Verified Artifacts on Disk | Role in Phase 1 Mapping |
|---|---|---|
| **`experiments/pfp/`** (`omega_codex_1`) | `[NONE_DIRECT]` for a standalone `cognitive_operations` package under `experiments/pfp/`; cross-referenced via `experiments/pfp/ops/adversary/domain/intergates/cogwar_shield.py` (`check_claim_hygiene`, `check_four_part_summary`, `check_false_urgency`, `check_sycophantic_yielding`), `experiments/pfp/pfp/infrastructure/yaml/gates/intergates/05_false_urgency_desensitization.yaml`, `experiments/pfp/pfp/infrastructure/yaml/gates/intergates/09_deception_countermeasure_tie.yaml`, and `experiments/pfp/docs/04_CRITIQUE_AND_DISSENT_RECORD.md` (`CHAL-01`–`CHAL-12`). | Supplies the World A defensive cognitive-warfare intergate checks and claim-hygiene enforcement references. |
| **`experiments/woland/`** (`omega_codex_1`) | `experiments/woland/02_WOLAND_RETINUE_GATES_AND_TEAMWORK.md`, `experiments/woland/03_WOLAND_RESEARCH_PROVIDERS_AND_DIGESTION.md`, `experiments/woland/06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md`, `experiments/woland/90_DECOMPOSITION_AND_RECOMPOSITION_BLUEPRINT.md` | Reviews Woland cognitive screening (`CognitiveScreenPort`), intergates (`01`–`10`), `omega_wdp` coupling, and OEEIS/OEOP defense cross-links. |
| **Live `omega_codex_1` Education & Rust** | `education/anomalon/006_oecogops/00_index.md`, `education/anomalon/006_oecogops/00_cognitive_operations_foundations.md`, `education/anomalon/006_oecogops/01_apparatus_bureaus_and_swarm_dynamics.md`, `education/anomalon/006_oecogops/02_cognitive_warfare_gate_and_defense_registry.md` (note: `education/0_anomalon_repo/` [HISTORICAL_PATH_MOVED] was renamed on disk to `education/anomalon/`), plus `code/rust/wdp/mutation_suite.rs`, `code/rust/wdp/observation_cost.rs`, `code/rust/wdp/measurement_packet.rs` | World B education hub (`006_oecogops`) and sovereign Rust WDP modules (`omega_wdp`) that `cog_ops` adapters target. |
| **`C:\Users\a343o\source\repos\anomalon\`** (`[EXTERNAL_ANOMALON]`) | `C:\Users\a343o\source\repos\anomalon\omega_engine_cognitive_operations\frontend\cli\main.py`, `C:\Users\a343o\source\repos\anomalon\omega_engine_cognitive_operations\controllers\examine.py`, `C:\Users\a343o\source\repos\anomalon\omega_engine_cognitive_operations\infrastructure\probes\authority_frontmatter.py`, `C:\Users\a343o\source\repos\anomalon\omega_engine_cognitive_operations\infrastructure\probes\domain_import_boundary.py`, `C:\Users\a343o\source\repos\anomalon\omega_engine_cognitive_operations\infrastructure\probes\dossier_binding.py`, `C:\Users\a343o\source\repos\anomalon\omega_engine_cognitive_operations\infrastructure\probes\vacuous_test.py`, `C:\Users\a343o\source\repos\anomalon\omega_engine_cognitive_operations\infrastructure\probes\dispatch.py`, `C:\Users\a343o\source\repos\anomalon\omega_engine_cognitive_operations\infrastructure\apparatus_catalog_reader.py`, `C:\Users\a343o\source\repos\anomalon\omega_engine_cognitive_operations\infrastructure\binding_catalog.py`, `C:\Users\a343o\source\repos\anomalon\omega_engine_cognitive_operations\infrastructure\wdp_mutation_suite_adapter.py`, `C:\Users\a343o\source\repos\anomalon\omega_engine_cognitive_operations\infrastructure\wdp_observation_budget_adapter.py`, `C:\Users\a343o\source\repos\anomalon\omega_engine_cognitive_operations\infrastructure\wdp_provenance_output_gate_adapter.py`, `C:\Users\a343o\source\repos\anomalon\omega_engine_cognitive_operations\documentation\ccric_apparatus.yaml`, `C:\Users\a343o\source\repos\anomalon\omega_engine_cognitive_operations\documentation\basis_manifest.json`, `C:\Users\a343o\source\repos\anomalon\omega_engine_cognitive_operations\documentation\bureaus\01_bureau_interrogation_and_infiltration.yaml`, `C:\Users\a343o\source\repos\anomalon\omega_engine_cognitive_operations\use_cases\run_bout.py`, `C:\Users\a343o\source\repos\anomalon\omega_engine_cognitive_operations\use_cases\cognitive_warfare\operation_pokrov_emitter.py` | Complete World C Clean Architecture implementation of `omega_engine_cognitive_operations` (`domain/`, `use_cases/`, `controllers/`, `infrastructure/`, `frontend/`, `documentation/`, `tests/`). |

---

## 2. Cognitive Exploitation & Defense Probes

In `C:\Users\a343o\source\repos\anomalon\omega_engine_cognitive_operations\infrastructure\probes\`, four deterministic static probes are routed by `DispatchRunner` (`dispatch.py`) according to `ProbeId`:
1. **`authority_frontmatter` (`authority_frontmatter.py`):** Scans artifact/document frontmatter to detect illicit authority claims or missing `AuthorityEffect: None` declarations.
2. **`domain_import_boundary` (`domain_import_boundary.py`):** Enforces Clean Architecture inward-only dependencies inside domain modules (detecting upward imports of `infrastructure`, `controllers`, or `frontend`).
3. **`dossier_binding` (`dossier_binding.py`):** Verifies dossier concept references against bound `FilesystemBindingCatalog` identifiers (`bound_ids`), flagging dangling or unbound citations.
4. **`vacuous_test` (`vacuous_test.py`):** Detects vacuous or non-falsifying test bodies (e.g., bare passes, missing assertions, or unconditional returns).
5. **`DispatchRunner` (`dispatch.py`):** Routes `ProbeId` (`VACUOUS_TEST`, `AUTHORITY_FRONTMATTER`, `DOSSIER_BINDING`, `DOMAIN_IMPORT_BOUNDARY`) to its adapter and fails closed with `Err(Refusal(RefusalCode.UNKNOWN_PROBE, ...))` on unrecognized probes.

Alongside these static probes, `use_cases/run_bout.py` collects structured `Finding` and `Antibody` records into `JsonlLedger` or `MemoryLedger` and `use_cases/cognitive_warfare/operation_pokrov_emitter.py` + `use_cases/manipulate_council_governance.py` + `use_cases/audit_council_vulnerability.py` model adversarial governance manipulation and defensive counter-auditing.

---

## 3. Apparatus, Bureau & Basis Catalogs

`C:\Users\a343o\source\repos\anomalon\omega_engine_cognitive_operations\documentation\` houses three machine-readable registries read through `infrastructure/apparatus_catalog_reader.py` and `infrastructure/binding_catalog.py`:
- **`ccric_apparatus.yaml` (`omega.worldbuilding.fictional_apparatus.v1`, `fictional: true`, `authority_effect: None`):** Defines the fictional CCRIC ("The Labyrinth") taxonomy comprising **10 main directorates** (`d01_agent_recruitment` through `d10_technical_operations_and_surveillance`) and **12 special departments/bureaus** (`b01_strategic_deception_analytical_center` through `b12_manipulator_training_academy`).
- **`documentation/bureaus/` (`16` YAML files):** Contains `01_bureau_interrogation_and_infiltration.yaml`–`04_bureau_mole_hunting.yaml` (operational counter-intelligence bureaus) and `b01_strategic_deception_analytical_center.yaml`–`b12_manipulator_training_academy.yaml` (matching the 12 CCRIC bureaus). Note `documentation/special_access_programs/` (`ana_000`–`ana_003`) holds fictional council-member and competence-ladder YAML specifications for red-team simulation.
- **`basis_manifest.json`:** Registers **27** basis domains (including `cognitive_science`, `cognitive_warfare`, `cognitive_exploits`, `epistemology`, `mathematics`, `physics`, `quantum_theory`, `semiotics`, `software_architecture_and_development`) mapped onto `.anomalon/cognition/universal_basis/*.jsonl` plus `universal_morphisms.jsonl` (`L169 structural equivalence`).

---

## 4. WDP Observation Budget, Mutation Suite & Provenance Adapters

`cog_ops` connects to sovereign `omega_wdp` verification through three dedicated infrastructure adapters under `C:\Users\a343o\source\repos\anomalon\omega_engine_cognitive_operations\infrastructure\`, explicitly failing closed whenever a Rust action is unexposed:

| Adapter Module | Target Rust Owner (`omega_wdp`) | Current Runtime Boundary & Fail-Closed Status |
|---|---|---|
| **`wdp_mutation_suite_adapter.py`** (`NativeSuiteKernel`) | `omega_wdp::mutation_suite` (`code/rust/wdp/mutation_suite.rs`) | Dispatches `ACTION = "wdp_mutation_suite_analyse"` over `RustSymbolGameHost.invoke_runtime(...)`. Raises `BridgeRefusal` (`VERIFIER_ADAPTER_UNAVAILABLE` / `NATIVE_REFUSED` / `NATIVE_REPLY_INVALID`) on transport failure or refusal; never falls back to Python. |
| **`wdp_observation_budget_adapter.py`** (`WdpObservationBudgetAdapter`) | `omega_wdp::observation_cost::solve` & `omega_wdp::realizable_observation` (`code/rust/wdp/observation_cost.rs`) | Supports `ActionObservationRequest` (delegated via `WdpObservationPlanner.plan_actions` to `omega_wdp_action_host`), whereas legacy `ObservationBudgetRequest` explicitly fails closed with `Err(Refusal(RefusalCode.EXECUTION_UNAVAILABLE, "native_owner_unexposed: ..."))` because `observation_cost::solve` and `realizable_observation` lack exposed host actions on that path. |
| **`wdp_provenance_output_gate_adapter.py`** (`WdpProvenanceOutputGateAdapter`) | `omega_wdp::measurement_packet::evaluate_quantum_measurement` (`code/rust/wdp/measurement_packet.rs`) | Delegates to `WdpOutputGate`, failing closed with `Err(Refusal(RefusalCode.EXECUTION_UNAVAILABLE, "native_owner_unexposed: ..."))` until a host action exposes `omega_wdp::measurement_packet::evaluate_quantum_measurement`. |

---

## 5. `WolandBoutRequestV1` Dispatch from `cog_ops` (`frontend/cli/main.py`)

`C:\Users\a343o\source\repos\anomalon\omega_engine_cognitive_operations\frontend\cli\main.py` is the thin CLI boundary connecting `cog_ops` static probing directly to Woland:
1. Parses `--kind`, `--path`, `--probe`, `--ledger-dir`, `--root` via `controllers/examine.py::to_command`.
2. Runs `use_cases/run_bout.py::execute(...)` using `FilesystemSubjectReader`, `DispatchRunner`, `JsonlLedger`/`MemoryLedger`, and `FilesystemBindingCatalog`, producing a deterministic `receipt` (`receipt.findings`, `receipt.antibodies`, `receipt.script`).
3. Dynamically imports `WolandBoutRequestV1` (`omega_engine_woland.domain.models`), `generate_task_key` (`omega_engine_woland.entrypoints.cli`), and `build_woland_service` (`omega_engine_woland.runtime`). If Woland is unavailable, returns `EXECUTION_UNAVAILABLE` (exit code `1`) rather than fabricating a run.
4. Constructs `WolandBoutRequestV1(objective=..., task_key=..., carrier_context={"subject_path", "subject_kind", "bout_id", "findings", "antibodies", "evidence_receipt"}, fixture_mode=True)` and calls `bout_service.execute_bout(woland_request)`.
5. Handles `outcome.is_err` as a typed refusal (`EXECUTION_UNAVAILABLE`) and prints `Woland Run: {bout_result.receipt_id}` only on `Ok`, preserving `AuthorityEffect: None`.

### Negative Controls & Scope Boundaries Retained
- **Fictional Apparatus Boundary:** `ccric_apparatus.yaml` and `documentation/bureaus/` are strictly `fictional: true`, `authority_effect: None` simulation/audit taxonomies.
- **Fail-Closed Unexposed WDP Paths:** `WdpObservationBudgetAdapter` (`ObservationBudgetRequest`) and `WdpProvenanceOutputGateAdapter` intentionally return `EXECUTION_UNAVAILABLE` (`native_owner_unexposed`) rather than simulating Rust WDP verification in Python.
- **No Unverified Empirical Effectiveness:** Consistent with `WF53` (zero offline delivery delta) and `R2`–`R4` (`-0.001` in-prompt vs `+0.268` host enforcement), cognitive probes supply structural diagnostics (`AuthorityEffect: None`), not mathematical proof or promotion authority.

### Post-Opposition Scope & Contract Addendum (`OPP-10`, `OPP-11`)

Per [EXTERNAL_OPPOSITION_REVIEW.md](../EXTERNAL_OPPOSITION_REVIEW.md):
1. **Tier 2 Status Pending `COG-DEC-01` (`OPP-10`):** Because `WF53` and `R2`–`R4` recorded zero/negative standalone cognitive-prompt deltas compared to deterministic host enforcement, Phase 2 keeps `cog_ops` in **Tier 2** as a thin deterministic probe-and-WDP-adapter wrapper over `WolandBoutRequestV1` (not porting the full apparatus until empirically justified).
2. **`WolandBoutRequestV1` Alignment (`OPP-11`):** When `cog_ops/frontend/cli/main.py` constructs `WolandBoutRequestV1`, `carrier_context` must use a schema-validated allowlist of diagnostic fields (`subject_path`, `subject_kind`, `bout_id`, `findings`, `antibodies`, `evidence_receipt`) aligned with [woland/DESIGN.md](../woland/DESIGN.md) and explicit `terms_ref`.

---

## 6. Claim Hygiene Summary

1. **What this supports:** A source-verified architectural specification of `cog_ops` grounded in `C:\Users\a343o\source\repos\anomalon\omega_engine_cognitive_operations/`, `education/anomalon/006_oecogops/`, `code/rust/wdp/`, `experiments/woland/`, and `experiments/pfp/` (`[NONE_DIRECT]` standalone package, cross-referenced via `experiments/pfp/ops/adversary/domain/intergates/cogwar_shield.py` and `experiments/pfp/docs/04_CRITIQUE_AND_DISSENT_RECORD.md`), covering all 4 probes + `DispatchRunner`, `ccric_apparatus.yaml` + `16` bureau specs + `basis_manifest.json`, the 3 fail-closed WDP adapters, and `WolandBoutRequestV1` dispatch.
2. **What it does not support:** Executed `pytest` results for `C:\Users\a343o\source\repos\anomalon\omega_engine_cognitive_operations\tests\`, existence of a standalone `cog_ops` package in `omega_codex_1` today, live exposure of `observation_cost::solve` or `evaluate_quantum_measurement` on the legacy pair/provenance paths, or automated governance/promotion authority.
3. **Narrowest defensible claim:** On the declared inspection **terms**, `cog_ops` operates as a probe, catalog, and WDP-adapter front-end that dispatches deterministic findings into Woland (`WolandBoutRequestV1`, `fixture_mode=True` in CLI) while failing closed (`EXECUTION_UNAVAILABLE` / `BridgeRefusal`) whenever Woland or native `omega_wdp` actions are absent.
4. **Next test needed:** Run `C:\Users\a343o\source\repos\anomalon\omega_engine_cognitive_operations\tests\unit\test_cli_bout_refusal.py` and `test_execute_bout.py` (inside `anomalon` when authorized) and inspect whether `wdp_mutation_suite_analyse` has a counterpart target in `omega_codex_1/code/rust/wdp/mutation_suite.rs` for Phase 2 integration.
