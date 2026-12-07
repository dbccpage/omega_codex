# Woland Architectural Topology & Sovereign Estate Dispatch

**AuthorityEffect:** None.

## 1. Executive Summary & Sovereignty Mandate

This specification formalizes the architectural execution topology for the Omega Engine agentic ecosystem:

1. **OEOS (`omega_engine_operating_system`)** provides the foundational base operating system and execution runtime. All operating system interactions, process lifecycle boundaries, and environment bindings occur behind typed ports in OEOS.
2. **the city (`omega_engine_woland/stage`)** provides the pure agentic swarm kernel (retired into `omega_engine_woland/stage`). OEWOLAND owns typed swarm state, deterministic turn scheduling, continuation decisions, and immutable trace sinks without host side effects.
3. **Woland (`omega_engine_woland`)** runs directly on the city as the universal deliberation, cognitive bout orchestrator, and adversarial red-team auditor.
   - **Retinue v0.1 class boundary**: ordinary domains use native-checked workload profile values on the one `OmegaEngineWolandSwarm`. Only governing councils and paper review/repair retain named swarm subclasses. Personas are strategy profiles, not authority principals.
4. **Symbol Game (`omega_engine_pfp`) as Exclusive LLM Gateway**:
   - In accordance with sovereign verification invariants, Woland communicates with Large Language Models (LLMs) **strictly and exclusively** via `omega_engine_pfp`.
   - No swarm may initiate unmediated, raw, or heuristic LLM chat loops.
   - Candidate proposals must enter through the Symbol Game deterministic control spine, undergoing discrete manifold retraction turns, Gamma-2 curvature measurement, Phi-1 boundary defect verification, and elimination receipt issuance.
5. **Direct Communication with 9 Sovereign Estates**:
   - Woland communicates directly with 9 canonical estates without intermediary bridge shims or wrapper facades.

---

## 2. The 9 Canonical Sovereign Estates

Woland maintains direct, typed communication channels with the following nine estates:

| # | Sovereign Estate Package | Domain Mandate & Custody |
|---|---|---|
| 1 | `omega_engine_prompt_civilization` | Prompt dialectics, civilizational memory, character personas, and canonical debate prompts. |
| 2 | `omega_engine_research_papers` | Preprints, monographs, 52-point republication review gates, and Lean 4 proof kernels. |
| 3 | `omega_engine_product_planning_office` | Epics, sprint roadmaps, planning packets, and product capability contracts. |
| 4 | `omega_engine_projects` | Applied domain engines (`finite_qm`, `fsp`, `rsi`, `finite_to_continuum`). |
| 5 | `omega_engine_epistemic_immune_system` | Mined antibodies, pharmacy catalog repository, negative selection gates, and defect quarantine. |
| 6 | `omega_engine_cognitive_operations` | Execution receipts, runtime telemetry, execution traces, and orchestration outboxes. |
| 7 | `omega_engine_education` | Pedagogical curriculum, lesson micro-checks, tutorial scaffolding, and worked examples. |
| 8 | `omega_engine_atlas` | EADC catalog (`EA:FFF.SSS.BBB`), research atlas reconciliation, and knowledge spines. |
| 9 | `omega_engine` | Sovereign Rust mathematical solver crates (`omega_functional`), exact arithmetic, and core algebraic primitives. |

---

## 3. The "There Is No Bridge" Directive

The legacy pseudo-boundary `omega_engine_operations.domain.symbol_game_bridge` has been permanently eradicated:
- **Antibody & Pharmacy Sovereignty**:
  - `specs/*.yaml`, `pharmacy_catalog.py`, `pharmacy_models.py`, `pharmacy_seeder.py`, `pharmacy_templates.py`, and `retired_antibodies.py` reside natively in `omega_engine_epistemic_immune_system.domain`.
- **Symbol Game & AST Cochain Sovereignty**:
  - AST parsing, dependency complexes, metrics evaluation, and cochain extraction reside natively in `omega_engine_pfp.domain.ast_cochain`.
- **Direct Consumption**:
  - All callers across `omega_engine_operations` and other estates import directly from the sovereign domain packages.

---

## 4. Invariant Verification Matrix

| Invariant Code | Invariant Name | Enforcing Component | Enforcement Mechanism |
|---|---|---|---|
| `INV-TOP-01` | OEOS Foundation | `omega_engine_operating_system` | Host isolation and typed effect ports. |
| `INV-TOP-02` | the city Swarm Kernel | `omega_engine_woland.stage` | Typed swarm state without host side effects (retired from standalone estate). |
| `INV-TOP-03` | Woland Base Swarm | `omega_engine_woland.use_cases.base_swarm.woland_swarm` | Ordinary workloads run on the base with native-checked narrowed profiles; only councils and paper review/repair are subclasses (gate: `tests/spine/test_swarm_specialization_gate.py`). |
| `INV-TOP-04` | Exclusive LLM Gateway | `omega_engine_pfp` | Retraction manifold & elimination receipts. |
| `INV-TOP-05` | Direct Estate Interop | 9 Sovereign Estates | Direct imports without bridge facades. |
| `INV-TOP-06` | Sovereign Math Delegation | `omega_engine.crates_rs` | Refusal of unverified Python math via `RustFunctionalRequired`. |
