---
documentation_contract: symbol-game-documentation/v1
title: "011_oewoland: Omega Engine Agentic Woland Swarm Design Index"
kind: documentation-hub
status: active
maturity: production
authority_effect: "None"
aliases:
  - 120_the_woland_retinue_swarm
---

# 011_oewoland: Omega Engine Agentic Woland Swarm Design Index

**Status:** Canonical Implementation & Architecture Index  
**AuthorityEffect:** `None`  
**Directory:** `omega_engine_education/documentation/011_oewoland/`

Current source on 2026-11-16: [00_current_source_map.md](00_current_source_map.md). There is no `omega_engine_woland/stage/` directory. Stage ports are `omega_engine_woland/domain/stage_ports.py`. Numbered files `01` through `14` are specifications. Read each page's status before treating it as the current code. Curriculum `videos/` placeholders are not recordings.  

---

## 1. Scope & System Role

The Woland bounded context operates as the repository-wide **Single Point of Entry (SPOE)** for autonomous agent swarms across software engineering, research, cognitive operations, teamwork coordination, and developer loops. The sole exception is the dedicated paper review & falsification swarm (`omega-paper-review-swarm` / `rip-papers`), which preserves its independent bounded entrypoint. All other swarm workloads enter through Woland.

Its dramatic personae (Woland, Koroviev, Begemot, Azazello, Margarita, Master) are removable strategy profiles and cognitive lenses for candidate discovery, adversarial prosecution, and critique. They are not principals and carry zero independent verdict, receipt, admission, execution, publication, merge, or registry authority.

The architecture comprises three coordinated layers:
1. **Shared Teamwork Coordinator:** A host-agnostic build/review/repair coordinator ([`omega_engine_woland/use_cases/teamwork.py`](https://github.com/dbccpage/anomalon/blob/911abc92053ac42f639c68cc75e489e8070a87d1/omega_engine_woland/use_cases/teamwork.py)) shared between interactive IDE host sessions and Python CLI callers.
2. **Generic Base Swarm Runtime:** The sovereign base class [`OmegaEngineWolandSwarm`](https://github.com/dbccpage/anomalon/blob/911abc92053ac42f639c68cc75e489e8070a87d1/omega_engine_woland/use_cases/base_swarm/woland_swarm.py) that all domain-specific swarms specialize through declared narrowing-only contracts, decoupled from the pure scheduling kernel in [`omega_engine_woland/stage`](../../../omega_engine_woland/stage/).
3. **Hermetic Woland Skills Ecosystem:** Five dedicated agent skills (`woland`, `woland-claim-audit`, `woland-digests`, `woland-hermetic-task-audit`, `woland-scope-falsifier`) enforcing dual-gate pre-dispatch anti-skill screening, pre-seal claim scope verification, and hermetic run bundle auditing.

Every document in this directory carries `AuthorityEffect: None`.

---

## 2. Document Catalog

The numbered specifications establish the progressive architectural standards for the Woland bounded context:

1. **[Woland Fable and Cognitive Architecture](01_woland_fable_and_cognitive_architecture_specification.md)**
   - Historical design language for dramatic strategy profiles, expectation frames, and the Truth Firewall.
   - Cognitive and mathematical mappings remain design hypotheses unless accompanied by executable code and verified receipts.

2. **[Retinue Casting and Cognitive Operators](02_woland_retinue_casting_and_cognitive_operators.md)**
   - Character-to-strategy catalog and voice guidance (`DIVERGENT_PROPOSER`, `STRUCTURAL_CRITIC`, `PROOF_REPLAY_SPECIALIST`, etc.).
   - Personas remain removable presentation profiles without sovereign authority.

3. **[Seven-Act Dialectic Bout Pipeline](03_woland_7act_dialectic_bout_execution_pipeline.md)**
   - Seven-act service and artifact narrative managing Acts I through VII state transitions and prompt genealogy.

4. **[Adaptive Stability Detection and Gauge Break](04_spec_adaptive_stability_detection_and_gauge_break.md)**
   - Disagreement telemetry and orthogonal reframing on residual stagnation (9-dot gauge breaks).

5. **[StructureBench Artifact Contracts and Rendering](05_spec_structurebench_artifact_contracts_and_lossless_rendering.md)**
   - Relational contracts over the public output files. Cross-file consistency and replay do not establish semantic truth.

6. **[Research-Grounded Debate and Solver Routing](06_spec_research_grounded_debate_and_solver_routing.md)**
   - Normative boundary for claim DAGs, role randomization, frozen independent judge adapters, and replay solver routing.
   - Excludes personal, family, and minor data.

7. **[Fictional Governance Simulation and Adversarial Review](07_spec_church_of_the_anomalon_political_machinery_and_carceral_epistemology.md)**
   - Synthetic-only contract for narrative governance, bounded resource allocation, labeled-noise fixtures, and disposable mutation testing.

8. **[Clean Architecture Runtime & Persistence](08_clean_architecture_runtime_and_persistence.md)**
   - Production runtime composition (`SwarmRuntimeV1`), deterministic turn scheduling, and emitter suites.
   - Reverse Write Order Protocol for run folder artifacts (`novella.md` $\to$ `dda_actions.jsonl` $\to$ `summary.json` $\to$ `receipt.json`).

9. **[Retinue v0.1 Typed Ingress](09_woland_retinue_v0_1_oewas_ingress.md)**
   - OEWAS/OEEIS composition and swarm collapse migration contract.

10. **[Unified CLI Turn-Stepper & Council Specializations](10_unified_cli_turn_stepper_and_council_specializations.md)**
    - Turn-stepper CLI (`entrypoints/cli.py`) supporting council workloads (`software-dev`, `research-paper`, `governing-councils`, `product-mgmt`, `thanatos`, `persist-run`, `teamwork`).
    - Multi-round critique loop with `DiffOracleCandidateChecker` (AST syntax linting and isolated pytest verification).

11. **[Autophagous "Fugu" Cemetery & Pharmacy Antibody Gates](11_autophagous_fugu_cemetery_and_pharmacy_antibody_gates.md)**
    - State-reloading cemetery architecture (`FileCemeteryAdapter.load_headstones()`).
    - Pre-execution regression screening in Act IV (`execute_act4_sandbox_verification`): fail-closed refusal on cemetery headstones (`REGRESSION_AGAINST_CEMETERY_REFUSED`) and active pharmacy antibodies (`REGRESSION_AGAINST_ANTIBODY_REFUSED`).

12. **[Bounded Cross-Engine Ingress Parity](12_cross_engine_ingress_parity.md)**
    - Native anti-skill gate (`load_native_anti_skill_gate`), PRE_DISPATCH and PRE_SEAL verification, and candidate antibody ingestion into OEEIS under `_ic/nara/_archive/telemetry/antibodies`.

13. **[Shared Teamwork Coordinator, Base Swarm Runtime & Woland Skills](13_shared_teamwork_and_base_swarm_runtime.md)**
    - Unified SPOE architecture, host/Python teamwork coordinator (`use_cases/teamwork.py`), `OmegaEngineWolandSwarm` base specialization, four execution modes, and the five Woland agent skills.

14. **[Provider Absorption, Swarm Singularity & Direct-to-Rust Pipeline](14_provider_absorption_single_swarm_spoe_and_rust_pipeline.md)**
    - Complete absorption and decommissioning of `omega_engine_providers` into `omega_engine_woland/infrastructure/providers/`.
    - Woland as the singular controller/adapter/daemon communicating with LLMs via PFP.
    - Direct-to-Rust sovereign crate pipeline, pushing algorithms from Python into Rust, driving toward a single compiled binary.
    - Downstream applications in `omega_engine_applications/` and external serving endpoints (`api.anomalon.com` and `anomalon.com`).

---

## 3. System Topology, Handshakes & Historical Missions

- **[System Architecture & Service Topology](architecture_topology.md)**: High-level topology, service orchestrator, and port allocations.
- **[Subsystem Interconnections Hub](omega_engine_woland_subsystem_hub.md)**: Message routing and estate handshakes across engines.
- **[Unified Long-Horizon Integration](unified_long_horizon_integration.md)**: Long-horizon planning and dialectical state evaluation.
- **[Human Projection Adapter](human_projection_adapter.md)**: Operator oversight, human-in-the-loop review, and non-authority boundaries.
- **[Deterministic Intelligence Miner](deterministic_intelligence_miner_v1.md)**: Mining structured intelligence from executed bouts.
- **[Mission Mandate (Epic 000)](epic_000_mission.md)**: Initial mission charter and foundational scope.
- **[Sprint 2 Execution Plan](oeas_woland_swarm_sprint2_plan_20260819.md)**: Historical sprint plan for 7-act bout delivery.
- **[Graph Tasks v1 Record](graph_tasks_v1.md)** & **[Verification Receipt](graph_tasks_v1_verification.json)**: Graph-based task execution trace.

---

## 4. Decomposed the city Generic Swarm Kernel Documentation

Foundational Domain-Driven Design (DDD) specifications and kernel documentation decomposed from the generic the city Swarm Runtime reside in [`documentation/`](documentation/):

- [`documentation/01_ddd_agentic_swarm_core_framework.md`](documentation/01_ddd_agentic_swarm_core_framework.md): Pure generic swarm kernel, density matrix formalisms, and Clean Architecture norms.
- [`documentation/oeas_design_spec.md`](documentation/oeas_design_spec.md): Separation of world execution and solver circulation, sheaf sections, and cyclic residual ecologies.
- [`documentation/woland_swarm_runtime_syllabus.md`](documentation/woland_swarm_runtime_syllabus.md): Decomposed syllabus and invariants for the the city swarm runtime.
- [`documentation/woland_swarm_runtime.md`](documentation/woland_swarm_runtime.md): Atmospheric swarm execution, polygraph consensus, and carrier firewalls.

---

## 5. Implementation Boundary

| Surface | State | Repository Anchor |
| :--- | :--- | :--- |
| **Shared Teamwork Coordinator** | Implemented & verified | [`use_cases/teamwork.py`](https://github.com/dbccpage/anomalon/blob/911abc92053ac42f639c68cc75e489e8070a87d1/omega_engine_woland/use_cases/teamwork.py), [`entrypoints/teamwork_cli.py`](https://github.com/dbccpage/anomalon/blob/911abc92053ac42f639c68cc75e489e8070a87d1/omega_engine_woland/entrypoints/teamwork_cli.py) |
| **Woland Base Swarm (`OmegaEngineWolandSwarm`)** | Implemented & verified | [`use_cases/base_swarm/woland_swarm.py`](https://github.com/dbccpage/anomalon/blob/911abc92053ac42f639c68cc75e489e8070a87d1/omega_engine_woland/use_cases/base_swarm/woland_swarm.py), [`specializations.py`](https://github.com/dbccpage/anomalon/blob/911abc92053ac42f639c68cc75e489e8070a87d1/omega_engine_woland/use_cases/base_swarm/specializations.py) |
| **Unified CLI Turn-Stepper** | Implemented & verified | [`entrypoints/cli.py`](https://github.com/dbccpage/anomalon/blob/911abc92053ac42f639c68cc75e489e8070a87d1/omega_engine_woland/entrypoints/cli.py) |
| **Absorbed Provider Gateway & Budget Ledger** | Implemented & verified | [`infrastructure/providers/llm_gateway.py`](https://github.com/dbccpage/anomalon/blob/911abc92053ac42f639c68cc75e489e8070a87d1/omega_engine_woland/infrastructure/providers/llm_gateway.py), [`infrastructure/providers/budget_ledger.py`](https://github.com/dbccpage/anomalon/blob/911abc92053ac42f639c68cc75e489e8070a87d1/omega_engine_woland/infrastructure/providers/budget_ledger.py) |
| **PFP Turn Stepper & Schema Gateway** | Implemented & verified | [`infrastructure/teamwork_pfp.py`](https://github.com/dbccpage/anomalon/blob/911abc92053ac42f639c68cc75e489e8070a87d1/omega_engine_woland/infrastructure/teamwork_pfp.py) |
| **Direct-to-Rust Sovereign Crate Bridge** | Implemented & expanding | [`omega_engine/crates_rs/`](https://github.com/dbccpage/anomalon/tree/911abc92053ac42f639c68cc75e489e8070a87d1/omega_engine/crates_rs) |
| **Multi-Round Critique Loop & Diff Oracle** | Implemented & verified | [`use_cases/multi_round_critique_service.py`](https://github.com/dbccpage/anomalon/blob/911abc92053ac42f639c68cc75e489e8070a87d1/omega_engine_woland/use_cases/multi_round_critique_service.py), [`infrastructure/diff_oracle.py`](https://github.com/dbccpage/anomalon/blob/911abc92053ac42f639c68cc75e489e8070a87d1/omega_engine_woland/infrastructure/diff_oracle.py) |
| **Autophagous Cemetery & Antibody Gate (Act IV)** | Implemented & verified | [`use_cases/act_helpers.py`](https://github.com/dbccpage/anomalon/blob/911abc92053ac42f639c68cc75e489e8070a87d1/omega_engine_woland/use_cases/act_helpers.py), [`omega_engine_woland/stage/infrastructure/default_adapters.py`](../../../omega_engine_woland/stage/infrastructure/default_adapters.py) |
| **Pre-Dispatch Anti-Skill & Pre-Seal Scope Gate** | Implemented & verified | [`use_cases/anti_skill_predispatch.py`](https://github.com/dbccpage/anomalon/blob/911abc92053ac42f639c68cc75e489e8070a87d1/omega_engine_woland/use_cases/anti_skill_predispatch.py), [`.agents/skills/woland-scope-falsifier/`](https://github.com/dbccpage/anomalon/blob/911abc92053ac42f639c68cc75e489e8070a87d1/.agents/skills/woland-scope-falsifier/SKILL.md) |
| **Native Anti-Skill Ingress Parity (OEWAS-009)** | Implemented & verified | [`infrastructure/estates/oewas_native_anti_skill.py`](https://github.com/dbccpage/anomalon/blob/911abc92053ac42f639c68cc75e489e8070a87d1/omega_engine_woland/infrastructure/estates/oewas_native_anti_skill.py) |
| **Seven-Act Bout Service & Novella Rendering** | Implemented default runtime path | [`use_cases/bout_service.py`](https://github.com/dbccpage/anomalon/blob/911abc92053ac42f639c68cc75e489e8070a87d1/omega_engine_woland/use_cases/bout_service.py), [`render/render_novella.py`](https://github.com/dbccpage/anomalon/blob/911abc92053ac42f639c68cc75e489e8070a87d1/omega_engine_woland/render/render_novella.py) |
| **Four-File Run-Folder Persistence** | Implemented | [`use_cases/persistence.py`](https://github.com/dbccpage/anomalon/blob/911abc92053ac42f639c68cc75e489e8070a87d1/omega_engine_woland/use_cases/persistence.py) |
| **Eight-Scene Graph Assembly & Seat Coverage** | Implemented & tested; non-default | [`profile/topology.py`](https://github.com/dbccpage/anomalon/blob/911abc92053ac42f639c68cc75e489e8070a87d1/omega_engine_woland/profile/topology.py) |
| **Woland Agent Skills Ecosystem (5 skills)** | Admitted & verified | [`.agents/skills/woland*`](https://github.com/dbccpage/anomalon/tree/911abc92053ac42f639c68cc75e489e8070a87d1/.agents/skills) |
| **External Applications Layer** | Active target | [`omega_engine_applications/`](https://github.com/dbccpage/anomalon/tree/911abc92053ac42f639c68cc75e489e8070a87d1/omega_engine_applications) |
| **Anomalon Production Serving Endpoints** | Production target | `api.anomalon.com` (API gateway), `anomalon.com` (Frontend) |

---

## 5. Canonical Public Projections

Durable run packages sealed under `_ic/darpa/woland/runs/<task_key>/` adhere to the five-file contract:

1. `receipt.json`: Machine-readable verification receipt binding task ID, candidate hash, test counts, and evidence verdict.
2. `novella.md`: Formatted human-readable narrative recording the dialectical bout, critique rounds, and operator remarks.
3. `dda_actions.jsonl`: Discrete Deformation Algebra step-by-step state transformation trace.
4. `ddc.jsonl`: Exact byte copy of DDA actions validating runtime conservation laws.
5. `summary.json`: High-level execution summary, timing metrics, and exit status.

---

## 6. Evidence and Privacy Ceilings

- Structural validity is not semantic validity.
- Model agreement is not independent confirmation when model lineage is shared.
- A persona or model judge cannot mint a receipt or terminal authority.
- A replay receipt proves only the named replay over the named bytes and tools.
- Stable IDs are derived from canonical content; timestamps are optional metadata and never identity.
- Inputs and artifacts are restricted to public or synthetic technical material. Personal, family, and minor data are strictly out of scope and must be refused rather than retained or rendered.

Human review and repository-specific authorization remain external to this bounded context.

---

## 7. Curriculum Tracks & Interactive Laboratories

Pedagogical walkthroughs and concept laboratories reside in [`curriculum/`](curriculum/):

- [**Curriculum Master Index**](curriculum/README.md): Master syllabus and track register.
- [**Track 1200: Woland Retinue Swarm Foundations**](curriculum/1200_woland_retinue_swarm_foundations/): 7-Act dialectic bout execution, Woland retinue casting, adversarial prosecution, and Blackrod enforcement.
- [**Track 1210: Gauge-Break Injections & Epistemic Carceral Gates**](curriculum/1210_gauge_break_and_prosecution/): Adaptive stability detection, Act IV 9-dot gauge breaks, Nocebo-to-Placebo mood polarization, and carceral epistemology.
- [**Track 1250: the city Swarm Runtime & Atmospheric Protocols**](curriculum/1250_woland_swarm_runtime/): Pure multi-agent swarm kernel, scene graph execution, polygraph consensus, and carrier firewall mechanics.
