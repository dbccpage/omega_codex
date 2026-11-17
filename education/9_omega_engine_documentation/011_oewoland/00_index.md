# 120. The Woland Retinue Swarm: Syllabus & Index

**AuthorityEffect:** None. Canonical index and syllabus for the Woland bounded context (`omega_engine_woland`), repository Single Point of Entry (SPOE), provider gateway absorption, Proposal Fidelity Protocol (PFP) LLM mediation, and sovereign compiled Rust pipeline.

---

## Status at `201dc8d` (2026-10-15)

Read-only review of `origin/main` at `201dc8d`, with file:line evidence. Line
numbers below were re-checked against that revision. The planned work is in
[EPIC-OE-OEWAS-012](https://github.com/dbccpage/the_symbol_game/blob/82eab88b4b7ec3cd88367796971b3cda174ef0d5/omega_engine_ppo/plans/epics/oewas/epic_oe_oewas_012_woland_operad_binding_and_management_ladder_pilot_plan.md).

**What Woland uses from OEWAS** (production imports, all under `omega_engine_woland/`):

| Use | Where |
|---|---|
| Signed instruction admission for the native circuit (`prepare*` / `run-live`) | `infrastructure/oewas_instruction_ingress.py:17-35`, reached from `infrastructure/live_configuration.py:38` |
| Anti-skill v2 checks at pre-dispatch | `use_cases/anti_skill_predispatch.py:13`, `use_cases/base_swarm/woland_swarm.py:62` |
| DDC sealing of teamwork procedures with `TraceLogger` | `infrastructure/teamwork_intelligence_host.py:604` |
| Learning and governance-digest records | `infrastructure/report_learning_host.py:15-20` |

**What Woland does not use:**

- The OEWAS op resolver and op inventory
  (`omega_engine_operads/skill_operad/resolver/`). No file under
  `omega_engine_woland/` imports it; only the resolver's own two test copies do.
- Op ids in retinue data. `the_master_and_margarita/wolands_retinue.yaml:85`
  `skill_dispatch_tiers` keys (`exact_solver`, `formal_proof_mechanization`, ...)
  are category labels mapped to model tiers, not skill or op ids.
- `/research` and `/deep-research`. They appear only as strings in
  `use_cases/base_swarm/specializations.py:39` (`RESEARCH_PROFILE_V01`) and `:81`
  (`RESEARCHER_PROFILE_V01`). Neither skill exists under `.agents/skills/`, so
  `tests/spine/test_swarm_specialization_gate.py` fails 2 of 23 on main
  (`test_every_workload_profile_skill_exists[research]` and `[researcher]`).

**Findings:**

| ID | Finding |
|---|---|
| W3 | `use_cases/software_dev_bout_use_case.py:587` writes `techne_skills_invoked` from the beats' `mapped_skills` labels. No skill runs. One label is the directory `.agents/quarantine` (`:220`). |
| W4 | 7 of the 18 skill ids in `infrastructure/research/stage_routes.py:136-162` have no skill folder: `paper-redteam-dialogue`, `paper-improver`, `paper-adversary`, `paper-proof-signoff`, `paper-release`, `paper-build`, `omega-old-man-chatgpt-red-team`. |
| W5 | The repository `pytest.ini` lists 69 Woland test paths and none of the `test_teamwork*` files. When the Woland tree is run directly, the frozen snapshots under `tests/pilots/evidence/` are collected as live tests (no `norecursedirs` entry); one of them fails to import and stops a `-x` run. |

The coordinator's own controls pass: `test_teamwork_retinue_adversarial.py`,
`test_teamwork_factory.py` and `test_teamwork.py`, 67 passed (Python 3.12.3,
pytest 9.1.1, rerun 2026-10-15). A broad Woland run without the Rust binaries had 851
failures, most of them from the missing native build; about 250 were not
triaged.

**Next step.** Epic 012 workstream I3 binds each retinue step and each research
stage route to a composed op term, checked at plan time, and makes a PFP-prepared
model turn an op (`binding.kind: pfp_turn`) with its own receipt. Until then,
the retinue and research routes are bound to strings, not to OEWAS operations.

---

## 1. Progressive Architectural Specifications (WOL-01 through WOL-14)

| Module | Document | Subject | Key Governing Invariants |
|---|---|---|---|
| **WOL-01** | [`01_woland_fable...`](01_woland_fable_and_cognitive_architecture_specification.md) | Cognitive Architecture & Truth Firewall | Removable strategy profiles; zero sovereign authority |
| **WOL-02** | [`02_woland_retinue...`](02_woland_retinue_casting_and_cognitive_operators.md) | Retinue Casting & Cognitive Operators | Canonical operators: `DIVERGENT_PROPOSER`, `STRUCTURAL_CRITIC`, etc. |
| **WOL-03** | [`03_woland_7act...`](03_woland_7act_dialectic_bout_execution_pipeline.md) | Seven-Act Dialectic Bout Pipeline | Acts I-VII state transitions, prompt genealogy |
| **WOL-04** | [`04_spec_adaptive...`](04_spec_adaptive_stability_detection_and_gauge_break.md) | Adaptive Stability & 9-Dot Gauge Breaks | Orthogonal surprise injection on residual stagnation |
| **WOL-05** | [`05_spec_structurebench...`](05_spec_structurebench_artifact_contracts_and_lossless_rendering.md) | StructureBench Quad Artifacts | 4-file bundle: `receipt.json`, `novella.md`, `dda_actions.jsonl`, `summary.json` |
| **WOL-06** | [`06_spec_research...`](06_spec_research_grounded_debate_and_solver_routing.md) | Research-Grounded Debate & Solver Routing | Evaluator contracts (Cochain, Simulation, ProofReplay, Test, Security) |
| **WOL-07** | [`07_spec_church...`](07_spec_church_of_the_anomalon_political_machinery_and_carceral_epistemology.md) | Governance Simulation & Adversarial Review | Synthetic-only, non-destructive dialectical probes |
| **WOL-08** | [`08_clean_architecture...`](08_clean_architecture_runtime_and_persistence.md) | Clean Architecture Runtime & Persistence | Terminal Gate verdicts: `PASS_TO_MASTER`, `REFUSE`, `OPEN_RESIDUAL` |
| **WOL-09** | [`09_woland_retinue...`](09_woland_retinue_v0_1_oewas_ingress.md) | OEWAS/OEEIS Composition & Swarm Ingress | Proposed cutover; not yet runtime-enforced |
| **WOL-10** | [`10_unified_cli...`](10_unified_cli_turn_stepper_and_council_specializations.md) | Unified CLI Turn-Stepper & Council Bouts | Single entrypoint `entrypoints/cli.py`, council specializations, multi-round critique |
| **WOL-11** | [`11_autophagous...`](11_autophagous_fugu_cemetery_and_pharmacy_antibody_gates.md) | Autophagous "Fugu" Cemetery & Pharmacy Gates | Fail-closed pre-execution regression refusal at Act IV (`execute_act4_sandbox_verification`) |
| **WOL-12** | [`12_cross_engine_ingress_parity.md`](12_cross_engine_ingress_parity.md) | Bounded Cross-Engine Ingress Parity | Native anti-skill gate, PRE_DISPATCH and PRE_SEAL verification, OEEIS candidate ingestion |
| **WOL-13** | [`13_shared_teamwork_and_base_swarm_runtime.md`](13_shared_teamwork_and_base_swarm_runtime.md) | Shared Teamwork Coordinator & Base Swarm | Unified SPOE, `use_cases.teamwork`, `OmegaEngineWolandSwarm`, and `.agents/skills/woland*` |
| **WOL-14** | [`14_provider_absorption_single_swarm_spoe_and_rust_pipeline.md`](14_provider_absorption_single_swarm_spoe_and_rust_pipeline.md) | Provider Absorption, Swarm Singularity & Rust Pipeline | Provider absorption, singular LLM daemon via PFP, direct-to-Rust single binary, and Anomalon API/frontend |

---

## 2. System Topology & Infrastructure Handshakes

Operational topology specifications and bridge contracts for the Woland runtime:

- [`architecture_topology.md`](architecture_topology.md): High-level system architecture, service topology, and port allocations.
- [`omega_engine_woland_subsystem_hub.md`](omega_engine_woland_subsystem_hub.md): Subsystem interconnections, message routing, and estate boundaries.
- [`unified_long_horizon_integration.md`](unified_long_horizon_integration.md): Multi-step long-horizon reasoning and planning contracts.
- [`human_projection_adapter.md`](human_projection_adapter.md): Human-in-the-loop projection, operator intervention, and approval boundaries.
- [`deterministic_intelligence_miner_v1.md`](deterministic_intelligence_miner_v1.md): Mining and distilling intelligence from executed bout runs.

---

## 3. Historical Missions, Plans & Verification Records

Archive of foundational missions, sprint plans, and graph task records:

- [`epic_000_mission.md`](epic_000_mission.md): Initial mission statement and foundational mandate for Woland swarm.
- [`oeas_woland_swarm_sprint2_plan_20260819.md`](oeas_woland_swarm_sprint2_plan_20260819.md): Sprint 2 execution plan and milestone deliverables.
- [`graph_tasks_v1.md`](graph_tasks_v1.md) & [`graph_tasks_v1_verification.json`](graph_tasks_v1_verification.json): Graph task execution records and verification traces.

---

## 4. Architectural Documentation & Generic Swarm Kernel

Foundational Domain-Driven Design (DDD) specifications and kernel documentation decomposed from the generic the city Swarm Runtime reside in [`documentation/`](documentation/):

- [`documentation/01_ddd_agentic_swarm_core_framework.md`](documentation/01_ddd_agentic_swarm_core_framework.md): Pure generic swarm kernel, density matrix formalisms, and Clean Architecture norms.
- [`documentation/oeas_design_spec.md`](documentation/oeas_design_spec.md): Separation of world execution and solver circulation, sheaf sections, and cyclic residual ecologies.
- [`documentation/woland_swarm_runtime_syllabus.md`](documentation/woland_swarm_runtime_syllabus.md): Decomposed syllabus and invariants for the the city swarm runtime.
- [`documentation/woland_swarm_runtime.md`](documentation/woland_swarm_runtime.md): Atmospheric swarm execution, polygraph consensus, and carrier firewalls.

---

## 5. Curriculum Tracks

Pedagogical walkthroughs and concept laboratories reside in [`curriculum/`](curriculum/):

- [`curriculum/1200_woland_retinue_swarm_foundations/`](curriculum/1200_woland_retinue_swarm_foundations/): Track 1200 — Woland Dialectic Architecture and Retinue Casting.
- [`curriculum/1210_gauge_break_and_prosecution/`](curriculum/1210_gauge_break_and_prosecution/): Track 1210 — Gauge-Break Injections and Epistemic Carceral Gates.
- [`curriculum/1250_woland_swarm_runtime/`](curriculum/1250_woland_swarm_runtime/): Track 1250 — Pure Swarm Kernel, Polygraph Consensus, and Carrier Firewall Mechanics.

---

## 6. Clean Architecture Crosswalk

- **Estate Root:** [`omega_engine_woland/`](https://github.com/dbccpage/anomalon/tree/911abc92053ac42f639c68cc75e489e8070a87d1/omega_engine_woland)
- **Domain:**
  - `domain/models.py`, `domain/specialization.py`, `domain/ports.py`, `domain/estate_ports.py`
  - `domain/providers/`: Abstract provider models, budgets, and allowlists
- **Application & Use Cases:**
  - `use_cases/base_swarm/woland_swarm.py`: Canonical `OmegaEngineWolandSwarm` base class
  - `use_cases/teamwork.py`: Shared host/Python teamwork coordinator
  - `use_cases/bout_service.py`: 7-Act dialectical bout orchestrator
  - `use_cases/multi_round_critique_service.py`: Multi-round critique loop with Diff Oracle
  - `use_cases/act_helpers.py`: Act I–VII verification and cemetery screening
  - `use_cases/persistence.py`: StructureBench quad-bundle persistence
  - `use_cases/providers/`: Provider completion orchestration and budget enforcement
- **Infrastructure:**
  - `infrastructure/providers/`: Centralized LLM gateway, Anthropic, OpenAI, Ollama, OpenRouter adapters, and budget ledgers
  - `infrastructure/teamwork_pfp.py`: PFP turn stepper, schema generation, and reply validation
  - `infrastructure/teamwork_native_gates.py`: Direct Rust gate evaluation
- **Entrypoints:**
  - `entrypoints/cli.py`: Unified turn-stepper (`run-bout`, `software-dev`, `research-paper`, `governing-councils`, `product-mgmt`, `thanatos`, `persist-run`, `teamwork`, `research`)
  - `entrypoints/teamwork_cli.py`: Shared teamwork CLI (`start`, `submit`, `persist`, `intake`, `learn`, `recheck`, `digest`, `resume`)
- **Downstream Applications:**
  - [`omega_engine_applications/`](https://github.com/dbccpage/anomalon/tree/911abc92053ac42f639c68cc75e489e8070a87d1/omega_engine_applications): External-facing web apps and domain products
  - **Serving Endpoints:** `api.anomalon.com` (API layer) and `anomalon.com` (frontend)

---

## 7. Verification Commands

```powershell
# 1. Shared teamwork coordinator & CLI test suite
py -3.12 -m pytest omega_engine_woland/tests/test_teamwork.py omega_engine_woland/tests/test_teamwork_cli.py -v -p no:cacheprovider

# 2. Base swarm specialization gate (2 of 23 fail at 201dc8d: /research is missing)
py -3.12 -m pytest omega_engine_woland/tests/spine/test_swarm_specialization_gate.py -v -p no:cacheprovider

# 3. 7-Act dialectic bout unit & integration suite
py -3.12 -m pytest omega_engine_woland/tests/test_bout_service_units.py -v -p no:cacheprovider
py -3.12 -m pytest omega_engine_woland/tests/test_sprint2_7act_bout.py -v -p no:cacheprovider

# 4. Multi-round critique loop with Diff Oracle
py -3.12 -m pytest omega_engine_woland/tests/test_critique_loop_replay.py -v -p no:cacheprovider

# 5. StructureBench quad-bundle persistence & deterministic replay
py -3.12 -m pytest omega_engine_woland/tests/test_structurebench_quad_persistence.py -v -p no:cacheprovider

# 6. Absorbed provider adapters & budget ledger
py -3.12 -m pytest omega_engine_woland/tests/providers/ -v -p no:cacheprovider
```
