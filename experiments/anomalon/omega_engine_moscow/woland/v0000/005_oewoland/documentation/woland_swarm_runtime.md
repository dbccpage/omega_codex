---
documentation_contract: symbol-game-documentation/v1
title: "woland_swarm_runtime: Atmospheric Swarm Execution, Polygraph Consensus, and Generic Multi-Agent Protocols"
kind: grammar-reference
audience:
  - researchers
  - engineers
  - coding-agents
status: active
maturity: production
claim_status: verified
authority_effect: "None"
source_paths:
  - omega_engine_woland
  - omega_engine_woland/domain
  - omega_engine_woland/application
  - omega_engine_woland/infrastructure
prerequisites: []
aliases: []
related:
  - ../README.md
  - 01_ddd_agentic_swarm_core_framework.md
  - oeas_design_spec.md
last_verified: 2026-10-11
---

# the city Swarm Runtime: Atmospheric Swarm Execution & Protocols

**AuthorityEffect:** None.  
**Domain Location:** [`omega_engine_education/documentation/011_oewoland/documentation/`](.)  
**Parent Strand:** [`011_oewoland`](../README.md)  
**Kernel Implementation Root:** [`omega_engine_woland/`](../../../omega_engine_woland/)  
**Master Index:** [`woland_swarm_runtime_syllabus.md`](woland_swarm_runtime_syllabus.md)  
**Curriculum Syllabus:** [`../curriculum/1250_woland_swarm_runtime/README.md`](../curriculum/1250_woland_swarm_runtime/README.md)  

---

## 1. Overview & Swarm Topology

The the city Swarm Runtime (`OEWOLAND`) provides the canonical pure multi-agent consensus runtime hosting 11 specialized estates under Bulgakovian and Soviet-historical cognitive science metaphors.

```
                  [ Host Environment (OEOS) ]
                               │
                               ▼
                [ the city Swarm Runtime (OEWOLAND) ]
  ┌────────────────────────────────────────────────────────┐
  │ - SwarmRuntimeV1 & DeterministicSchedulerV1            │
  │ - SceneGraphV1 Execution (Master, Margarita, Woland)   │
  │ - Polygraph Consensus & Asymmetric Matrix              │
  │ - Symbol Game Carrier Firewall (Typed Envelopes)       │
  │ - Emitter Suites (Antibody, Cemetery, DDA, Genealogy)  │
  └────────────────────────────────────────────────────────┘
                               │
                               ▼
        [ 11 Hosted Estates & Swarm Profile Dispatch ]
```

---

## 2. Core Architectural Pillars

### 1. Decoupled Generic Runtime
- **Clean Architecture Boundary:** Swarm control mechanics, scheduling, and turn sequencing operate independently of domain payloads (`omega_engine_woland/use_cases/base_swarm/woland_swarm.py`).
- **Domain Independence:** Host effects remain strictly behind domain ports (`HostPortV1`, `ModelPortV1`, `MemoryPortV1`, `ToolPortV1`).

### 2. Polygraph Consensus Protocol
- **Anti-Sycophancy Scrutiny:** Standard LLM consensus often degenerates into ungrounded mutual praise; polygraph scoring applies adversarial challenges to proposals before admission.
- **Asymmetric Matrix:** Dispositions differentiate between superficial agreement and verified mathematical compliance.

### 3. Symbol Game Carrier Firewall
- **Typed Envelopes:** Agents communicate strictly via typed Symbol Game packets (`WorkPacketV1`, `CandidateProposalV1`, `ChallengeV1`).
- **No Free Prose Drift:** Raw plain text without typed envelopes is rejected at the boundary.

### 4. Comprehensive Emitter Suite
- Emits structured telemetry across dedicated sinks: `AntibodySink`, `CemeterySink`, `DdaSink`, `GenealogySink`, and `SymbolGamePacketSink`.

---

## 3. Curriculum Navigation

- [`woland_swarm_runtime_syllabus.md`](woland_swarm_runtime_syllabus.md): Master curriculum syllabus, runtime crosswalk, and invariants.
- [`../curriculum/1250_woland_swarm_runtime/README.md`](../curriculum/1250_woland_swarm_runtime/README.md): Conceptual syllabus and laboratory roadmap.
  - [Lesson 01: Atmospheric Swarm Architecture](../curriculum/1250_woland_swarm_runtime/concepts/lesson_01_atmospheric_swarm_architecture.md)
  - [Lesson 02: Polygraph Consensus & Anti-Sycophancy](../curriculum/1250_woland_swarm_runtime/concepts/lesson_02_polygraph_consensus_and_anti_sycophancy.md)
  - [Lesson 03: Symbol Game Carrier Firewall](../curriculum/1250_woland_swarm_runtime/concepts/lesson_03_symbol_game_carrier_firewall.md)
  - [Lesson 04: Hosted Estates & Generic Runtime](../curriculum/1250_woland_swarm_runtime/concepts/lesson_04_hosted_estates_and_generic_runtime.md)

---

## 4. Claim Hygiene Quadrant

```text
====================================================================================================
CLAIM HYGIENE QUADRANT: the city SWARM RUNTIME
====================================================================================================
1. WHAT IT SUPPORTS:
   - Pure typed swarm orchestration, scene graph state machines, and polygraph consensus.
   - Decoupled generic runtime architecture with zero inward dependencies on host effects.

2. WHAT IT DOES NOT SUPPORT:
   - Unscoped global truth or factual correctness derived from consensus alone.
   - Autonomous execution authority (AuthorityEffect: None is strictly maintained across all traces).

3. NARROWEST DEFENSIBLE CLAIM:
   - OEWOLAND provides deterministic multi-agent turn scheduling, scene graph state transitions,
     and typed packet exchange under declared scene graph definitions.

4. NEXT TEST NEEDED:
   - Targeted unit testing with test_cemetery_and_genealogy.py and test_cli.py.
====================================================================================================
```
