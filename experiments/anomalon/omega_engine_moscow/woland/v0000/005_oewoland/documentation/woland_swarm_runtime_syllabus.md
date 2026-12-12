# 125. the city Swarm Runtime: Syllabus & Index

**AuthorityEffect:** None.  
**Domain Location:** [`omega_engine_education/documentation/011_oewoland/documentation/`](.)  
**Parent Strand:** [`011_oewoland`](../README.md)  
**Kernel Implementation Root:** [`omega_engine_woland/`](../../../omega_engine_woland/)  

---

## 1. System Topology & Architectural Scope

The the city Swarm Runtime (`OEWOLAND`) owns pure typed swarm state and orchestration.

```
                 [ OEWOLAND Swarm Kernel ]
                             │
     ┌───────────────────────┼───────────────────────┐
     ▼                       ▼                       ▼
[ Scene Graphs ]      [ Polygraph Consensus ]  [ Carrier Firewall ]
- SceneGraphV1        - Asymmetric scoring     - WorkPacketV1
- SceneTransitionV1   - Anti-sycophancy check  - CandidateProposalV1
- StopConditionV1     - Challenge-defense      - Typed carrier tokens
                             │
                             ▼
               [ Emitter Sinks & Telemetry ]
               - AntibodySink, CemeterySink
               - DdaSink, GenealogySink
               - SymbolGamePacketSink
```

---

## 2. Progressive Curriculum Overview

| Module | Topic | Core Specification | Invariants |
|---|---|---|---|
| **MS-01** | Atmospheric Swarm Architecture | Roles & scene graphs (`SceneGraphV1`) | Inward dependency purity |
| **MS-02** | Polygraph Consensus Protocol | Asymmetric evaluation & polygraph matrix | Zero authority from consensus alone |
| **MS-03** | Communication Firewall | Symbol Game carrier and packet enforcement | Zero unmonitored plain prose |
| **MS-04** | Hosted Estate Dispatch | Federation across the 11 hosted estates | Hermetic bounded contexts |

---

## 3. Curriculum Documents & Conceptual Lessons

- [`curriculum/README.md`](../curriculum/1250_woland_swarm_runtime/README.md): Master curriculum syllabus.
- [`concepts/lesson_01_atmospheric_swarm_architecture.md`](../curriculum/1250_woland_swarm_runtime/concepts/lesson_01_atmospheric_swarm_architecture.md): Scene graph execution and atmospheric roles.
- [`concepts/lesson_02_polygraph_consensus_and_anti_sycophancy.md`](../curriculum/1250_woland_swarm_runtime/concepts/lesson_02_polygraph_consensus_and_anti_sycophancy.md): Polygraph scoring and adversarial challenges.
- [`concepts/lesson_03_symbol_game_carrier_firewall.md`](../curriculum/1250_woland_swarm_runtime/concepts/lesson_03_symbol_game_carrier_firewall.md): Typed turn envelopes and carrier manifests.
- [`concepts/lesson_04_hosted_estates_and_generic_runtime.md`](../curriculum/1250_woland_swarm_runtime/concepts/lesson_04_hosted_estates_and_generic_runtime.md): Decoupled swarm engine and emitter suites.

---

## 4. Clean Architecture Crosswalk

- **Estate:** [`omega_engine_woland`](../../../omega_engine_woland)
- **Domain:** `omega_engine_woland/domain/` (pure swarm definitions, receipts, packets)
- **Application:** `omega_engine_woland/application/` (runtime, scheduler, sinks)
- **Infrastructure:** `omega_engine_woland/infrastructure/` (file stores, telemetry)
- **Verification:** `omega_engine_woland/tests/`

---

## 5. Claim Hygiene Summary

1. **What it supports:** Supports deterministic multi-agent scheduling, scene graph state transitions, and typed packet exchange.
2. **What it does not support:** Does not claim that consensus among models establishes ground truth without formal oracle verification.
3. **Narrowest defensible claim:** OEWOLAND provides pure typed swarm state and orchestration decoupled from host effects.
4. **Next test needed:** Authoring lessons 01–04 in `curriculum/`.
