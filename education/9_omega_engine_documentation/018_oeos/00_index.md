# 018_oeos: Operating System (OEOS): Syllabus & Index

**AuthorityEffect:** None.  
**Domain Location:** [`omega_engine_education/documentation/018_oeos/`](.)  
**Kernel Implementation Root:** [`omega_engine_operating_system/`](https://github.com/dbccpage/anomalon/tree/911abc92053ac42f639c68cc75e489e8070a87d1/omega_engine_operating_system)  

---

## 1. System Topology & Architectural Scope

OEOS is the host substrate under the the city occurrence arena. It hosts machine effects. Swarm runs occur in [`woland_stage`](../woland_stage/README.md).

```
                 [ OEOS host substrate ]
                          │
     ┌────────────────────┼────────────────────┐
     ▼                    ▼                    ▼
[ CAS Vaults ]    [ Event Streams ]    [ Replay Cache ]
- SHA-256 sharding - event_log.jsonl    - Seat turn cache
- Immutable blobs  - Monotonic counters - Deterministic replay
- Merkle trees     - Append-only lock   - Provider-free mock
                          │
                          ▼
            [ Autopoiesis & Containment ]
            - Clean Root Fencing (No root .oeos_*)
            - Bounded Token & Resource Attribution
            - Checkout Leases (Git measurement only)
```

---

## 2. Progressive Curriculum Overview

| Module | Topic | Core Specification | Invariants |
|---|---|---|---|
| **OS-01** | CAS Storage & Merkle Trees | Hashing, sharding, and retrieval | Content immutability under SHA-256 |
| **OS-02** | Durable Event Journal | `event_log.jsonl` append-only streams | Monotonic sequence counters, atomic write locks |
| **OS-03** | Turn Replay Cache | Seat-turn request and reply cache | Reproducible multi-agent deliberation |
| **OS-04** | Autopoiesis & Containment | Self-maintenance & resource fences | Bounded caller attribution, clean root fencing |

---

## 3. Curriculum Documents & Conceptual Lessons

- [`curriculum/README.md`](curriculum/README.md): Master curriculum syllabus.
- [`curriculum/concepts/lesson_01_cas_blob_storage_and_merkle_trees.md`](curriculum/concepts/lesson_01_cas_blob_storage_and_merkle_trees.md): Architecture of content-addressed blob storage.
- [`curriculum/concepts/lesson_02_durable_event_streams_and_monotonicity.md`](curriculum/concepts/lesson_02_durable_event_streams_and_monotonicity.md): Append-only journaling and lock concurrency.
- [`curriculum/concepts/lesson_03_turn_replay_cache_and_deliberation.md`](curriculum/concepts/lesson_03_turn_replay_cache_and_deliberation.md): Turn caching for offline deterministic replay.
- [`curriculum/concepts/lesson_04_autopoiesis_and_bounded_attribution.md`](curriculum/concepts/lesson_04_autopoiesis_and_bounded_attribution.md): Autopoietic feedback and resource limits.

---

## 4. Clean Architecture Crosswalk

- **Estate:** [`omega_engine_operating_system`](https://github.com/dbccpage/anomalon/tree/911abc92053ac42f639c68cc75e489e8070a87d1/omega_engine_operating_system)
- **Domain:** `omega_engine_operating_system/domain/` (closed tasks, capabilities, hash chains)
- **Application:** `omega_engine_operating_system/application/` (task lifecycle, queue, verifier ports)
- **Infrastructure:** `omega_engine_operating_system/infrastructure/` (SQLite, CAS, checkout lease)
- **Verification:** `omega_engine_operating_system/tests/`

---

## 5. Claim Hygiene Summary

1. **What it supports:** Supports the host operating system kernel architecture, content-addressed storage, and event persistence.
2. **What it does not support:** Does not claim distributed multi-node OS consensus or remote cloud orchestration.
3. **Narrowest defensible claim:** OEOS provides local workstation process containment, CAS blob custody, and append-only event streams.
4. **Next test needed:** Authoring lessons 01–04 in `curriculum/`.
