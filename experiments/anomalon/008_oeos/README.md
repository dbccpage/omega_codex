---
documentation_contract: symbol-game-documentation/v1
title: "018_oeos: Host Operating System Kernel, CAS Vaults, and Append-Only Event Streams"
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
  - omega_engine_operating_system
  - omega_engine_operating_system/domain
  - omega_engine_operating_system/infrastructure
  - omega_engine_operating_system/application
prerequisites: []
aliases:
  - 045_operating_system_oeos
related:
  - ../019_oeops/README.md
  - ../012_oecogops/README.md
  - ../../../omega_engine_woland/stage
last_verified: 2026-10-10
---

# 018_oeos: Operating System (OEOS)

**AuthorityEffect:** None.

Current source on 2026-11-16: [00_current_source_map.md](00_current_source_map.md). The package is `omega_engine_operating_system/`. It is a user-space host, not a machine kernel. There is no `omega_engine_woland/stage/` directory. `claim_status: verified` on this hub is older than the map. The host refusal test was not re-run for that page.  
**Domain Location:** [`omega_engine_education/documentation/018_oeos/`](.)  
**Kernel Implementation Root:** [`omega_engine_operating_system/`](https://github.com/dbccpage/anomalon/tree/911abc92053ac42f639c68cc75e489e8070a87d1/omega_engine_operating_system)  
**Master Index:** [`00_index.md`](00_index.md)  
**Curriculum Syllabus:** [`curriculum/README.md`](curriculum/README.md)  

---

## 1. Overview & Kernel Architecture

The Omega Engine Operating System (OEOS) is the host substrate under the live stage ([`omega_engine_woland/stage`](../../../omega_engine_woland/stage)). A swarm run occurs on that stage. OEOS owns machine effects and implements the ports that stage declares, including `HostPortV1`. It does not absorb the mathematics, swarm meaning, or constitutional decisions:

```
[ omega_engine_woland/stage: scenes, seats, run_swarm ]
                     │ HostPortV1
                     ▼
[ OEOS host substrate ]
  - Content-Addressed Storage (CAS) with SHA-256
  - Append-Only Event Streams (event_log.jsonl)
  - Durable Turn Replay Cache
  - OS-Backed Checkout Leases and Mutexes
  - Clean Root Fencing (No .oeos_turns in the repository root)
                     │
                     ▼
[ Machine effects ]
```

`omega_engine_operating_system/domain/arena.py` is solver admission (ADR 0004). It is not the occurrence arena. The Python layers sit directly on the package root: `domain/`, `application/`, `infrastructure/`, `adapters/`, `entrypoints/`.

---

## 2. Core Kernel Subsystems

### 1. Content-Addressed Storage (CAS)
- **Hashing & Sharding:** Blobs are stored under `_intelligence/oeos/cas/` sharded by 2-character SHA-256 prefixes (`ab/cdef...`).
- **Encrypted Artifact Custody:** `EncryptedArtifactRefV1` carries plaintext SHA-256, envelope digest, schema, and byte length without exposing raw prompts or streams as plain record fields.
- **Atomic Writes:** CAS envelopes write atomically via temporary files and rename operations, preventing partial-write corruption.

### 2. Append-Only Event Streams
- **Durable Journals:** Monotonically numbered journals stored under `_intelligence/oeos/events/`.
- **Concurrent Writer Serialization:** Writers acquire exclusive byte-range locks before appending, ensuring zero interleaved lines.

### 3. Turn Replay Cache
- **Deterministic State Reconstruction:** Caches seat-turn requests and replies, allowing reproducible execution and offline replay without re-calling external providers.

### 4. Clean Root Fencing Invariants
- **Root Cleanliness Rule:** OEOS strictly forbids creating runtime scratchpads, `.oeos_turns/`, or `.oeos_events/` directly in the repository root. All runtime state belongs under `_intelligence/oeos/` or isolated worktree checkouts.

---

## 3. Curriculum Navigation

- [`00_index.md`](00_index.md): Master curriculum syllabus, kernel crosswalk, and invariants.
- [`curriculum/README.md`](curriculum/README.md): Conceptual syllabus and laboratory roadmap.
  - [Lesson 01: CAS Blob Storage & Merkle Trees](curriculum/concepts/lesson_01_cas_blob_storage_and_merkle_trees.md)
  - [Lesson 02: Durable Event Streams & Monotonicity](curriculum/concepts/lesson_02_durable_event_streams_and_monotonicity.md)
  - [Lesson 03: Turn Replay Cache & Deliberation](curriculum/concepts/lesson_03_turn_replay_cache_and_deliberation.md)
  - [Lesson 04: Autopoiesis & Bounded Attribution](curriculum/concepts/lesson_04_autopoiesis_and_bounded_attribution.md)

---

## 4. Claim Hygiene Quadrant

```text
====================================================================================================
CLAIM HYGIENE QUADRANT: OEOS KERNEL
====================================================================================================
1. WHAT IT SUPPORTS:
   - Local content-addressed storage, append-only event persistence, and checkout lease isolation.
   - Deterministic turn replay caching under local Windows DPAPI custody.

2. WHAT IT DOES NOT SUPPORT:
   - Remote multi-tenant cloud isolation or distributed consensus across untrusted networks.
   - Autonomous state transition authority (AuthorityEffect: None universally holds).

3. NARROWEST DEFENSIBLE CLAIM:
   - OEOS provides host process containment, content-addressed blob storage, and append-only event
     logging for local agent execution on the developer workstation.

4. NEXT TEST NEEDED:
   - Targeted unit testing with test_oeos_entrypoints.py and test_oewas_cas_executor.py.
====================================================================================================
```
