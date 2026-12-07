# Curriculum: Omega Engine Operating System (OEOS)

**AuthorityEffect:** None.  
**Track:** `045_operating_system_oeos`  

---

## 1. Syllabus Overview

This curriculum explores host process containment, content-addressed storage vaults, event stream durability, and turn replay mechanics:

```
[ Lesson 01: CAS Blob Storage & Merkle Trees ]
      │
      ▼
[ Lesson 02: Durable Event Streams & Monotonicity ]
      │
      ▼
[ Lesson 03: Turn Replay Cache & Deliberation ]
      │
      ▼
[ Lesson 04: Autopoiesis & Bounded Attribution ]
```

---

## 2. Lessons Directory

| Lesson | Title | Core Invariant | Target Concepts |
|---|---|---|---|
| **01** | [CAS Blob Storage & Merkle Trees](concepts/lesson_01_cas_blob_storage_and_merkle_trees.md) | Content immutability | SHA-256 sharding, atomic temporary file renames |
| **02** | [Durable Event Streams & Monotonicity](concepts/lesson_02_durable_event_streams_and_monotonicity.md) | Append-only streams | Monotonic sequence counters, writer locking |
| **03** | [Turn Replay Cache & Deliberation](concepts/lesson_03_turn_replay_cache_and_deliberation.md) | Deterministic replay | Turn caching, seed pinning, offline replay |
| **04** | [Autopoiesis & Bounded Attribution](concepts/lesson_04_autopoiesis_and_bounded_attribution.md) | Resource containment | Clean root fencing, caller-bounded token budgets |

---

## 3. Claim Hygiene Summary

All curriculum artifacts declare `AuthorityEffect: None` and ground claims in local filesystem and operating system invariants.
