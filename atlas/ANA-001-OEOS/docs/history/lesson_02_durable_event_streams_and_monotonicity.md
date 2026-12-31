---
documentation_contract: symbol-game-documentation/v1
title: "Lesson 02: Durable Event Streams and Monotonicity"
kind: pedagogical-lesson
track: 045_operating_system_oeos
status: active
maturity: production
claim_status: verified
authority_effect: "None"
---

# Lesson 02: Durable Event Streams and Monotonicity

**AuthorityEffect:** None.  
**Track:** 045_operating_system_oeos  
**Implementation Path:** [`omega_engine_operating_system/infrastructure/`](https://github.com/dbccpage/anomalon/tree/911abc92053ac42f639c68cc75e489e8070a87d1/omega_engine_operating_system/infrastructure)  

---

## 1. Pedagogical Objective

In this lesson, you will master the **Append-Only Event Stream** architecture (`event_log.jsonl`), monotonic sequence numbering, and cross-process concurrency locking in OEOS.

---

## 2. Theoretical Architecture: Event Sourcing & Monotonicity

Rather than mutating a centralized database row in place, OEOS records all state transitions as an immutable, append-only sequence of discrete events:

$$\text{State}_t = \text{Fold}(\text{InitialState}, [E_1, E_2, \dots, E_t])$$

### Monotonic Sequence Invariant
Every event envelope carries a strictly increasing integer sequence number:
$$\text{Seq}(E_{k+1}) = \text{Seq}(E_k) + 1$$
If a sequence number gap or duplicate is detected during event replay, OEOS fails closed with `NonMonotonicEventStreamError`.

---

## 3. Concurrent Writer Serialization

When multiple worker agents or subagents write telemetry simultaneously:
1. Writers acquire an exclusive OS byte-range lock on the event journal file.
2. The current file size and latest sequence number are inspected.
3. The new event line is appended followed by an immediate flush and sync to disk (`os.fsync`).
4. The lock is released.

This prevents lines from being interleaved or partially overwritten, even under heavy concurrent load.

---

## 4. Check for Understanding

1. **Why does OEOS favor append-only event logs over in-place SQL updates for audit telemetry?**  
   *Answer:* In-place updates destroy historical intermediate states; append-only event sourcing preserves the complete causal chain of events for forensic auditing and replay.
2. **What occurs if an event arrives with a sequence number less than or equal to the previous event?**  
   *Answer:* The stream fails closed, rejecting the corrupt event to prevent out-of-order state reconstruction.

---

## 5. Claim Hygiene Summary

1. **What it supports:** Supports deterministic event logging and concurrency serialization on local filesystems.
2. **What it does not support:** Does not claim distributed consensus across independent network machines without Raft/Paxos.
3. **Narrowest defensible claim:** Local OS byte-range locking and monotonic sequence counters maintain crash-consistent append-only event streams.
4. **Next test needed:** Turn replay caching in Lesson 03.
