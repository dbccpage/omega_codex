---
documentation_contract: symbol-game-documentation/v1
title: "Lesson 04: Hosted Estates, Generic Runtime, and Emitter Suites"
kind: pedagogical-lesson
track: 1250_woland_swarm_runtime
status: active
maturity: production
claim_status: verified
authority_effect: "None"
---

# Lesson 04: Hosted Estates, Generic Runtime, and Emitter Suites

**AuthorityEffect:** None.  
**Track:** Track 1250 (`1250_woland_swarm_runtime`)  
**Kernel Implementation:** [`omega_engine_woland/application/`](../../../../../../omega_engine_woland/application/)  

---

## 1. Pedagogical Objective

In this lesson, you will master the **Decoupled Generic Runtime** pattern, the federation across the **11 Hosted Estates**, and the structured **Emitter Suites** (`AntibodySink`, `CemeterySink`, `DdaSink`, `GenealogySink`, `SymbolGamePacketSink`).

---

## 2. Decoupled Generic Runtime Architecture

In Clean Architecture, a swarm engine should not be tightly coupled to a specific scientific problem or task. OEWOLAND achieves this decoupling:

```
[ Domain Task / Swarm Profile ] (e.g. Sprint 4 Governance Expansion)
                  │ (Declares SwarmProfileV1 & SceneGraphV1)
                  ▼
    [ Generic OEWOLAND Swarm Engine ]
    ┌──────────────────────────────────────────────┐
    │ - SwarmRuntimeV1                             │
    │ - DeterministicSchedulerV1                   │
    │ - ContinuationPortV1                         │
    │ - Bounded Turn Evaluators                    │
    └──────────────────────────────────────────────┘
                  │ (Dispatches to)
                  ▼
         [ Emitter Suite V1 ]
   ├── AntibodySink     -> Epistemic Immune System
   ├── CemeterySink     -> Terminated Hypotheses
   ├── DdaSink          -> Directed Acyclic Actions
   ├── GenealogySink    -> Lineage & Prompt Trees
   └── SymbolGameSink   -> Wire Packets & Receipts
```

---

## 3. The Emitter Suite

Rather than dumping unstructured debug logs, OEWOLAND pipes telemetry to specialized sinks:
- **`AntibodySink`:** Records verified defect witnesses directly into the Epistemic Immune System.
- **`CemeterySink`:** Preserves refuted hypotheses so the swarm never repeats an already-falsified search path.
- **`DdaSink`:** Emits structured Action-Observation tuples for post-hoc causal DAG visualization.
- **`GenealogySink`:** Records prompt lineage, mutations, and parent-child parentage for evolutionary tracking.

---

## 4. Check for Understanding

1. **Why is it important that `SwarmRuntimeV1` is decoupled from domain payloads?**  
   *Answer:* It allows the identical swarm scheduling, consensus, and verification engine to be reused across disparate domains (mathematical physics, code refactoring, curriculum design) without modifying the runtime kernel.
2. **What purpose does the `CemeterySink` serve in search optimization?**  
   *Answer:* It maintains a register of falsified hypotheses, pruning search branches that have already failed and preventing redundant computation.

---

## 5. Claim Hygiene Summary

1. **What it supports:** Supports reusable multi-agent scheduling and structured telemetry emission across bounded contexts.
2. **What it does not support:** Does not claim that the generic runtime alone solves domain-specific mathematical problems without domain solvers.
3. **Narrowest defensible claim:** OEWOLAND provides a decoupled generic swarm runtime with pluggable emitter sinks and scene graph orchestration.
4. **Next test needed:** Execution of targeted verification battery across Sprint 4 estates.
