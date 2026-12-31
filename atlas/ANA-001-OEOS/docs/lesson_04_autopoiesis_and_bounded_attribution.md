---
documentation_contract: symbol-game-documentation/v1
title: "Lesson 04: Autopoiesis, Bounded Attribution, and Clean Root Fencing"
kind: pedagogical-lesson
track: 045_operating_system_oeos
status: active
maturity: production
claim_status: verified
authority_effect: "None"
---

# Lesson 04: Autopoiesis, Bounded Attribution, and Clean Root Fencing

**AuthorityEffect:** None.  
**Track:** 045_operating_system_oeos  
**Implementation Path:** [`omega_engine_operating_system/domain/`](https://github.com/dbccpage/anomalon/tree/911abc92053ac42f639c68cc75e489e8070a87d1/omega_engine_operating_system/domain)  

---

## 1. Pedagogical Objective

In this lesson, you will master **Autopoiesis** (computational self-maintenance), caller-bounded resource attribution, and the **Clean Root Fencing Invariant** that keeps repository roots free of ephemeral runtime clutter.

---

## 2. Autopoiesis: Bounded Self-Maintenance

In living systems (Maturana & Varela), an autopoietic system continuously regenerates its own internal processes while maintaining a distinct boundary from its environment:

```
[ External Environment / Host Effects ]
                   │ (Caller-Authorized Budget)
                   ▼
  [ OEOS Autopoietic Boundary Gate ]
  ┌───────────────────────────────────┐
  │ - Bounded Token Budget Fences     │
  │ - Process Quota Allocator         │
  │ - Self-Repairing CAS Directories  │
  │ - Monitored Lease Heartbeats      │
  └───────────────────────────────────┘
                   │
                   ▼
       [ Internal Stable Health ]
```

### Key Principles:
1. **Self-Repairing Infrastructure:** OEOS automatically initializes and heals missing directory structures (e.g. CAS shard folders, event journals) on first access.
2. **Caller-Controlled Budgets:** Autopoiesis does not permit runaway execution; all resources (memory, subprocess time, token limits) are bounded by caller-injected limits.

---

## 3. Clean Root Fencing Invariants

A critical operational fence in OEOS is the prohibition of runtime debris in the repository root:
- **Forbidden:** Creating directories like `.oeos_turns/`, `.oeos_events/`, or `.oeos_cache/` in repository root.
- **Enforced:** All runtime telemetry must reside in designated custody paths (`_intelligence/oeos/`, ignored by git) or inside ephemeral worktree checkouts.

Automated pre-commit hooks and AST checks fail immediately if root-level runtime directories are created.

---

## 4. Check for Understanding

1. **Why does OEOS forbid placing runtime scratchpads in the root of the repository?**  
   *Answer:* It pollutes `git status`, risks accidental commits of ephemeral telemetry, and breaks multi-agent concurrency isolation.
2. **What happens when an autopoietic self-maintenance loop exceeds its allocated token budget?**  
   *Answer:* The execution is terminated with a typed `BudgetExceededRefusal`; the system never self-allocates unapproved external resources.

---

## 5. Claim Hygiene Summary

1. **What it supports:** Supports bounded computational self-maintenance, caller budget enforcement, and filesystem cleanliness.
2. **What it does not support:** Does not claim biological life, true autonomy, or open-ended self-directed goals.
3. **Narrowest defensible claim:** OEOS maintains internal storage structures and enforces caller-configured resource bounds without root-level repository pollution.
4. **Next test needed:** Exploration of the city Swarm Runtime in Estate 125.
