---
documentation_contract: symbol-game-documentation/v1
title: "Lesson 1110.01: OEAGS Swarm Control and Worktree Isolation"
kind: pedagogical-lesson
track: 1110_oeags_swarm_architecture
status: active
maturity: production
claim_status: verified
authority_effect: "None"
---

# Lesson 1110.01: OEAGS Swarm Control and Worktree Isolation

**AuthorityEffect:** None.  
**Track:** 1110_oeags_swarm_architecture  
**Foundational References:** [`04_oeags_agentic_governance_swarm_architecture.md`](../../../../../../omega_engine_product_planning_office/plans/epics/oegov/source_specs/04_oeags_agentic_governance_swarm_architecture.md), [`07_oeags_epic_001_concurrency_isolation_review_and_serial_landing.md`](../../../../../../omega_engine_product_planning_office/plans/epics/oegov/source_specs/07_oeags_epic_001_concurrency_isolation_review_and_serial_landing.md)

---

## 1. Pedagogical Objective

In this lesson, you will master the **Omega Engine Agentic Governance Swarm (OEAGS)** control plane, snapshot worktree concurrency isolation ($N=1$ through $N=10$), serial landing rails, and the **21 Immutable Swarm Laws**.

---

## 2. Theoretical Architecture: Concurrency Isolation

When multiple autonomous agents operate simultaneously on a shared repository, concurrent file mutations produce race conditions, git index corruption, and cross-agent hallucination loops.

OEAGS prevents this using **Snapshot Worktree Isolation**:

```
[ Master Worktree: origin/main ]
              │
    ┌─────────┴─────────┐ (Ephemeral git worktrees created via lease)
    ▼                   ▼
[ Agent Worktree A ]  [ Agent Worktree B ]
(PID A, lease lock)   (PID B, lease lock)
    │                   │
    ▼                   ▼
Local Test & Review   Local Test & Review
    │                   │
    └─────────┬─────────┘ (Serial landing rail with atomic verification)
              ▼
[ Verified PR / Merge to main ]
```

### The 21 Immutable Swarm Laws (Key Subsets):
1. **Never Force-Delete Worktrees:** Always audit uncommitted and unpushed diffs (`git status --porcelain`).
2. **Serial Landing Mutex:** Only one agent worktree may merge to target branch at any time.
3. **Exact-Locus Review Binding:** Reviewers critique specific commit SHAs and line ranges, never floating pointers.
4. **Fail-Closed Execution:** Any unhandled subprocess exit or linter defect halts the pipeline immediately.

---

## 3. Landed seam

`omega_engine_governance/swarm_control/` is absent. The four bullets above are not a file of 21 laws. The landed seams are [`worktree_allocator.py`](https://github.com/dbccpage/anomalon/blob/911abc92053ac42f639c68cc75e489e8070a87d1/omega_engine_governance/infrastructure/swarm_control/worktree_allocator.py), [`worktree_teardown.py`](https://github.com/dbccpage/anomalon/blob/911abc92053ac42f639c68cc75e489e8070a87d1/omega_engine_governance/infrastructure/swarm_control/worktree_teardown.py), [`path_lease_registry.py`](https://github.com/dbccpage/anomalon/blob/911abc92053ac42f639c68cc75e489e8070a87d1/omega_engine_governance/domain/swarm_control/path_lease_registry.py), and [`merge_mutex.py`](https://github.com/dbccpage/anomalon/blob/911abc92053ac42f639c68cc75e489e8070a87d1/omega_engine_governance/domain/swarm_control/merge_mutex.py). `AuthorityEffect: None`. Allocation stores a record and does not call git. A second `acquire` raises `MergeMutexHeldError`. That mutex is not the **OEWOLAND** bout. The bout stays in **OEWOLAND** ([`woland_stage/README.md`](../../../../woland_stage/README.md)). **OEOS** implements `HostPortV1` under that arena ([`018_oeos/README.md`](../../../../018_oeos/README.md)). The joint route is the storyboard ([`lesson_1110_01_oeags_swarm_architecture.md`](../scripts/lesson_1110_01_oeags_swarm_architecture.md)).

---

## 4. Check for Understanding

1. **Why does OEAGS mandate serial landing rather than concurrent merging?**  
   *Answer:* Concurrent landing can introduce hidden semantic merge conflicts where individual files merge cleanly according to git, but together break global type safety or contract invariants.
2. **What protection does worktree lease management provide?**  
   *Answer:* It ensures that each running agent operates in an isolated filesystem root with its own git index, preventing file corruption across concurrent tasks.

---

## 5. Claim Hygiene Summary

1. **What it supports:** Supports the architecture of OEAGS concurrency isolation, snapshot worktree lifecycle, and serial landing rails.
2. **What it does not support:** Does not claim that git worktrees prevent all logical race conditions without automated test verification.
3. **Narrowest defensible claim:** OEAGS isolates concurrent agent executions into separate git worktrees and enforces serial landing under deterministic test verification.
4. **Next test needed:** Multi-pass delivery programs in Lesson 1110.02.
