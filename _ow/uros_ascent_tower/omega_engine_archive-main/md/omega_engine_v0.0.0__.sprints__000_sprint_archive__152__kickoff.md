--- yaml
title: sprint_152_kickoff
file_name: kickoff.md
file_location: ~/anomalon/anomalon_kernel/.sprints/152/
status: Goo
invariance_level: Tier 15
logic_system: Subobject Classifier (Omega)
substrate: Markdown
schema_version: S=142
---

# Sprint 152 Kickoff — Hardened Testing (Diamond Press)

**Date:** 2026-02-13
**Sprint:** 152
**SAGA:** SAGA-005 Phase 3 (Diamond Hardening)
**Branch:** sprint-152
**Orchestrator:** Blackrod (Enforcer)

---

## Sprint Goal

Implement the test infrastructure that enforces Diamond Hardening:

1. **HardenedTensorMock** — Domain-aware test double replacing `unittest.mock` for Tier 0-5
2. **Homotopy Perturbation Tests** — Every engine gets perturbation stability tests
3. **80% Branch Coverage** — Cartographer's Latch enforced in CI
4. **Chaos Invariant Report** — Per-engine perturbation stability scores

**The Diamond Press does not print on soft paper.**

---

## Team Allocation

| Role | Agent | Responsibility |
|------|-------|----------------|
| Orchestrator | Blackrod | Sprint oversight, quality enforcement |
| Executor | Claude Code (Agent Mode) | Implementation of all stories |
| Reviewer | ooutwire | Sprint review and approval |

---

## Sprint Capacity

| Metric | Value |
|--------|-------|
| Total Points | 26 |
| Stories | 6 |
| Duration | Standard sprint |
| Risk Level | Medium |

---

## Story Execution Order

```
STORY-152-001 (HardenedTensorMock)     <- Foundation, all others depend on this
    |
    +-> STORY-152-002 (Top-Level Engines)
    +-> STORY-152-003 (Codegen Engines)     <- Parallel track
    +-> STORY-152-004 (Inference + Gateway) <- Parallel track
    |
    +-> STORY-152-005 (CI Coverage)         <- After tests are written
    +-> STORY-152-006 (Chaos Report)        <- After perturbation data exists
```

---

## Pre-Flight Results

| Check | Result | Notes |
|-------|--------|-------|
| Git branch | main | Will create sprint-152 at execution |
| Working tree | Clean (3 untracked witness files) | OK |
| Prior Sprint 152 commits | None found | Fresh start |
| Orphaned sprints | None (`.stress-tests-done` is meta) | OK |
| CrystallizationWatchdog | Needs DB; no offline candidates | No stories added |
| OmegaAssigner | All Lambda IDs = UNKNOWN | Expected for first-time work |
| PostgreSQL | Not checked (no DB stories) | N/A |

---

## Risks and Mitigations

| Risk | Impact | Mitigation |
|------|--------|------------|
| Current branch coverage < 80% | CI gate would block | STORY-005 adds infrastructure; tests in 002-004 raise coverage |
| Education engines (lesson_factory, etc.) complex to perturb | Scope creep | Education engines deferred to Sprint 153 if needed |
| Codegen Monkey exemptions must be removed | Breaking existing CI | Add homotopy tests before removing exemptions |

---

## Definition of Done

- [ ] All 6 stories pass acceptance criteria
- [ ] All three latches (Jester, Monkey, Cartographer) pass
- [ ] 80% branch coverage on anomalon_kernel/
- [ ] Chaos Invariant Report generated
- [ ] Zero lint errors (ruff)
- [ ] Zero type errors (mypy)
- [ ] All tests pass (pytest)
- [ ] Sprint artifacts committed to anomalon_kernel/.sprints/152/
