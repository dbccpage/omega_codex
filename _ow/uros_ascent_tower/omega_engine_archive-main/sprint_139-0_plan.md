# Sprint 139-0: Cleanup Sprint

**Source:** Sprint 139 Retrospective + DevOps Review  
**Goal:** Address repo-wide ruff/mypy debt and add pip-audit to baseline.  
**Type:** Cleanup | **Capacity:** 10 points  
**Branch:** sprint-139-0 (from main)  
**Orchestrator:** Blackrod | **Product Owner:** ooutwire  

---

## Sprint Backlog

| Story | Title | Points | Priority | Owner |
|-------|--------|--------|----------|-------|
| STORY-139-0-001 | Address repo-wide ruff lint (84 errors) | 3 | P1 | developers_dev |
| STORY-139-0-002 | Address repo-wide mypy (26 errors, 15 files) | 5 | P1 | developers_dev |
| STORY-139-0-003 | Run pip-audit in CI or local for vulnerability baseline | 2 | P2 | devops_dev |

**Total:** 10 points  

---

## STORY-139-0-001: Repo-wide ruff (3 pts, P1)

**As a** developer **I want** the repo to pass `ruff check` with zero errors **so that** CI and local lint are green.

**Acceptance:** Run `python scripts/local_ci.py --fix`; fix remaining ruff errors; no new violations in Sprint 139 code; 139 test files remain in pytest collection.

**Test requirements:** Verification (lint). Gate: `ruff check .` exits 0.

---

## STORY-139-0-002: Repo-wide mypy (5 pts, P1)

**As a** developer **I want** mypy to pass on the repo **so that** type safety is enforced and CI type-check is green.

**Acceptance:** Fix mypy errors in 15 files; add msgpack stubs or type: ignore where justified; no new Any in public APIs; no regression in 139 modules.

**Test requirements:** Verification (type check). Gate: mypy (project config) passes.

---

## STORY-139-0-003: pip-audit baseline (2 pts, P2)

**As a** devops engineer **I want** pip-audit run in CI or documented **so that** we have a vulnerability baseline and HIGH/CRITICAL are triaged.

**Acceptance:** Add pip-audit to local_ci or runbook; one run captured; HIGH/CRITICAL documented or resolved.

**Test requirements:** Verification (ops). Gate: pip-audit runs; findings triaged.

---

## Definition of Done

- All three stories completed; acceptance criteria met.
- No Sprint 139 retro action item left open without completion or deferral.
- local_ci lint and type-check phases pass (or documented exception).

**Next:** /sprint-review 139-0 then /sprint-execution 139-0.
