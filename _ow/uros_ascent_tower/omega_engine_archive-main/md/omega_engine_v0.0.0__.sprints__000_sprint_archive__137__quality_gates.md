# Sprint 137 Quality Gates

**Sprint:** 137
**Date:** 2026-02-08
**Enforcer:** Blackrod

---

## Pre-Merge Gates

All PRs must pass before merge:

| Gate | Command | Threshold |
|------|---------|-----------|
| Ruff lint | `ruff check backend/ anomalon_kernel/` | 0 errors |
| Ruff format | `ruff format --check backend/ anomalon_kernel/` | No diff |
| mypy | `mypy backend/ anomalon_kernel/ --ignore-missing-imports` | 0 errors |
| pytest | `pytest tests/` | All pass |
| Backend coverage | `pytest --cov=backend` | >= 30% |
| Bandit | `bandit -r backend/ anomalon_kernel/` | 0 HIGH/CRITICAL |

---

## Story-Specific Gates

### STORY-137-001: Axiom of Persistence DB Migration

- [ ] Cartographer congruence score 1.0 for move
- [ ] No regression in workflow dispatch tests
- [ ] Orchestration pool and sdlc pool both tested

### STORY-137-002: Pilot Physics Lesson

- [ ] Stress test 001 passes (or equivalent opponent-processing run)
- [ ] Lesson artifact produced; Jester gate documented

### STORY-137-003: Silence Protocol

- [ ] No raw json.loads in kernel; Pydantic in place
- [ ] Lint/type-check clean on changed files

### STORY-137-004: News Engine Seed

- [ ] Scraper runs to 1000-URL cluster; no critical failures

---

## Opponent Processing Gate

- [ ] At least one stress test (001) run through Diamond Press with phase_history inspected; lower-tier tracking confirmed or issues logged.

---

## Sprint Exit Criteria

| Criterion | Status |
|-----------|--------|
| All stories complete | [ ] |
| All tests pass | [ ] |
| No coverage regression | [ ] |
| Retrospective scheduled | [ ] |

---

*Quality gates defined. Blackrod will enforce.*
