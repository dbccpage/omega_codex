# Sprint 113 Quality Gates

**Sprint:** 113 -- "Layer 0 Complete"
**Date:** 2026-02-06
**Status:** PENDING

---

## Pre-Execution Gates

| Gate | Criteria | Status |
|------|----------|--------|
| Sprint plan exists | `sprint_113_plan.md` in `.anomalon/sprints/113/` | [ ] |
| Kickoff exists | `kickoff.md` in `.anomalon/sprints/113/` | [ ] |
| Quality gates exist | This file | [ ] |
| Review approved | `/sprint-review` completed | [ ] |
| Branch exists | `sprint-113` branch created | [ ] |

---

## Story Quality Gates

### L0-002: Cartographer Congruence MCP Tool (5 pts)

| Gate | Criteria | Status |
|------|----------|--------|
| MCP tool registered | `validate_blob_congruence` in TOOL_HANDLERS | [ ] |
| Reuses existing logic | Imports from `scripts/cartographer_validate.py` | [ ] |
| SQL injection protection | ALLOWED_TABLES enforced | [ ] |
| Event Spine integration | `congruence_check` event emitted | [ ] |
| Tests pass | `pytest tests/test_cartographer_mcp.py` -- 8/8 | [ ] |
| Lint clean | `ruff check mcp_servers/agents_mcp/handlers/cartographer_handlers.py` | [ ] |

### L0-006: Crystallizer v1 (5 pts)

| Gate | Criteria | Status |
|------|----------|--------|
| Scan tool registered | `run_crystallizer_scan` in TOOL_HANDLERS | [ ] |
| Constants tool registered | `get_crystallized_constants` in TOOL_HANDLERS | [ ] |
| Pattern hashing | SHA-256 of normalized text | [ ] |
| Unique index migration | `071_crystallizer_unique_hash.py` applied | [ ] |
| Upsert behavior | ON CONFLICT increments count | [ ] |
| Crystallization threshold | `crystallized_at` set at count >= 5 | [ ] |
| Event Spine integration | `crystallizer_scan` and `pattern_crystallized` events | [ ] |
| Tests pass | `pytest tests/test_crystallizer.py` -- 10/10 | [ ] |
| Lint clean | `ruff check mcp_servers/agents_mcp/crystallizer.py` | [ ] |

### L0-005: EFF Manual Baseline (3 pts)

| Gate | Criteria | Status |
|------|----------|--------|
| Baseline file exists | `.anomalon/eff/baseline.yaml` | [ ] |
| All agents covered | Every `.anomalon/agents/*.md` has an entry | [ ] |
| Score ranges valid | All scores 1-10 inclusive | [ ] |
| Three dimensions | utility, reliability, cost_efficiency per agent | [ ] |
| Validation script | `python scripts/validate_eff_baseline.py` exits 0 | [ ] |
| Tests pass | `pytest tests/test_eff_baseline.py` -- 6/6 | [ ] |
| Lint clean | `ruff check scripts/validate_eff_baseline.py` | [ ] |

### L0-008: Skills Parity Report (3 pts)

| Gate | Criteria | Status |
|------|----------|--------|
| Report script exists | `scripts/skills_parity_report.py` | [ ] |
| Categories correct | matched, diverged, anomalon-only, claude-only | [ ] |
| JSON output | `--json` flag produces valid JSON | [ ] |
| File output | `--output PATH` writes report | [ ] |
| Exit codes | 0 = no drift, 1 = drift detected | [ ] |
| Tests pass | `pytest tests/test_skills_parity.py` -- 8/8 | [ ] |
| Lint clean | `ruff check scripts/skills_parity_report.py` | [ ] |

---

## Cross-Cutting Quality Gates

| Gate | Criteria | Status |
|------|----------|--------|
| Ruff lint | `ruff check mcp_servers/ scripts/ tests/` -- 0 errors | [ ] |
| All sprint tests | `pytest tests/test_cartographer_mcp.py tests/test_crystallizer.py tests/test_eff_baseline.py tests/test_skills_parity.py` -- 32/32 | [ ] |
| 1 migration only | Only `071_crystallizer_unique_hash.py` (L0-006) | [ ] |
| No regressions | Existing tests still pass | [ ] |
| Event Spine events | L0-002 and L0-006 emit to Event Spine | [ ] |

---

## Post-Execution Gates

| Gate | Criteria | Status |
|------|----------|--------|
| All stories complete | 4/4 stories done | [ ] |
| All tests pass | 32/32 new tests + no regressions | [ ] |
| Retrospective written | `retrospective.md` exists | [ ] |
| Layer 0 closed | All 8 L0 stories complete (Sprint 110 + 113) | [ ] |
