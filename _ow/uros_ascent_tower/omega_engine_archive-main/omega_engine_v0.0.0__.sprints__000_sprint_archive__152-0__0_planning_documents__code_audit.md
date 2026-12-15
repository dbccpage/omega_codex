--- yaml
title: sprint_152-0_code_audit
file_name: code_audit.md
file_location: ~/anomalon/anomalon_kernel/.sprints/152-0/0_planning_documents/
status: Goo
invariance_level: Tier 7
logic_system: Subobject Classifier (Omega)
substrate: Markdown
schema_version: S=142
---

# Sprint 152-0 Code Audit — Pre-Sprint Discovery

**Date:** 2026-02-13
**Source:** Soviet Inspector full scan + Sprint 152 retrospective

---

## STORY-152-0-001: Weak Assertions Inventory

| File | Line | Violation | Current Code | Proposed Fix |
|------|------|-----------|-------------|-------------|
| test_self_repair.py | 258 | `len(x) >= 1` | `assert len(received) >= 1` | `assert received` |
| test_self_repair.py | 571 | `len(x) >= 1` | `assert len(escalations) >= 1` | `assert escalations` |
| test_self_repair.py | 685 | `>= 0` | `assert signal.severity >= 0` | `assert isinstance(signal.severity, int)` |
| test_self_repair.py | 719 | `>= 0` | `assert fp.attempt_count("Lambda_chaos") >= 0` | `assert isinstance(fp.attempt_count("Lambda_chaos"), int)` |
| test_crystallizer_integration.py | 252 | `len(x) >= 1` | `assert len(raw_rows) >= 1` | `assert raw_rows` |
| test_crystallizer_integration.py | 258 | `len(x) >= 1` | `assert len(candidates) >= 1` | `assert candidates` |
| test_cosmology.py | 160 | `>= 0` | `assert budget >= 0` | `assert isinstance(budget, (int, float))` |
| test_sovereign_inversion_latches.py | 134 | `len(x) >= 1` | `assert len(violations) >= 1` | `assert violations` |
| test_sovereign_inversion_latches.py | 193 | `len(x) >= 1` | `assert len(violations) >= 1` | `assert violations` |

**Total:** 9 violations in 4 files.

---

## STORY-152-0-002: Coverage Threshold Discovery

| Location | Current Value | Target |
|----------|-------------|--------|
| `pyproject.toml` [tool.coverage.report] fail_under | 80 | 80 |
| `scripts/local_ci.py` --cov-fail-under | 30 | 80 |

**Gap:** local_ci.py is 50 points below pyproject.toml. Need to verify if current coverage supports 80% before changing.

---

## STORY-152-0-003: BLOB Pre-Flight Discovery

| Check | Current State |
|-------|-------------|
| PostgreSQL service | Offline |
| BLOB tools (submit_commitment/submit_outcome) | MCP-dependent |
| Sprint execution pre-flight | No DB connectivity check |

**Scope:** Add a soft-gate check, not a hard block.
