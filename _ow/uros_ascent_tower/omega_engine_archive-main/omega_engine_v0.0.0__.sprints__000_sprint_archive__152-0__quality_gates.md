--- yaml
title: sprint_152-0_quality_gates
file_name: quality_gates.md
file_location: ~/anomalon/anomalon_kernel/.sprints/152-0/
status: Goo
invariance_level: Tier 7
logic_system: Subobject Classifier (Omega)
substrate: Markdown
schema_version: S=142
---

# Sprint 152-0 Quality Gates

**Sprint:** 152-0 (Cleanup)
**Enforcer:** Blackrod

---

## Gate 1: Soviet Inspector (STORY-152-0-001)

**Command:** `python scripts/test_quality_inspector.py tests/`
**Threshold:** 0 violations across entire test suite
**Current:** 9 violations in 4 files

---

## Gate 2: Test Suite Green (all stories)

**Command:** `pytest tests/ -v --tb=short`
**Threshold:** 0 failures
**Scope:** Full test suite — no regressions from assertion fixes

---

## Gate 3: Coverage Threshold Parity (STORY-152-0-002)

**Check:** `pyproject.toml` `fail_under` == `local_ci.py` `--cov-fail-under`
**Threshold:** Values must match

---

## Gate 4: Ruff Lint Clean

**Command:** `ruff check anomalon_kernel/ tests/ scripts/`
**Threshold:** 0 errors on modified files

---

## Verification Sequence

```
1. pytest tests/ -v --tb=short              # All tests pass
2. python scripts/test_quality_inspector.py tests/   # 0 violations
3. ruff check <modified files>              # Lint clean
```

All 3 steps must pass for sprint completion.
