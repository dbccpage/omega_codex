# Sprint 111-0 Quality Gates

**Theme:** Sprint 111 Cleanup -- PPT Compliance & Test Quality
**Date:** 2026-02-06

---

## Quality Gates

| Gate | Threshold | Applies To |
|------|-----------|------------|
| Soviet Inspector | 0 violations in test_mcp_handlers.py | STORY-111-0-001 |
| pytest | All tests pass after assertion changes | STORY-111-0-001 |
| Skill content review | New sections present and coherent | STORY-111-0-002, 003 |
| Skill sync | .claude/ = .anomalon/ for modified skills | STORY-111-0-002, 003 |
| ruff check | 0 errors on modified files | STORY-111-0-001 |

## Exit Criteria

| Criterion | Required | Story |
|-----------|----------|-------|
| All 21 weak assertions replaced | Yes | 001 |
| Soviet Inspector passes on test_mcp_handlers.py | Yes | 001 |
| All existing tests still pass | Yes | 001 |
| "PPT bypass detection" section in sprint-execution skill | Yes | 002 |
| "INFORMAL" sprint labeling guidance documented | Yes | 002 |
| BLOB enforcement gap documented in sprint-execution | Yes | 003 |
| Lightweight BLOB recommendation added | Yes | 003 |

## Test Quality Gate (Soviet Inspector)

| Check | Status |
|-------|--------|
| No weak assertions (`>= 1`, `>= 0`, `assert True`) in test_mcp_handlers.py | Pending |
| No regression in existing test pass rate | Pending |
