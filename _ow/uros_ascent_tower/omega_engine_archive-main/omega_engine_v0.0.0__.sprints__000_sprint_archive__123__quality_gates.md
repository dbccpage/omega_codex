# Sprint 123 Quality Gates

| Gate | Threshold | Status |
|------|-----------|--------|
| Ruff lint | 0 errors | -- |
| Ruff format | 0 diffs | -- |
| mypy | 0 errors (backend/, mcp_servers/) | -- |
| pytest | 100% pass (all existing + new tests) | -- |
| Soviet Inspector | 0 weak assertions in new/modified test files | -- |
| local_ci.py | Full green run | -- |

## Story-Level Gates

| Story | Gate | Criteria |
|-------|------|----------|
| STORY-123-001 | Test pass | 44 tests in test_cognition_defender + test_task_router green |
| STORY-123-002 | Lint pass | 3 orphaned files pass ruff check + format |
| STORY-123-003 | Import test | `from backend.engines import TaskRouterEngine, LocalInferenceEngine` works |
| STORY-123-004 | Collection | `pytest --collect-only` succeeds without numpy |
| STORY-123-005 | Clean file | No conflict markers in uow.py |
| STORY-123-006 | Test pass | 4+ tests in test_local_ci_postmerge green |
| STORY-123-007 | Artifacts | All required sprint files present |
