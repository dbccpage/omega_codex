# Sprint 154-0 Quality Gates

## Gate Criteria

| Gate | Threshold | Status |
|------|-----------|--------|
| Ruff lint | 0 errors in modified files | [ ] |
| Mypy | No new type errors introduced | [ ] |
| Pytest | All tests pass (existing + new) | [ ] |
| Import gate | `run_crystallizer_scan` importable | [ ] |
| Integration test | Exists and skips gracefully without Ollama | [ ] |
| PPT compliance | kickoff.md + quality_gates.md + review.md exist | [ ] |
| New test count | Minimum 7 new tests (4 crystallizer + 3 integration) | [ ] |

## Story-Specific Gates

### STORY-154-0-001: PPT Verification
- [ ] `kickoff.md` exists in sprint 154-0 directory
- [ ] `quality_gates.md` exists in sprint 154-0 directory
- [ ] `review.md` exists in sprint 154-0 directory (after sprint-review)

### STORY-154-0-002: Crystallizer Scan Import
- [ ] `from anomalon_kernel.agents_mcp.handlers.crystallizer_handlers import run_crystallizer_scan` succeeds
- [ ] Function is in `__init__.py` `__all__` exports
- [ ] Returns dict with `patterns_detected` key
- [ ] Minimum 4 unit tests in `tests/test_crystallizer_scan_import.py`
- [ ] No modifications to existing `handle_run_crystallizer_scan` async handler

### STORY-154-0-003: Ollama Integration Test
- [ ] Test file: `tests/test_ollama_integration.py`
- [ ] All tests marked `@pytest.mark.integration`
- [ ] Tests skip when Ollama not running (no failures in CI)
- [ ] Minimum 3 integration tests
- [ ] No bare `assert True` or tautological assertions

## Soviet Inspector Criteria

- [ ] No weak assertions (`assert True`, `assert result`, bare `assert`)
- [ ] All error cases test specific exception types
- [ ] Response structures verified with exact key checks
- [ ] No test depends on external state without skip guard
