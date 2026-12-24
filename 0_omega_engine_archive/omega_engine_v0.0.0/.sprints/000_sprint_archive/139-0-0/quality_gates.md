# Sprint 139-0-0 Quality Gates

**Sprint:** 139-0-0 | **Type:** Cleanup (follow-up)

## Mandatory Gates

| Gate | Check |
|------|--------|
| Lint (ruff) | Ruff check + format remain passing on CI scope |
| Type check (mypy) | mypy passes on backend/, anomalon_kernel/, cli/, tests/ or documented exception |
| Test quality | test_quality_inspector.py tests/ — no VETO |
| Tests pass | pytest tests/ — all pass |
| PR | 139-0 changes committed; PR opened to main per /github skill |

## Definition of Done

- 139-0-0-001: Mypy pass or documented exception.
- 139-0-0-002: All 139-0 artifacts committed; PR created and linked.
