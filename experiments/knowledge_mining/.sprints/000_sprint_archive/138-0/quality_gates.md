# Sprint 138-0 Quality Gates

**Sprint:** 138-0 | **Type:** Tech Debt Cleanup

## Mandatory Gates

| Gate | Check |
|------|--------|
| Lint | `python scripts/local_ci.py --fix`; Ruff clean on 138-0–touched files |
| Test quality | `python scripts/test_quality_inspector.py tests/` — no VETO |
| Tests pass | pytest on touched test files |
| Doc | Runbook/README: verification worker startup; alembic_sdlc revision note or resolution |

## Definition of Done

- All five stories completed or pre-complete with evidence.
- Local CI passes; test quality inspector passes; no open 138 retro action items without story or deferral.
