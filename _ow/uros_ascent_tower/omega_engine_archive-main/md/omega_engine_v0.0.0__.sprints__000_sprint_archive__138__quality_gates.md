# Sprint 138 Quality Gates

## Code Quality

- [ ] Ruff lint clean on all touched files (`ruff check`, `ruff format`).
- [ ] mypy type check clean on touched files (no new `Any` or untyped public APIs).
- [ ] No `print()`; use structlog/injected logger per [IO-PURGE].
- [ ] DB connection via URL factory / config injection; no f-string connection strings per [DB-URI].

## Tests

- [ ] `pytest tests/test_event_spine.py` passes (no regression).
- [ ] New tests for migration, trigger, worker, capability gate, and event_spine wiring pass.
- [ ] Minimum coverage maintained or improved on `event_spine.py` and new modules.

## Security

- [ ] No secrets in code; config from env/Settings.
- [ ] Capability gate fails closed (tentative/quarantine → tool aborted).

## Database

- [ ] Alembic upgrade and downgrade run successfully (local or CI).
- [ ] PostgreSQL 18 compatible.

## Review

- [ ] All stories have acceptance criteria and test requirements satisfied.
- [ ] Documentation: event_spine canonical doc or sprint docs updated if contract changes.
