---
name: run-api-e2e-tests
description: Run e2e tests for the API service. Use when the user wants to run API E2E tests.
---

# Run API E2E Tests

Run end-to-end tests for the Anomalon API service. Tests are located in `tests/e2e/`.

## Running All E2E Tests

```bash
pytest tests/e2e/ -v
```

## Running a Specific E2E Test

```bash
pytest tests/e2e/test_watch_command.py -v
pytest tests/e2e/test_content_factory_pipeline.py -v
```

## Running with Coverage

```bash
pytest tests/e2e/ -v --cov=backend --cov-report=term-missing
```

## Available E2E Tests

| Test File | Purpose |
|-----------|---------|
| `test_watch_command.py` | Tests workflow command watch functionality (command queue polling) |
| `test_content_factory_pipeline.py` | Tests content factory pipeline end-to-end |

## Notes

- E2E tests use pytest with asyncio support
- Tests may require database connectivity (check integration marker)
- Run from the repository root directory

## Related Skills

| Skill | Relationship |
|-------|--------------|
| run-tests | General test execution |
| e2e-test-loop | E2E test development workflow |
| fastapi | API endpoint patterns |

**Family:** testing (see [family_registry.md](../_shared/family_registry.md))
