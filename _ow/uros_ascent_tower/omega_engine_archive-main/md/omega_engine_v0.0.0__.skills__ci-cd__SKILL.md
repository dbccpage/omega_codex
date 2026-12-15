---
name: ci-cd
description: CI/CD pipelines with GitHub Actions including workflow design, validation, and templates. Use for pipeline setup, workflow debugging, or CI optimization.
---
<!-- sovereign-header -->
```yaml
anomalon:
  category: git-ci
  uros_mapping: UROS-3
  families: [code-quality]
  status: Goo
  invariance_level: Tier 7
  codex_ref: tiers/t07_computational
```

# CI/CD with GitHub Actions

Pipeline design, workflow validation, and templates.

## Anomalon CI Pipeline

```yaml
# .github/workflows/ci.yml triggers on push/PR to main and sprint-* branches

Jobs (in order):
1. lint          # Ruff, ESLint, TypeScript
2. type-check    # mypy
3. react-tests   # Vitest
4. test          # pytest + coverage (min 30%)
5. security      # Bandit, pip-audit, npm audit
6. build         # Electron build (requires all above)
```

## Workflow Template

```yaml
name: CI

on:
  push:
    branches: [main, sprint-*]
  pull_request:
    branches: [main]

jobs:
  test:
    runs-on: ubuntu-latest

    services:
      postgres:
        image: postgres:18
        env:
          POSTGRES_PASSWORD: test
        ports:
          - 5432:5432
        options: >-
          --health-cmd pg_isready
          --health-interval 10s
          --health-timeout 5s
          --health-retries 5

    steps:
      - uses: actions/checkout@v4
      - uses: actions/setup-python@v5
        with:
          python-version: '3.12'
      - run: pip install -e ".[dev]"
      - run: pytest --cov=backend --cov-fail-under=30
```

## Validation Checklist

Before merging workflow changes:

```bash
# Validate YAML syntax
python -c "import yaml; yaml.safe_load(open('.github/workflows/ci.yml'))"

# Or use actionlint (recommended)
actionlint .github/workflows/*.yml
```

- [ ] YAML syntax valid
- [ ] Service containers have health checks
- [ ] Actions pinned to versions (not `@latest`)
- [ ] Secrets not hardcoded
- [ ] Matrix builds if multi-version testing needed

## Common Issues

| Issue | Fix |
|-------|-----|
| Service not ready | Add health check + wait |
| Slow builds | Add caching for pip/npm |
| Flaky tests | Retry action or fix test |
| Permission denied | Check `GITHUB_TOKEN` permissions |

## Caching

```yaml
- uses: actions/cache@v4
  with:
    path: ~/.cache/pip
    key: ${{ runner.os }}-pip-${{ hashFiles('**/pyproject.toml') }}
```

## Related Skills

| Skill | Relationship |
|-------|--------------|
| run-tests | CI executes tests defined by run-tests |
| lint | CI runs lint checks defined by lint skill |
| security-scan | CI runs security scans defined by security-scan |
| commit | Commits trigger CI pipelines |
| github | PRs and merges interact with CI checks |

**Family:** code-quality (see [family_registry.md](../_shared/family_registry.md))

## Constraints

See: [constraints.md](../_shared/constraints.md)

Required: APPROVAL_REQUIRED
