---
name: commands-reference
description: Quick reference for all project commands: setup, testing, linting, database, and sprint orchestration. Use when setting up the dev environment, running tests, linting, migrations, or sprint CLI.
---
<!-- sovereign-header -->
```yaml
anomalon:
  category: governance
  uros_mapping: UROS-3
  families: [meta]
  status: Goo
  invariance_level: Tier 17
  codex_ref: tiers/t17_governance
```

# Commands Reference Skill

Quick reference for all project commands: setup, testing, linting, database, and sprint orchestration.

## When to Activate

- Setting up the development environment
- Running tests (pytest, Vitest, Playwright)
- Linting and formatting code
- Running database migrations
- Sprint orchestration CLI commands

## Instructions

### Setup Commands

```bash
# Python environment
python -m venv venv
source venv/bin/activate  # Linux/Mac
./venv/Scripts/activate   # Windows
pip install -e ".[dev]"   # Install with dev dependencies
npm install

# Initialize database (creates schema, seeds signals/nodes)
python -m backend.init_db
```

### Running the Application

```bash
# Run backend (FastAPI) - Linux/Mac
uvicorn backend.main:app --reload --port 8000

# Run backend (FastAPI) - Windows
./venv/Scripts/python.exe -m uvicorn backend.main:app --reload --port 8000

# Run Electron app
npm start

# Run both concurrently (vanilla frontend)
npm run dev

# Run with React frontend (Vite dev server)
npm run dev:react
```

### Testing Commands

```bash
# Python tests (pytest)
pytest                          # Run all tests
pytest tests/test_scraper.py    # Run single test file
pytest -k "test_name"           # Run specific test by name
pytest --cov=backend            # Run with coverage

# React unit tests (Vitest)
npm run test:react              # Run in watch mode
npm run test:react:run          # Run once

# E2E tests (Playwright)
npm run test:e2e                # Run headless
npm run test:e2e:headed         # Run with browser visible
npm run test:e2e:ui             # Playwright UI mode
npm run test:selector-contract  # Verify frontend selectors
```

### Linting & Type Checking

```bash
# Python linting (Ruff)
ruff check backend tests        # Check for lint errors
ruff check --fix backend tests  # Auto-fix lint errors
ruff format backend tests       # Format Python code

# JavaScript linting
npm run lint:js                 # ESLint for JavaScript

# Type checking
mypy backend/ anomalon_kernel/  # Python (per-module ignores in pyproject.toml)
cd frontend && npx tsc --noEmit                      # TypeScript
```

### Security Scanning

```bash
pip install bandit pip-audit    # Install security tools
bandit -r backend/              # Python security scan
pip-audit                       # Dependency vulnerability scan
npm audit                       # Node dependency scan
```

### Build Commands

```bash
npm run build                   # Electron app for distribution
npm run build:react             # React frontend only
```

### Database Migrations (Alembic)

```bash
# Each schema has its own config
alembic upgrade head                              # Main stpm schema
alembic -c alembic_sdlc.ini upgrade head          # SDLC schema
alembic -c alembic_research.ini upgrade head      # Research schema
alembic -c alembic_content.ini upgrade head       # Content Factory schema
```

#### Windows Alembic Setup

On Windows, `alembic` may not be in PATH. Use the Python module syntax instead:

```bash
# Windows alternative (use py -3.12 -m alembic)
py -3.12 -m alembic upgrade head
py -3.12 -m alembic -c alembic_sdlc.ini upgrade head
py -3.12 -m alembic -c alembic_content.ini upgrade head

# Check current migration state
py -3.12 -m alembic -c alembic_sdlc.ini current
py -3.12 -m alembic -c alembic_sdlc.ini heads

# Generate new migration
py -3.12 -m alembic -c alembic_sdlc.ini revision --autogenerate -m "description"

# Downgrade (rollback)
py -3.12 -m alembic -c alembic_sdlc.ini downgrade -1
```

**Note:** `py -3.12` uses the Python Launcher for Windows to invoke Python 3.12 explicitly.

**Source:** Sprint 052 Retrospective Action #4 (STORY-052-0-004)

### Sprint Orchestration CLI

```bash
python -m cli.sprint_orchestrator construct --sprint 033
python -m cli.sprint_orchestrator resume --sprint 033
python -m cli.sprint_orchestrator metrics --sprint 033
```

### Skills CLI

```bash
skill-cli --help                # Skill management commands

# Skill assignment
python scripts/assign_skill_to_agent.py assign blackrod code-review --proficiency advanced
python scripts/assign_skill_to_agent.py bulk .anomalon/sprints/005/skill_assignments.yaml
python scripts/assign_skill_to_agent.py list blackrod
```

### Utility Scripts

```bash
python scripts/check_db.py --verbose      # Comprehensive DB state check
python scripts/seed_agents_table.py       # Seed agents from filesystem
python scripts/seed_sprints.py            # Seed sprints from filesystem
python scripts/local_ci.py                # Run local CI checks
python scripts/local_ci.py --fix          # Auto-fix lint/format issues
```

## Checklist

- [ ] Virtual environment activated
- [ ] Dependencies installed (`pip install -e ".[dev]"`)
- [ ] Database initialized
- [ ] Tests passing before commit

## Related Skills

| Skill | Relationship |
|-------|--------------|
| database-config | Database connection and schema details |
| lint | Code quality checks |
| run-tests | Test execution patterns |
| commit | Git commit workflow |

## Constraints

See: [constraints.md](../_shared/constraints.md)

Summary:

- Reference documentation only - no constraints required
