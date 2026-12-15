---
name: database-config
description: PostgreSQL database configuration, schemas, and migration management. Use when connecting to databases, understanding schema layout, running Alembic migrations, or troubleshooting DB issues.
---
<!-- sovereign-header -->
```yaml
anomalon:
  category: governance
  uros_mapping: UROS-3
  families: [database]
  status: Goo
  invariance_level: Tier 17
  codex_ref: tiers/t17_governance
```

# Database Configuration Skill

PostgreSQL database configuration, schemas, and migration management.

## When to Activate

- Connecting to databases
- Understanding schema layout
- Running Alembic migrations
- Troubleshooting database issues

## Instructions

### MANDATORY: PostgreSQL 18 Only

**CRITICAL ENFORCEMENT:** ALL psql commands MUST use PostgreSQL 18:

```bash
"/mnt/c/Program Files/PostgreSQL/18/bin/psql.exe"
```

**FORBIDDEN:** PostgreSQL 17, 16, or any other version. NO EXCEPTIONS.

**Required pattern:**

```bash
PGPASSWORD=password "/mnt/c/Program Files/PostgreSQL/18/bin/psql.exe" -h localhost -U postgres -d <database> -c "<query>"
```

This applies to: Claude Code, Blackrod, all SADC agents, all subagents.
Violation triggers immediate escalation to Blackrod.

### Environment Variables

Configure via environment variables or `.env` file:

```bash
PG_HOST=localhost
PG_PORT=5432
PG_DB=scams        # Main application database
SDLC_DB=sdlc       # SDLC/agent orchestration database
CONTENT_DB=content # Content Factory database
PG_USER=postgres
PG_PASSWORD=<password>
```

### Script DB Credential Strategy

**For validation scripts** (Cartographer L3, exit criteria checks, retrospective validation), use environment variables consistent with the patterns above:

```python
import os
import psycopg

# Preferred: use env vars matching project convention
conn = psycopg.connect(
    host=os.getenv("PG_HOST", "localhost"),
    port=int(os.getenv("PG_PORT", "5432")),
    dbname=os.getenv("SDLC_DB", "sdlc"),
    user=os.getenv("PG_USER", "postgres"),
    password=os.getenv("PG_PASSWORD", ""),
)
```

**For CI and automated runs**, set `PG_PASSWORD` in the environment or use `.pgpass` on the host.

**Do NOT:** hardcode passwords in scripts or use default passwords like 'postgres' in committed code, or skip auth entirely.

**Source:** Sprint 107 Retrospective Action Item #2 -- exit criteria validation failed due to DB auth in shell context.

### Databases

| Database | Purpose |
|----------|---------|
| `scams` | Main application database (scam detection) |
| `sdlc` | Sprint orchestration (used by MCP server) |
| `content` | Content Factory (Aletheia Council pipeline) |

### Schemas

**`scams` database:**

- `stpm` - Main schema: sessions, signals, profiles, messages, app_logs
- `research` - Research projects and peer review
- `ops` - Operational data: profiles and encounters

**`sdlc` database:**

- `agents` - Agent hierarchy, skill assignments, agent metadata
- `sprints` - Sprint orchestration, evaluations

**`content` database:**

- `aletheia` - Content Factory: content_items, content_outputs, bias_checks, seo_metadata, latex_validations, publications

### Alembic Migrations

Each schema has its own alembic configuration:

| Config File | Versions Directory | Schema |
|------------|-------------------|--------|
| `alembic.ini` | `alembic/versions/` | stpm |
| `alembic_sdlc.ini` | `alembic_sdlc/versions/` | sdlc |
| `alembic_research.ini` | `alembic_research/versions/` | research |
| `alembic_content.ini` | `alembic_content/versions/` | content/aletheia |

**Migration commands:**

```bash
alembic upgrade head                              # Main stpm schema
alembic -c alembic_sdlc.ini upgrade head          # SDLC schema
alembic -c alembic_research.ini upgrade head      # Research schema
alembic -c alembic_content.ini upgrade head       # Content Factory schema

# Check current version
alembic -c alembic_sdlc.ini current
alembic -c alembic_sdlc.ini heads

# Rollback
alembic -c alembic_sdlc.ini downgrade -1
```

### Migration Naming Convention

Alembic stores revision IDs in `alembic_version.version_num VARCHAR(32)`. Revision IDs exceeding 32 characters will cause migration failures.

| Good (<=32 chars) | Bad (>32 chars) |
|-------------------|-----------------|
| `059_drop_unused_eval_tables` | `059_drop_unused_evaluation_tables` |
| `060_drop_unused_views` | `060_drop_unused_evaluation_views_and_tables` |

### Test Database

Tests use `scams_test` database (configurable via environment). Tests run in transactions that rollback for isolation.

### Graphiti/Neo4j Integration (Future)

For BLOB knowledge graph integration:

```bash
# Neo4j connection (when configured)
NEO4J_URI=bolt://localhost:7687
NEO4J_USER=neo4j
NEO4J_PASSWORD=<password>
```

See `scripts/graphiti_poc.py` for POC implementation.

## Checklist

- [ ] PostgreSQL 18 is the only version used
- [ ] Environment variables configured
- [ ] All migrations applied (`current` matches `heads`)
- [ ] Test database exists for pytest

## Related Skills

| Skill | Relationship |
|-------|--------------|
| alembic-migration | Creating new migrations |
| postgresql | Query patterns and optimization |
| commands-reference | Full command list |

**Family:** database (see [family_registry.md](../_shared/family_registry.md))

## Constraints

See: [constraints.md](../_shared/constraints.md)

Required: PG18_ONLY

Summary:
- PostgreSQL 18 is the ONLY allowed version (PG18_ONLY) - violations escalate to Blackrod
