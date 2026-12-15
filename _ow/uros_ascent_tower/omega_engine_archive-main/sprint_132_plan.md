# STATUS: IN PROGRESS
# Branch: sprint-132

---

# Sprint 132 Plan: "The Singularity — T-SQL to PostgreSQL Migration"

## Sprint Goal

Migrate the `llangwire` database (2,501 lines T-SQL DDL) from SQL Server to PostgreSQL using a tiered inference strategy that minimizes Opus cost. Deliver the Tier 0 deterministic converter, Nabla gradient sensor, and SDLC workflow orchestration for the complete migration pipeline.

**Capacity:** 34 points (7 stories)
**Branch:** `sprint-132`
**Prerequisite:** PostgreSQL 18 running locally, Sprint 131 merged

---

## ADR-132-001: Tiered Inference Strategy

**Context:** The `llangwire` database contains 2,501 lines of T-SQL DDL across 6 schemas (`documents`, `learning`, `linguistics`, `lookups`, `part_of_speech`, `research`), with tables, views, stored procedures, indexes, and constraints. Converting this with a single Opus call would be expensive and error-prone.

**Decision:** Use a 3-tier approach:

| Tier | Engine | Coverage | Cost | Nabla |
|------|--------|----------|------|-------|
| **Tier 0** | Python regex (`tsql_converter.py`) | ~80% — data types, brackets, GO, SET, storage hints | $0.00 | ∇ = 0.0 (deterministic) |
| **Tier 2** | Local Llama-3 / Qwen | ~15% — complex CASE expressions, view rewrites | ~$0.00 | ∇ ∈ (0, 0.3) |
| **Tier 3** | Claude Opus 4.6 | ~5% — stored procedures, triggers, ambiguous logic | ~$2-5 | ∇ ∈ (0, 0.5) |

**Rationale:**
1. Deterministic regex handles the bulk of mechanical translation (zero hallucination risk)
2. Local models handle moderate complexity (no API cost)
3. Opus is reserved for genuinely hard problems (procedures, triggers, domain logic)
4. Each tier's output is measured by the Nabla sensor before promotion

**Constraints:**
- Tier 3 is invoked ONLY when Tier 0+2 produce ∇ > 0.3
- All tiers write to the same output file; later tiers patch, not replace
- The Cartographer verifies every promotion with a dry-run against local Postgres

---

## ADR-132-002: Nabla Gradient Measurement

**Context:** We need a way to measure "distance from valid PostgreSQL" for any SQL candidate, regardless of which tier produced it.

**Decision:** Implement a `NablaSensor` that computes:
- **∇ (Nabla):** First-order gradient = ratio of (T-SQL residue + syntax errors) to total statements
- **H (Hessian):** Second-order stability check = perturb the solution and re-measure; if ∇ stays near 0 under perturbation, the solution is globally stable

**Formula:**
```
∇ = (residue_count + syntax_errors) / max(total_statements, 1)
H_stable = all(|∇_perturbed - ∇_original| < 0.1) for 5 perturbations
```

**Integration:**
- Tier 0 converter calls `NablaSensor.measure()` on its output
- CI pipeline includes a Nabla gate: merge blocked if ∇ > 0.05
- Results logged to `.anomalon/sprints/132/nabla_telemetry.json`

---

## ADR-132-003: Schema Encoding

**Context:** The source SQL file (`full_database_schema_20250820.sql`) is UTF-16LE encoded (SQL Server Management Studio export default).

**Decision:** Convert to UTF-8 as the first pipeline step. Store the UTF-8 version as `full_database_schema_utf8.sql` alongside the original.

**Rationale:** All Python tooling, Postgres `\i`, and CI pipelines expect UTF-8. The original is preserved for reference.

---

## Stories

| Story ID | Points | Priority | Description |
|----------|--------|----------|-------------|
| STORY-132-001 | 5 | P0 | Tier 0 T-SQL to PostgreSQL converter |
| STORY-132-002 | 5 | P0 | Nabla gradient sensor |
| STORY-132-003 | 3 | P0 | SDLC workflow JSONs for migration pipeline |
| STORY-132-004 | 8 | P0 | Execute Tier 0 on llangwire schema, measure ∇ |
| STORY-132-005 | 5 | P1 | Tier 2 local model pass on Tier 0 residuals |
| STORY-132-006 | 5 | P1 | Tier 3 Opus pass on remaining ∇ > 0.3 segments |
| STORY-132-007 | 3 | P1 | Create llangwire database in local Postgres, validate with dry-run |

---

### STORY-132-001: Tier 0 T-SQL to PostgreSQL Converter (5 pts, P0)

**As a** database engineer
**I want** a deterministic regex-based T-SQL to PostgreSQL converter
**So that** ~80% of the DDL migration is handled at zero cost with zero hallucination risk

**Modified/Created files:**
- `backend/functions/migration/__init__.py` — Package init
- `backend/functions/migration/tsql_converter.py` — Converter implementation

**Acceptance criteria:**
1. Converts all T-SQL data types to Postgres equivalents (NVARCHAR→VARCHAR, DATETIME2→TIMESTAMPTZ, etc.)
2. Removes T-SQL-specific syntax (GO, SET ANSI_NULLS, COLLATE, storage hints, ON [DATA])
3. Converts bracket identifiers to lowercase double-quoted identifiers
4. Produces a JSON report with per-rule match counts and Nabla scores
5. Handles the full 2,501-line llangwire schema without crashing
6. Each rule has an explicit Nabla confidence score

---

### STORY-132-002: Nabla Gradient Sensor (5 pts, P0)

**As a** system architect
**I want** a tool that measures the gradient distance between SQL output and valid PostgreSQL
**So that** we can objectively determine when conversion is "done" (∇ ≈ 0)

**Modified/Created files:**
- `backend/functions/migration/nabla_sensor.py` — Sensor implementation

**Acceptance criteria:**
1. `measure()` returns Nabla vector with residue list, syntax errors, statement counts
2. `hessian_check()` perturbs SQL and verifies stability under perturbation
3. `dry_run()` executes SQL in a rolled-back Postgres transaction
4. `measure_gradient()` provides MCP-compatible entry point
5. T-SQL residue detection covers all 17+ known patterns
6. Nabla = 0.0 for clean Postgres, >0 proportional to errors, ∞ for non-SQL

---

### STORY-132-003: SDLC Workflow JSONs (3 pts, P0)

**As a** workflow engineer
**I want** Sprint 132-specific SDLC workflows that orchestrate the tiered migration
**So that** the migration follows a measurable, repeatable pipeline

**Modified/Created files:**
- `.anomalon/sprints/132/workflows/s132_planning.json`
- `.anomalon/sprints/132/workflows/s132_execution.json`
- `.anomalon/sprints/132/workflows/s132_review.json`
- `.anomalon/sprints/132/workflows/s132_retrospective.json`
- `.anomalon/sprints/132/workflows/s132_gitops.json`

**Acceptance criteria:**
1. Planning workflow maps the T-SQL manifold (schema inventory, dependency graph)
2. Execution workflow implements the Tier 0 → Tier 2 → Tier 3 escalation loop
3. Review workflow runs Nabla sensor on output, compares against source schema
4. Retrospective workflow analyzes telemetry (Nabla trends, tier escalation frequency)
5. GitOps workflow handles branch creation, commit, PR, and merge

---

### STORY-132-004: Execute Tier 0 on llangwire Schema (8 pts, P0)

**As a** database engineer
**I want** to run the Tier 0 converter on the full llangwire schema
**So that** we have a baseline Postgres DDL and know exactly what remains for Tier 2/3

**Acceptance criteria:**
1. Tier 0 converter processes all 2,501 lines
2. Output DDL is syntactically measurable by Nabla sensor
3. Conversion report identifies: rules applied, residuals, warnings
4. ∇ < 0.2 for the aggregate output (target: 80%+ clean conversion)
5. Residual segments flagged for Tier 2/3 escalation

---

### STORY-132-005: Tier 2 Local Model Pass (5 pts, P1)

**As a** system architect
**I want** a local LLM to clean up Tier 0 residuals
**So that** we minimize Opus API costs while handling moderate complexity

**Acceptance criteria:**
1. Tier 2 processes only segments with ∇ > 0.1 from Tier 0
2. Uses local Llama-3 or Qwen via ollama/vllm
3. Each segment re-measured by Nabla sensor after Tier 2 pass
4. Segments still ∇ > 0.3 are escalated to Tier 3

---

### STORY-132-006: Tier 3 Opus Pass (5 pts, P1)

**As a** system architect
**I want** Opus to handle the genuinely hard conversion segments
**So that** stored procedures, triggers, and ambiguous logic are correctly migrated

**Acceptance criteria:**
1. Only invoked for segments with ∇ > 0.3 after Tier 2
2. Uses structured prompts with T-SQL source + Postgres target context
3. Each segment re-measured by Nabla sensor
4. Final aggregate ∇ < 0.05

---

### STORY-132-007: Create llangwire Database in Local Postgres (3 pts, P1)

**As a** database engineer
**I want** the converted DDL to execute cleanly against local PostgreSQL 18
**So that** we have a working database instance for the linguistics research platform

**Acceptance criteria:**
1. `CREATE DATABASE llangwire;` succeeds on local Postgres 18
2. All 6 schemas created (`documents`, `learning`, `linguistics`, `lookups`, `part_of_speech`, `research`)
3. All tables created with correct types and constraints
4. All views created and queryable
5. Nabla dry_run returns ∇ = 0.0
6. Hessian check confirms global stability

---

## Dependencies

```
STORY-132-001 (Tier 0 converter)
    └── STORY-132-004 (Execute Tier 0)
        └── STORY-132-005 (Tier 2 pass)
            └── STORY-132-006 (Tier 3 pass)
                └── STORY-132-007 (Create database)

STORY-132-002 (Nabla sensor)
    └── Used by STORY-132-004, -005, -006, -007

STORY-132-003 (SDLC workflows)
    └── Independent, orchestrates the above
```

## Risk Register

| Risk | Impact | Mitigation |
|------|--------|------------|
| SQL file encoding issues | Medium | UTF-8 pre-conversion (ADR-132-003) ✅ |
| Stored procedures need manual rewrite | High | Flag with ∇ = 1.0, defer to Tier 3 |
| Postgres 18 compatibility edge cases | Medium | Dry-run every segment before merge |
| Local model quality insufficient for Tier 2 | Low | Escalate to Tier 3 (cost increase acceptable) |
