---
name: postgresql
description: PostgreSQL development patterns, gotchas, and project conventions. Use for schema design, query optimization, and database decisions.
---

<!-- sovereign-header -->
```yaml
anomalon:
  category: core-dev
  uros_mapping: UROS-4
  families: [database]
  status: Goo
  invariance_level: Tier 7
  codex_ref: tiers/t07_computational
```

# PostgreSQL Development

Project conventions and PostgreSQL gotchas. Skip generic syntax - focus on decisions and pitfalls.

## Project Conventions

**PostgreSQL 18 ONLY** - See `postgresql-18-only` skill for enforcement.

**Naming:**

- `snake_case` for tables/columns (unquoted identifiers lowercase automatically)
- Singular table names: `user`, `order`, `session`
- FK columns: `{referenced_table}_id` (e.g., `user_id`)

**Schemas:**

- `scams` database: `stpm.*`, `research.*`, `ops.*`
- `sdlc` database: `agents.*`, `sprints.*`

**Agents MCP Database Tables:**

| Table | Purpose |
|-------|---------|
| `agents.agents` | Agent definitions (name, description, tools, model_tier) |
| `agents.skills` | Skill assignments to agents (agent_id, skill_id, proficiency) |
| `agents.evaluations_sprints` | BLOB1/BLOB2 evaluation records |

**DROPPED tables (do not use):**

- `agents.skill_definitions` - dropped, skills are filesystem-based
- `agents.skill_definitions_v2` - never existed

**Skill storage:** Skills are managed via filesystem (`.claude/skills/` for Claude Code, `.anomalon/skills/` for MCP).

**Source:** Sprint 100-0 - MCP server diagnosis

## Critical Gotchas

| Gotcha | Problem | Fix |
|--------|---------|-----|
| **YAML colons in frontmatter** | Unquoted `:` parsed as key separator | Quote strings containing colons |
| **FK indexes not auto-created** | Slow joins, lock contention on parent deletes | Always `CREATE INDEX` on FK columns |
| **UNIQUE allows multiple NULLs** | Unexpected duplicates | Use `NULLS NOT DISTINCT` (PG15+) |
| **No silent truncation** | `NUMERIC(2,0)` rejects 999 (error, not truncate) | Size columns appropriately |
| **MVCC dead tuples** | Bloat from updates/deletes | Tune autovacuum, avoid hot-row churn |
| **Sequences have gaps** | IDs like 1,2,5,6 after rollbacks | This is normal - don't "fix" it |

## Data Type Decisions

| Need | Use | Avoid |
|------|-----|-------|
| IDs | `BIGINT GENERATED ALWAYS AS IDENTITY` | `SERIAL` (legacy) |
| Global/opaque IDs | `UUID` with `gen_random_uuid()` | String IDs |
| Timestamps | `TIMESTAMPTZ` | `TIMESTAMP` (no timezone) |
| Money | `NUMERIC(p,s)` | `MONEY`, `FLOAT` |
| Strings | `TEXT` | `VARCHAR(n)`, `CHAR(n)` |
| JSON | `JSONB` | `JSON` (unless order matters) |

## Index Selection

| Query Pattern | Index Type |
|---------------|------------|
| Equality, range (`=`, `<`, `>`) | B-tree (default) |
| Array containment (`@>`, `&&`) | GIN |
| Full-text search | GIN on `tsvector` |
| Range types (`&&`, `@>`) | GiST |
| Similarity (`<->`) | GiST with pg_trgm |
| Vector similarity | HNSW or IVFFlat (pgvector) |

**Partial indexes** for filtered queries:

```sql
CREATE INDEX idx_orders_pending ON orders(created_at) WHERE status = 'pending';
```

**Covering indexes** to avoid heap lookups:

```sql
CREATE INDEX idx_orders_user ON orders(user_id) INCLUDE (status, total);
```

## Common Query Patterns

### UPSERT (Insert or Update)

```sql
INSERT INTO settings (user_id, key, value)
VALUES (123, 'theme', 'dark')
ON CONFLICT (user_id, key)
DO UPDATE SET value = EXCLUDED.value;
```

### Cursor Pagination (O(1) vs OFFSET O(n))

```sql
-- Good: Cursor-based (O(1) regardless of page)
SELECT * FROM products WHERE id > $last_id ORDER BY id LIMIT 20;

-- Bad: OFFSET-based (O(n) - scans all skipped rows)
SELECT * FROM products ORDER BY id LIMIT 20 OFFSET 1000;
```

### Queue Processing with FOR UPDATE SKIP LOCKED

```sql
-- Atomic claim of next available job
UPDATE jobs SET status = 'processing', started_at = NOW()
WHERE id = (
  SELECT id FROM jobs WHERE status = 'pending'
  ORDER BY created_at LIMIT 1
  FOR UPDATE SKIP LOCKED
) RETURNING *;
```

### RLS Policy Optimization

```sql
-- Good: Wrap auth function in SELECT (prevents re-evaluation per row)
CREATE POLICY policy ON orders
  USING ((SELECT auth.uid()) = user_id);

-- Bad: Function called for every row
CREATE POLICY policy ON orders
  USING (auth.uid() = user_id);
```

## Anti-Pattern Detection Queries

### Find Unindexed Foreign Keys

```sql
SELECT conrelid::regclass AS table_name, a.attname AS fk_column
FROM pg_constraint c
JOIN pg_attribute a ON a.attrelid = c.conrelid AND a.attnum = ANY(c.conkey)
WHERE c.contype = 'f'
  AND NOT EXISTS (
    SELECT 1 FROM pg_index i
    WHERE i.indrelid = c.conrelid AND a.attnum = ANY(i.indkey)
  );
```

### Find Slow Queries (requires pg_stat_statements)

```sql
SELECT query, mean_exec_time, calls,
       total_exec_time / 1000 / 60 AS total_minutes
FROM pg_stat_statements
WHERE mean_exec_time > 100  -- ms
ORDER BY mean_exec_time DESC
LIMIT 20;
```

### Check Table Bloat

```sql
SELECT relname, n_dead_tup, n_live_tup,
       ROUND(n_dead_tup::numeric / NULLIF(n_live_tup, 0) * 100, 2) AS dead_ratio,
       last_vacuum, last_autovacuum
FROM pg_stat_user_tables
WHERE n_dead_tup > 1000
ORDER BY n_dead_tup DESC;
```

### Find Unused Indexes

```sql
SELECT schemaname, relname, indexrelname, idx_scan
FROM pg_stat_user_indexes
WHERE idx_scan = 0
  AND indexrelname NOT LIKE '%_pkey'
ORDER BY pg_relation_size(indexrelid) DESC;
```

## Configuration Template

```sql
-- Connection limits (adjust based on available RAM)
ALTER SYSTEM SET max_connections = 100;
ALTER SYSTEM SET work_mem = '8MB';

-- Timeouts (prevent runaway queries/transactions)
ALTER SYSTEM SET idle_in_transaction_session_timeout = '30s';
ALTER SYSTEM SET statement_timeout = '30s';

-- Monitoring extension
CREATE EXTENSION IF NOT EXISTS pg_stat_statements;

-- Security defaults (revoke public schema access)
REVOKE ALL ON SCHEMA public FROM public;

-- Apply changes
SELECT pg_reload_conf();
```

## Materialized View Patterns

### REFRESH CONCURRENTLY Requirement

When creating materialized views that will use `REFRESH MATERIALIZED VIEW CONCURRENTLY`:

```sql
-- REQUIRED: Use UNIQUE index, not regular index
CREATE UNIQUE INDEX idx_mv_name ON schema.mv_name(primary_key_column);

-- WRONG: Regular index won't support CONCURRENTLY
CREATE INDEX idx_mv_name ON schema.mv_name(primary_key_column);
```

Without a UNIQUE index, `REFRESH MATERIALIZED VIEW CONCURRENTLY` will fail with:
> ERROR: cannot refresh materialized view concurrently without a unique index

**Source:** Sprint 074 Copilot review - `003_actor_normalization.py`

## Query Analysis

```sql
EXPLAIN (ANALYZE, BUFFERS, FORMAT TEXT) SELECT ...;
```

**Red flags in plans:**

- `Seq Scan` on large tables (missing index)
- `Nested Loop` with high row estimates (consider hash/merge join)
- `Sort` without index (add index for ORDER BY)
- High `Buffers: shared read` (cold cache or missing index)

## Schema Cleanup Conventions

When performing database schema cleanup:

### Table Naming

- Remove `ref_` prefix from reference tables (use `audience_categories` not `ref_audience_categories`)
- Use plural forms for table prefixes (use `exploits_biases` not `exploit_biases`)
- Maintain consistency: if `biases` table exists, related tables use `biases_*` prefix

### Data Quality

- Drop columns with 100% NULL values (no data loss)
- Drop empty tables (0 rows) when unreferenced
- Drop entire schemas when all tables are empty/unused

### Process

- Audit NULL percentages before dropping columns
- Check FK references before dropping tables
- Use CASCADE when dropping schemas with dependent objects

## Connection Pool Exhaustion

When seeing `FATAL: sorry, too many clients already`:

1. Kill and restart the uvicorn backend process
2. Wait 5-10 seconds for idle connections to close
3. Verify with `curl http://127.0.0.1:8000/health`

Common causes:

- Many Playwright test runs without cleanup
- Leaked connections from failed requests
- Hot reload creating new connection pools

**Source:** Sprint 058 - All API calls blocked until backend restart

## Connection Patterns (WSL2)

**Use Python drivers, not psql** (psql.exe from WSL2 has 15s+ latency):

```python
# Async (preferred)
import asyncpg
conn = await asyncpg.connect(dsn)

# Sync
import psycopg
conn = psycopg.connect(conninfo)
```

## Alembic Migrations

Three separate configs:

- `alembic.ini` → `stpm` schema
- `alembic_sdlc.ini` → `sdlc` schema
- `alembic_research.ini` → `research` schema

```bash
alembic -c alembic_sdlc.ini upgrade head
```

---

## pgvector (Vector Similarity Search)

Vector similarity search for AI/ML applications using the pgvector extension.

### Setup

```sql
-- Install extension
CREATE EXTENSION IF NOT EXISTS vector;

-- Create vector column (OpenAI ada-002 dimension)
CREATE TABLE documents (
    id SERIAL PRIMARY KEY,
    content TEXT NOT NULL,
    embedding vector(1536)
);

-- Or add to existing table
ALTER TABLE documents ADD COLUMN embedding vector(1536);
```

### Indexing

**HNSW Index (Recommended for production):**

```sql
-- Cosine distance (normalized vectors)
CREATE INDEX idx_docs_embedding ON documents
USING hnsw (embedding vector_cosine_ops)
WITH (m = 16, ef_construction = 64);

-- L2 distance
CREATE INDEX idx_docs_embedding_l2 ON documents
USING hnsw (embedding vector_l2_ops);
```

**IVFFlat Index (Faster builds, less accurate):**

```sql
CREATE INDEX idx_docs_ivf ON documents
USING ivfflat (embedding vector_cosine_ops)
WITH (lists = 100);
```

### Similarity Queries

```sql
-- Cosine similarity (use with normalized vectors)
SELECT id, content, 1 - (embedding <=> $query_embedding) AS similarity
FROM documents
ORDER BY embedding <=> $query_embedding
LIMIT 10;

-- L2 distance
SELECT id, content, embedding <-> $query_embedding AS distance
FROM documents
ORDER BY embedding <-> $query_embedding
LIMIT 10;

-- With filters
SELECT id, content
FROM documents
WHERE category = 'technical'
ORDER BY embedding <=> $query_embedding
LIMIT 10;
```

### Performance Tuning

```sql
-- Increase work_mem for vector operations
SET work_mem = '256MB';

-- For HNSW: set ef_search (higher = more accurate, slower)
SET hnsw.ef_search = 100;

-- For IVFFlat: set probes (higher = more accurate, slower)
SET ivfflat.probes = 10;
```

### pgvector Checklist

- [ ] Vectors are normalized (for cosine distance)
- [ ] HNSW index created for production
- [ ] Appropriate index parameters set
- [ ] work_mem tuned for vector size
- [ ] Filtered queries have composite indexes

---

## Execution Plan Analysis (EXPLAIN)

Deep analysis of query execution plans to identify optimization opportunities.

### EXPLAIN Variants

```sql
-- Basic plan
EXPLAIN SELECT ...;

-- With actual execution (RECOMMENDED)
EXPLAIN ANALYZE SELECT ...;

-- Full details
EXPLAIN (ANALYZE, BUFFERS, VERBOSE, FORMAT TEXT) SELECT ...;

-- Safe DML analysis (wrap in transaction)
BEGIN;
EXPLAIN ANALYZE DELETE FROM orders WHERE status = 'old';
ROLLBACK;  -- Don't actually delete!
```

### Scan Operators

| Operator | Description | When Used | Performance |
|----------|-------------|-----------|-------------|
| Seq Scan | Full table scan | No useful index | O(N) |
| Index Scan | Index lookup + heap fetch | Indexed filter, low selectivity | O(log N + K) |
| Index Only Scan | Index lookup only | All columns in index | O(log N + K) |
| Bitmap Index Scan | Build bitmap from index | Multiple index conditions | Variable |
| Bitmap Heap Scan | Fetch rows from bitmap | After bitmap index scan | O(K) |

### Join Operators

| Operator | Description | When Optimal |
|----------|-------------|--------------|
| Nested Loop | For each outer, scan inner | Small outer, indexed inner |
| Hash Join | Build hash table, probe | Equality joins, fits memory |
| Merge Join | Merge sorted inputs | Pre-sorted data, range joins |

### Red Flags in Plans

| Red Flag | Problem | Solution |
|----------|---------|----------|
| `Seq Scan` on large table | Missing index | Add appropriate index |
| `Nested Loop` with high rows | Expensive repeated scans | Consider hash/merge join |
| `Sort` without index | In-memory sorting | Add index for ORDER BY |
| High `Buffers: shared read` | Cold cache or missing index | Add index, increase shared_buffers |
| Estimated ≠ Actual rows | Stale statistics | Run ANALYZE |

### Cost Analysis

- **Startup cost**: Time before first row returned (important for LIMIT)
- **Total cost**: Time to return all rows
- **Rows**: Estimated row count (compare to actual with ANALYZE)
- **Width**: Bytes per row

### Cardinality Estimation Issues

| Ratio (Est:Actual) | Status | Likely Cause |
|--------------------|--------|--------------|
| 0.8-1.2 | Good | Accurate statistics |
| 0.1-0.8 or 1.2-10 | Warning | May need ANALYZE |
| < 0.1 or > 10 | Bad | Stale stats, correlation, complex predicate |

Fix: `ANALYZE table_name;` or extended statistics for correlated columns.

---

## Concurrency Control & Locking

Understanding MVCC, isolation levels, and lock management.

### Isolation Levels

| Phenomenon | Read Uncommitted | Read Committed | Repeatable Read | Serializable |
|------------|------------------|----------------|-----------------|--------------|
| Dirty Read | Possible | **Prevented** | Prevented | Prevented |
| Non-repeatable Read | Possible | Possible | **Prevented** | Prevented |
| Phantom Read | Possible | Possible | Prevented* | **Prevented** |
| Write Skew | Possible | Possible | Possible | **Prevented** |

*PostgreSQL prevents phantoms at Repeatable Read via snapshot isolation.

**Default:** Read Committed. Use Serializable only when needed (performance cost).

### MVCC Visibility Rules

```
Row X versions:
┌─────────────┬─────────────┬─────────────┐
│ Version 3   │ Version 2   │ Version 1   │
│ xmin: 103   │ xmin: 101   │ xmin: 100   │
│ xmax: ∞     │ xmax: 103   │ xmax: 101   │
│ data: 'new' │ data: 'mid' │ data: 'old' │
└─────────────┴─────────────┴─────────────┘
```

| Condition | Visible? | Reason |
|-----------|----------|--------|
| xmin < snapshot_min | Yes | Committed before snapshot |
| xmin >= snapshot_max | No | Started after snapshot |
| xmin in active_txns | No | Still in progress |
| xmax set & committed | No | Already deleted |

### Lock Compatibility Matrix

|   | S | X | IS | IX | SIX |
|---|---|---|----|----|-----|
| S | ✓ | ✗ | ✓ | ✗ | ✗ |
| X | ✗ | ✗ | ✗ | ✗ | ✗ |
| IS| ✓ | ✗ | ✓ | ✓ | ✓ |
| IX| ✗ | ✗ | ✓ | ✓ | ✗ |
|SIX| ✗ | ✗ | ✓ | ✗ | ✗ |

### Deadlock Detection

```sql
-- Check for blocking queries
SELECT blocked_locks.pid AS blocked_pid,
       blocked_activity.usename AS blocked_user,
       blocking_locks.pid AS blocking_pid,
       blocking_activity.usename AS blocking_user,
       blocked_activity.query AS blocked_statement
FROM pg_catalog.pg_locks blocked_locks
JOIN pg_catalog.pg_stat_activity blocked_activity ON blocked_activity.pid = blocked_locks.pid
JOIN pg_catalog.pg_locks blocking_locks ON blocking_locks.locktype = blocked_locks.locktype
    AND blocking_locks.database IS NOT DISTINCT FROM blocked_locks.database
    AND blocking_locks.relation IS NOT DISTINCT FROM blocked_locks.relation
    AND blocking_locks.pid != blocked_locks.pid
JOIN pg_catalog.pg_stat_activity blocking_activity ON blocking_activity.pid = blocking_locks.pid
WHERE NOT blocked_locks.granted;
```

### Concurrency Best Practices

| Practice | Reason |
|----------|--------|
| Keep transactions short | Reduce lock hold time |
| Consistent lock ordering | Prevent deadlocks |
| Use appropriate isolation | Don't over-isolate |
| Add indexes on FK columns | Reduce lock escalation |
| Monitor for deadlocks | `log_lock_waits = on` |

---

## Recovery & Durability (WAL)

Write-Ahead Logging, checkpoints, and crash recovery mechanisms.

### WAL Protocol

```
Rule: Log BEFORE data modification

Timeline:
1. Begin Transaction
2. Write UNDO/REDO info to WAL buffer
3. Modify data pages in buffer pool
4. COMMIT: fsync WAL to disk
5. Return success to client
6. (Later) Flush dirty data pages to disk

Crash at any point:
- Before step 4: Transaction not committed, ignored
- After step 4: Recovery will redo transaction
```

### Checkpoint Configuration

| Parameter | Description | Trade-off |
|-----------|-------------|-----------|
| `checkpoint_timeout` | Max time between checkpoints | Frequent = faster recovery, more I/O |
| `checkpoint_completion_target` | Spread checkpoint I/O | 0.9 = spread over 90% of interval |
| `max_wal_size` | Trigger checkpoint if exceeded | Larger = fewer checkpoints |

### ARIES Recovery Algorithm

```
1. ANALYSIS PHASE
   ├── Scan log from last checkpoint
   ├── Build dirty page table
   └── Build active transaction table

2. REDO PHASE
   ├── Start from oldest dirty page LSN
   ├── Redo ALL logged actions
   └── Bring database to crash state

3. UNDO PHASE
   ├── Scan backward from end of log
   ├── Undo uncommitted transactions
   └── Write CLRs (Compensation Log Records)
```

### Key Recovery Metrics

| Metric | Healthy | Warning | Critical |
|--------|---------|---------|----------|
| WAL write latency | < 1ms | > 5ms | > 20ms |
| Checkpoint duration | < 30s | > 2min | > 5min |
| Recovery time (estimate) | < 5min | > 15min | > 1hr |
| WAL archive lag | 0 | > 5 files | > 20 files |

### Diagnostic Queries

```sql
-- Check WAL location
SELECT pg_current_wal_lsn(), pg_current_wal_insert_lsn();

-- Check checkpoint status
SELECT checkpoint_lsn, redo_lsn FROM pg_control_checkpoint();

-- Archive status
SELECT * FROM pg_stat_archiver;
```

---

## Partitioning

Table partitioning strategies for large tables.

### Partitioning Methods

**Range Partitioning (time-series, sequential):**

```sql
CREATE TABLE events (
    id BIGINT,
    created_at TIMESTAMPTZ,
    data JSONB
) PARTITION BY RANGE (created_at);

CREATE TABLE events_2024_01 PARTITION OF events
    FOR VALUES FROM ('2024-01-01') TO ('2024-02-01');
CREATE TABLE events_2024_02 PARTITION OF events
    FOR VALUES FROM ('2024-02-01') TO ('2024-03-01');
```

**Hash Partitioning (even distribution):**

```sql
CREATE TABLE users (
    id BIGINT,
    email TEXT
) PARTITION BY HASH (id);

CREATE TABLE users_0 PARTITION OF users FOR VALUES WITH (MODULUS 4, REMAINDER 0);
CREATE TABLE users_1 PARTITION OF users FOR VALUES WITH (MODULUS 4, REMAINDER 1);
-- ...
```

**List Partitioning (categorical):**

```sql
CREATE TABLE orders (
    id BIGINT,
    region TEXT,
    total NUMERIC
) PARTITION BY LIST (region);

CREATE TABLE orders_us PARTITION OF orders FOR VALUES IN ('us-east', 'us-west');
CREATE TABLE orders_eu PARTITION OF orders FOR VALUES IN ('eu-west', 'eu-central');
```

### Partition Pruning

Ensure queries include partition key to enable pruning:

```sql
-- GOOD: Partition pruning enabled
SELECT * FROM events WHERE created_at >= '2024-01-15' AND created_at < '2024-01-16';

-- BAD: Scans all partitions
SELECT * FROM events WHERE data->>'type' = 'click';
```

### Partitioning Best Practices

| Practice | Reason |
|----------|--------|
| Include partition key in queries | Enable partition pruning |
| Keep partition count reasonable | < 1000 partitions |
| Automate partition creation | Prevent INSERT failures |
| Use `DETACH CONCURRENTLY` for drops | Non-blocking |

---

## Normalization (1NF-BCNF)

Formal database normalization analysis.

### Normal Form Definitions

| Normal Form | Definition | Violation Detection |
|-------------|------------|---------------------|
| **1NF** | Atomic values, no repeating groups | Multi-valued attributes, nested structures |
| **2NF** | 1NF + no partial dependencies | Non-key attributes depend on part of composite key |
| **3NF** | 2NF + no transitive dependencies | A → B → C chains where B is not a key |
| **BCNF** | Every determinant is a candidate key | X → Y where X is not a superkey |

### Normalization Audit Process

1. **List All Relations** with attributes and candidate keys
2. **Compute Functional Dependencies** F and canonical cover G
3. **1NF Check**: Atomic values, no repeating groups
4. **2NF Check**: No partial dependencies on composite keys
5. **3NF Check**: No transitive dependencies
6. **BCNF Check**: Every determinant is a candidate key
7. **Prove Lossless Join** for decompositions
8. **Check Dependency Preservation**

### When to Denormalize

| Pattern | When to Use | Trade-off |
|---------|-------------|-----------|
| Redundant columns | High-read, low-write workloads | Storage vs query speed |
| Materialized views | Complex aggregations | Staleness vs performance |
| Pre-joined tables | Frequent multi-table queries | Update anomalies vs joins |

---

## Related Skills

| Skill | Relationship |
|-------|--------------|
| alembic-migration | Schema changes via migrations |
| sqlalchemy-orm | Python ORM layer for PostgreSQL |
| pydantic-models | Request/response DTOs for API |
| fastapi | API endpoints using DB connections |

**Family:** database (see [family_registry.md](../_shared/family_registry.md))

## Constraints

See: [constraints.md](../_shared/constraints.md)

Required: APPROVAL_REQUIRED

## Example Session

```
User: How do I add a new table for events in PostgreSQL 18?

Claude: [Uses postgresql skill] Recommends Alembic migration, schema in dedicated schema (e.g. events), uses URL factory for connection; references alembic-migration skill for safe upgrade/downgrade.
```

---

*Portions based on [Supabase Agent Skills](https://github.com/supabase/agent-skills) (MIT License)*
