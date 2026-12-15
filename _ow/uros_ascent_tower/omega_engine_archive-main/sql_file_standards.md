--- yaml
title: sql_file_standards
file_name: sql_file_standards.md
file_location: ~/anomalon/anomalon_kernel/.rules/
status: Crystallized
invariance_level: Tier 0
logic_system: Subobject Classifier (Ω)
substrate: PostgreSQL / SQLAlchemy 2.0
schema_version: "S=142"
uros_mapping:
  - section: "SQL Locality"
    uros: UROS-2
    role: "Territory / Presheaf Event Store"
  - section: "Repository Pattern"
    uros: UROS-4
    role: "Omphalos / Lambda Kernel Interface"
  - section: "Connection Service"
    uros: UROS-1
    role: "Physical Resource Management"
---

# SQL & Persistence File Standards — Anomalon Kernel

> **Status:** Crystallized | **Invariance Level:** Tier 0 | **Schema:** S=142
>
> Defines every constraint for SQL, database access, and persistence
> in `anomalon_kernel/`. The cardinal rule: **SQL is quarantined** in
> `infrastructure/persistence/`. No other layer touches raw queries.

```jsonl
{"header": "sql_file_standards", "diamond_hardness": 10, "tier": "T0", "verification": "Code Review + ruff import checks", "schema_version": "S=142", "sections": 10}
```

---

## Table of Contents

| § | Section | Enforcement | Diamond Hardness |
|---|---------|-------------|------------------|
| 1 | Sovereign Header for SQL Contexts | ThermodynamicError | 10 |
| 2 | The Law of SQL Locality | Code Review | 10 |
| 3 | The DBContext Pattern | Code Review | 10 |
| 4 | The Repository Pattern | Code Review + @override | 10 |
| 5 | Connection Service Protocol | Code Review | 10 |
| 6 | URI Construction | Code Review | 10 |
| 7 | SQLAlchemy 2.0 ORM Standards | Code Review + mypy | 9 |
| 8 | Migration Standards (Alembic) | Code Review | 9 |
| 9 | Query Safety & Parameterization | Code Review | 10 |
| 10 | Testing Persistence | pytest + fixtures | 9 |

---

## 1. Sovereign Header for SQL Contexts

```jsonl
{"header": "sql_sovereign_header", "diamond_hardness": 10, "tier": "T0", "enforcement": "ThermodynamicError", "rule_ref": "RULE 002"}
```

All Python files containing SQL logic must include the Sovereign Header
(see `python_file_standards.md` §1). Additionally, the header must declare:

- `substrate: PostgreSQL` (or `SQLAlchemy 2.0`)
- `invariance_level:` matching the UROS tier of the data being accessed

```python
"""
--- yaml
title: postgres_metadata_repo
file_name: postgres_metadata_repo.py
file_location: ~/anomalon/anomalon_kernel/infrastructure/persistence/
status: Crystallized
invariance_level: Tier 2
logic_system: Presheaf (E: C^op → Set)
substrate: PostgreSQL / SQLAlchemy 2.0
---
"""
```

---

## 2. The Law of SQL Locality [DB-ISOLATION]

```jsonl
{"header": "sql_locality", "diamond_hardness": 10, "tier": "T0", "enforcement": "Code Review + import linting", "ban": ["SQL outside infrastructure/persistence/", "text() in domain/", "raw strings in application/"]}
```

**The Cardinal Rule:** Raw SQL strings, SQLAlchemy `text()` blocks, or
complex query expressions are **strictly forbidden** outside of the
`infrastructure/persistence/` layer.

| Layer | SQL Allowed? | What It May Do |
|-------|-------------|----------------|
| `domain/` | **NO** | Define Protocols (Repository interfaces) |
| `application/` | **NO** | Call Repository methods, never see SQL |
| `infrastructure/persistence/` | **YES** | Implement Repositories, hold all queries |
| `engines/` | **NO** | Receive domain objects from Repositories |
| `agents_mcp/` | **NO** | Call application services, never SQL directly |

**No SQL string may ever be passed as an argument across layer boundaries.**

---

## 3. The DBContext Pattern

```jsonl
{"header": "db_context_pattern", "diamond_hardness": 10, "tier": "T0", "enforcement": "Code Review", "pattern": "PostgresContext as single source of truth for all raw SQL"}
```

### 3.1 Single Source of Truth

Create a `PostgresContext` (or equivalent) class that stores **all raw SQL**
as `Final` class-level constants or static methods.

```python
from typing import Final
from sqlalchemy import text

class PostgresContext:
    """Single source of truth for all raw SQL in the persistence layer."""

    FIND_CANDIDATE_BY_ID: Final = text("""
        SELECT lambda_id, current_status, touch_count, file_path
        FROM abstraction_candidates
        WHERE lambda_id = :lambda_id
    """)

    INSERT_TRUTH_ASSIGNMENT: Final = text("""
        INSERT INTO truth_assignments (lambda_id, truth_value, assigned_at)
        VALUES (:lambda_id, :truth_value, :assigned_at)
    """)
```

### 3.2 Goals

- If a query needs to change, it is changed in **exactly one place**.
- Queries are discoverable via grep/search on the context class.
- No query is hidden inside a Repository method body as an inline string.

### 3.3 Naming Convention

| Prefix | Operation | Example |
|--------|-----------|---------|
| `FIND_` | SELECT (single row) | `FIND_CANDIDATE_BY_ID` |
| `LIST_` | SELECT (multiple rows) | `LIST_MATURE_CANDIDATES` |
| `INSERT_` | INSERT | `INSERT_TRUTH_ASSIGNMENT` |
| `UPDATE_` | UPDATE | `UPDATE_CANDIDATE_STATUS` |
| `DELETE_` | DELETE | `DELETE_ORPHAN_BLOBS` |
| `COUNT_` | SELECT COUNT | `COUNT_ACTIVE_WORKFLOWS` |
| `EXISTS_` | SELECT EXISTS | `EXISTS_LAMBDA_BY_ID` |

---

## 4. The Repository Pattern [DB-ISOLATION]

```jsonl
{"header": "repository_pattern", "diamond_hardness": 10, "tier": "T0", "enforcement": "Code Review + @override", "pattern": "Protocol interface in domain, implementation in infrastructure"}
```

### 4.1 Interface in Domain

```python
# domain/metadata/interfaces.py
from typing import Protocol

class IWorkflowMetadataRepository(Protocol):
    def find_by_id(self, workflow_id: str) -> WorkflowInstance | None: ...
    def list_active(self) -> list[WorkflowInstance]: ...
    def save(self, instance: WorkflowInstance) -> None: ...
```

### 4.2 Implementation in Infrastructure

```python
# infrastructure/persistence/postgres_metadata_repo.py
from typing import override

class PostgresMetadataRepository:
    def __init__(
        self,
        connection: IConnectionService,
        context: PostgresContext,
        logger: ILogger,
    ) -> None:
        self._connection = connection
        self._context = context
        self._logger = logger

    @override
    def find_by_id(self, workflow_id: str) -> WorkflowInstance | None:
        # Uses self._context.FIND_WORKFLOW_BY_ID
        ...
```

### 4.3 Constraints

- Every Repository method must be decorated with `@override`.
- Return types must be **Domain Entities or Value Objects** — never raw
  database rows or SQLAlchemy `Row` objects.
- The Repository implementation must inject both `PostgresContext` and
  `IConnectionService`.

---

## 5. Connection Service Protocol

```jsonl
{"header": "connection_service", "diamond_hardness": 10, "tier": "T0", "enforcement": "Code Review", "pattern": "Protocol-based connection lifecycle"}
```

All database connections must be managed through a `ConnectionService` protocol.

```python
class IConnectionService(Protocol):
    def get_engine(self) -> Engine: ...
    def get_session(self) -> Session: ...
    def dispose(self) -> None: ...
```

**Lifecycle Rules:**

- Connections are created in the **Composition Root** (`main.py`).
- Sessions are scoped to the unit of work (request, task, or command).
- `dispose()` must be called in the `finally` block of the application entry point.

---

## 6. URI Construction [DB-URI]

```jsonl
{"header": "uri_construction", "diamond_hardness": 10, "tier": "T0", "enforcement": "Code Review", "ban": ["f-string URIs", "manual string concatenation"]}
```

### 6.1 No Manual F-Strings

Constructing database URIs via f-strings is **strictly forbidden**.

```python
# FORBIDDEN
uri = f"postgresql://{user}:{password}@{host}:{port}/{db}"

# MANDATORY
from sqlalchemy.engine import URL

uri = URL.create(
    drivername="postgresql+psycopg",
    username=config.db_user,
    password=config.db_password,
    host=config.db_host,
    port=config.db_port,
    database=config.db_name,
)
```

### 6.2 Isolation

URI construction must reside inside the Infrastructure layer's
`ConnectionService` or a Config factory. No other layer should know
what a "connection string" looks like.

---

## 7. SQLAlchemy 2.0 ORM Standards

```jsonl
{"header": "sqlalchemy_orm", "diamond_hardness": 9, "tier": "T0", "enforcement": "Code Review + mypy", "version": "2.0+"}
```

### 7.1 Mapped[] Syntax

Use SQLAlchemy 2.0's `Mapped[]` type annotations, not legacy `Column()`.

```python
from sqlalchemy.orm import Mapped, mapped_column, DeclarativeBase

class Base(DeclarativeBase):
    pass

class CandidateModel(Base):
    __tablename__ = "abstraction_candidates"

    lambda_id: Mapped[str] = mapped_column(primary_key=True)
    current_status: Mapped[str] = mapped_column(default="goo")
    touch_count: Mapped[int] = mapped_column(default=0)
    file_path: Mapped[str | None] = mapped_column(default=None)
```

### 7.2 Relationship Patterns

- Use `relationship()` with explicit `back_populates`.
- Lazy loading is forbidden for any query that crosses a service boundary.
  Use `selectinload()` or `joinedload()` explicitly.

### 7.3 Session Patterns

- Use `with Session(engine) as session:` context manager.
- Never hold a session across an `await` boundary without explicit handling.
- `session.commit()` only at the boundary of the unit of work, never inside
  a Repository method.

---

## 8. Migration Standards (Alembic)

```jsonl
{"header": "alembic_migrations", "diamond_hardness": 9, "tier": "T0", "enforcement": "Code Review", "tool": "Alembic"}
```

### 8.1 Naming Convention

Migration files: `{revision}_{slug}.py` where slug is `snake_case`
describing the change (e.g., `add_truth_value_column`).

### 8.2 Safe Upgrade/Downgrade

Every migration **must** have both `upgrade()` and `downgrade()` functions.
The downgrade must be tested.

### 8.3 No Data Migrations in Schema Files

Schema changes (DDL) and data migrations (DML) must be in **separate**
migration files. Never mix `ALTER TABLE` with `UPDATE ... SET`.

### 8.4 Sovereign Header

Migration files must include a Sovereign Header with:
- `status: Crystallized` (migrations are immutable once applied)
- `invariance_level: Tier 2` (Territory — append-only events)

---

## 9. Query Safety & Parameterization

```jsonl
{"header": "query_safety", "diamond_hardness": 10, "tier": "T0", "enforcement": "Code Review", "ban": ["string interpolation in queries", "unparameterized user input"]}
```

### 9.1 Always Parameterize

**No string interpolation** in SQL queries. Use SQLAlchemy `text()` with
named parameters (`:param_name`).

```python
# FORBIDDEN
query = text(f"SELECT * FROM users WHERE name = '{name}'")

# MANDATORY
query = text("SELECT * FROM users WHERE name = :name")
result = session.execute(query, {"name": name})
```

### 9.2 Input Validation

All parameters must be validated by Pydantic models or domain Value Objects
**before** reaching the Repository layer.

### 9.3 LIMIT / OFFSET

All `LIST_` queries must include a `LIMIT` clause. Unbounded `SELECT *`
is forbidden in production queries.

---

## 10. Testing Persistence

```jsonl
{"header": "testing_persistence", "diamond_hardness": 9, "tier": "T0", "enforcement": "pytest + fixtures", "pattern": "in-memory or test-container isolation"}
```

### 10.1 Test Isolation

Each test must run against an isolated database state. Use one of:

- **In-memory SQLite** for unit tests (when PostgreSQL-specific features
  are not needed).
- **Test containers** (`testcontainers-python`) for integration tests
  requiring real PostgreSQL.
- **Transaction rollback** fixtures that roll back after each test.

### 10.2 Factory Fixtures

Use factory fixtures to create test data, not raw SQL inserts:

```python
@pytest.fixture
def mature_candidate(session: Session) -> AbstractionCandidate:
    candidate = CandidateFactory.create(status="mature", touch_count=50)
    session.add(candidate)
    session.flush()
    return candidate
```

### 10.3 Repository Tests Must Return Domain Objects

Assert on domain objects, not raw rows:

```python
def test_find_candidate_returns_domain_object(repo, mature_candidate):
    result = repo.find_by_id(mature_candidate.lambda_id)
    assert isinstance(result, AbstractionCandidate)
    assert result.current_status == "mature"
```

---

## Appendix: Quick Reference Card

```jsonl
{"header": "sql_quick_reference", "diamond_hardness": 10, "tier": "T0", "bans": ["SQL outside infrastructure/", "f-string URIs", "unparameterized queries", "Row objects crossing layer boundaries", "unbounded SELECT", "print() in persistence"]}
```

| What | Rule | Section |
|------|------|---------|
| SQL only in `infrastructure/persistence/` | [DB-ISOLATION] | §2 |
| All queries in `PostgresContext` as `Final` | [DB-ISOLATION] | §3 |
| Repository returns Domain objects only | [DB-ISOLATION] | §4 |
| `@override` on every Repository method | [DB-ISOLATION] | §4 |
| `URL.create()` for URIs, no f-strings | [DB-URI] | §6 |
| `Mapped[]` syntax (SQLAlchemy 2.0) | [DB] | §7 |
| Both `upgrade()` and `downgrade()` in migrations | Alembic | §8 |
| Named parameters (`:param`), never interpolation | [DB-ISOLATION] | §9 |
| `LIMIT` on all `LIST_` queries | Safety | §9 |
| Test on domain objects, not rows | Testing | §10 |

---

> **End of SQL & Persistence File Standards**
>
> The Infrastructure layer is the only place SQL may live.
> Everything else communicates through Repository protocols
> returning Domain objects.
>
> _Anomalon Kernel — S=142_
