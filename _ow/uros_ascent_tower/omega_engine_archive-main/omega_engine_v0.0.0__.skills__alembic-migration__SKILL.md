---
name: alembic-migration
description: Create Alembic database migrations with safe upgrade/downgrade patterns. Use when adding columns, creating tables, or modifying database schema.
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

# Alembic Migration Generator

Generate safe Alembic database migrations with proper upgrade/downgrade patterns, data migrations, and best practices.

## When to Activate

Trigger phrases:

- "Add a column"
- "Create migration"
- "Add database migration"
- "Modify schema"
- "Create alembic migration"

## Core Patterns

### Pattern 1: Add Column

```python
"""Add email_verified column to users.

Revision ID: abc123
Revises: previous123
Create Date: 2024-01-15 10:30:00.000000
"""
from alembic import op
import sqlalchemy as sa

# revision identifiers
revision = "abc123"
down_revision = "previous123"
branch_labels = None
depends_on = None


def upgrade() -> None:
    """Add email_verified column with default False."""
    op.add_column(
        "users",
        sa.Column(
            "email_verified",
            sa.Boolean(),
            nullable=False,
            server_default=sa.text("false")
        ),
        schema="app"
    )

    # Add index for filtering
    op.create_index(
        "ix_users_email_verified",
        "users",
        ["email_verified"],
        schema="app"
    )


def downgrade() -> None:
    """Remove email_verified column."""
    op.drop_index("ix_users_email_verified", table_name="users", schema="app")
    op.drop_column("users", "email_verified", schema="app")
```

### Pattern 2: Create Table

```python
"""Create orders table.

Revision ID: def456
Revises: abc123
Create Date: 2024-01-16 14:00:00.000000
"""
from alembic import op
import sqlalchemy as sa
from sqlalchemy.dialects import postgresql

revision = "def456"
down_revision = "abc123"
branch_labels = None
depends_on = None


def upgrade() -> None:
    """Create orders table with indexes and constraints."""
    op.create_table(
        "orders",
        sa.Column("id", sa.Integer(), primary_key=True),
        sa.Column("user_id", sa.Integer(), sa.ForeignKey("app.users.id"), nullable=False),
        sa.Column("order_number", sa.String(20), nullable=False),
        sa.Column("status", sa.String(20), nullable=False, server_default="pending"),
        sa.Column("total", sa.Numeric(10, 2), nullable=False),
        sa.Column("notes", sa.Text(), nullable=True),
        sa.Column(
            "created_at",
            sa.DateTime(timezone=True),
            nullable=False,
            server_default=sa.func.now()
        ),
        sa.Column(
            "updated_at",
            sa.DateTime(timezone=True),
            nullable=True,
            onupdate=sa.func.now()
        ),
        # Constraints
        sa.CheckConstraint("total >= 0", name="ck_orders_positive_total"),
        sa.UniqueConstraint("user_id", "order_number", name="uq_orders_user_order"),
        schema="app"
    )

    # Indexes
    op.create_index("ix_orders_user_id", "orders", ["user_id"], schema="app")
    op.create_index("ix_orders_status", "orders", ["status"], schema="app")
    op.create_index(
        "ix_orders_user_status",
        "orders",
        ["user_id", "status"],
        schema="app"
    )


def downgrade() -> None:
    """Drop orders table."""
    op.drop_table("orders", schema="app")
```

### Pattern 3: Alter Column (Safe)

```python
"""Change username from 50 to 100 characters.

Revision ID: ghi789
Revises: def456
Create Date: 2024-01-17 09:00:00.000000
"""
from alembic import op
import sqlalchemy as sa

revision = "ghi789"
down_revision = "def456"
branch_labels = None
depends_on = None


def upgrade() -> None:
    """Increase username column length."""
    # Safe: increasing length, no data loss
    op.alter_column(
        "users",
        "username",
        existing_type=sa.String(50),
        type_=sa.String(100),
        existing_nullable=False,
        schema="app"
    )


def downgrade() -> None:
    """Decrease username column length.

    WARNING: This may truncate data if usernames > 50 chars exist.
    """
    # First check for data that would be truncated
    conn = op.get_bind()
    result = conn.execute(
        sa.text("SELECT COUNT(*) FROM app.users WHERE LENGTH(username) > 50")
    )
    count = result.scalar()

    if count > 0:
        raise Exception(
            f"Cannot downgrade: {count} users have usernames > 50 characters"
        )

    op.alter_column(
        "users",
        "username",
        existing_type=sa.String(100),
        type_=sa.String(50),
        existing_nullable=False,
        schema="app"
    )
```

### Pattern 4: Data Migration

```python
"""Migrate user roles to new permission system.

Revision ID: jkl012
Revises: ghi789
Create Date: 2024-01-18 11:00:00.000000
"""
from alembic import op
import sqlalchemy as sa
from sqlalchemy.orm import Session

revision = "jkl012"
down_revision = "ghi789"
branch_labels = None
depends_on = None


def upgrade() -> None:
    """Migrate role data to permissions."""
    # Create new table
    op.create_table(
        "user_permissions",
        sa.Column("id", sa.Integer(), primary_key=True),
        sa.Column("user_id", sa.Integer(), sa.ForeignKey("app.users.id")),
        sa.Column("permission", sa.String(50), nullable=False),
        sa.Column("granted_at", sa.DateTime(timezone=True), server_default=sa.func.now()),
        schema="app"
    )

    # Migrate data using raw SQL for performance
    conn = op.get_bind()

    # Map old roles to new permissions
    role_permission_map = {
        "admin": ["users.read", "users.write", "users.delete", "admin.access"],
        "editor": ["users.read", "users.write"],
        "viewer": ["users.read"],
    }

    # Batch insert permissions based on existing roles
    for role, permissions in role_permission_map.items():
        for permission in permissions:
            conn.execute(sa.text("""
                INSERT INTO app.user_permissions (user_id, permission)
                SELECT id, :permission FROM app.users WHERE role = :role
            """), {"role": role, "permission": permission})

    # Drop old column after migration
    op.drop_column("users", "role", schema="app")


def downgrade() -> None:
    """Restore role column from permissions."""
    # Add role column back
    op.add_column(
        "users",
        sa.Column("role", sa.String(20), nullable=True),
        schema="app"
    )

    conn = op.get_bind()

    # Restore roles from permissions (best effort)
    conn.execute(sa.text("""
        UPDATE app.users u SET role = 'admin'
        WHERE EXISTS (
            SELECT 1 FROM app.user_permissions p
            WHERE p.user_id = u.id AND p.permission = 'admin.access'
        )
    """))

    conn.execute(sa.text("""
        UPDATE app.users u SET role = 'editor'
        WHERE role IS NULL AND EXISTS (
            SELECT 1 FROM app.user_permissions p
            WHERE p.user_id = u.id AND p.permission = 'users.write'
        )
    """))

    conn.execute(sa.text("""
        UPDATE app.users u SET role = 'viewer'
        WHERE role IS NULL
    """))

    # Make column required
    op.alter_column(
        "users", "role",
        existing_type=sa.String(20),
        nullable=False,
        schema="app"
    )

    # Drop permissions table
    op.drop_table("user_permissions", schema="app")
```

### Pattern 5: Add Foreign Key Safely

```python
"""Add organization_id to users with safe backfill.

Revision ID: mno345
Revises: jkl012
Create Date: 2024-01-19 15:00:00.000000
"""
from alembic import op
import sqlalchemy as sa

revision = "mno345"
down_revision = "jkl012"
branch_labels = None
depends_on = None


def upgrade() -> None:
    """Add organization_id as nullable first, backfill, then make required."""
    # Step 1: Add nullable column
    op.add_column(
        "users",
        sa.Column("organization_id", sa.Integer(), nullable=True),
        schema="app"
    )

    # Step 2: Backfill with default organization
    conn = op.get_bind()

    # Create default org if not exists
    result = conn.execute(sa.text(
        "INSERT INTO app.organizations (name) VALUES ('Default') "
        "ON CONFLICT (name) DO UPDATE SET name = 'Default' RETURNING id"
    ))
    default_org_id = result.scalar()

    # Assign all users to default org
    conn.execute(sa.text(
        "UPDATE app.users SET organization_id = :org_id WHERE organization_id IS NULL"
    ), {"org_id": default_org_id})

    # Step 3: Make column required
    op.alter_column(
        "users", "organization_id",
        existing_type=sa.Integer(),
        nullable=False,
        schema="app"
    )

    # Step 4: Add foreign key constraint
    op.create_foreign_key(
        "fk_users_organization",
        "users", "organizations",
        ["organization_id"], ["id"],
        source_schema="app",
        referent_schema="app"
    )

    # Step 5: Add index
    op.create_index(
        "ix_users_organization_id",
        "users", ["organization_id"],
        schema="app"
    )


def downgrade() -> None:
    """Remove organization_id from users."""
    op.drop_index("ix_users_organization_id", table_name="users", schema="app")
    op.drop_constraint("fk_users_organization", "users", schema="app", type_="foreignkey")
    op.drop_column("users", "organization_id", schema="app")
```

### Pattern 6: Create Enum Type (PostgreSQL)

```python
"""Add status enum type.

Revision ID: pqr678
Revises: mno345
Create Date: 2024-01-20 10:00:00.000000
"""
from alembic import op
import sqlalchemy as sa
from sqlalchemy.dialects import postgresql

revision = "pqr678"
down_revision = "mno345"
branch_labels = None
depends_on = None

# Define enum
status_enum = postgresql.ENUM(
    "pending", "active", "suspended", "deleted",
    name="user_status",
    schema="app"
)


def upgrade() -> None:
    """Create enum type and update column."""
    # Create the enum type
    status_enum.create(op.get_bind(), checkfirst=True)

    # Add column using enum
    op.add_column(
        "users",
        sa.Column(
            "status",
            status_enum,
            nullable=False,
            server_default="pending"
        ),
        schema="app"
    )


def downgrade() -> None:
    """Remove enum column and type."""
    op.drop_column("users", "status", schema="app")
    status_enum.drop(op.get_bind(), checkfirst=True)
```

## CLI Commands

```bash
# Create new migration
alembic revision --autogenerate -m "Add email_verified to users"

# Run migrations
alembic upgrade head

# Downgrade one step
alembic downgrade -1

# Show current version
alembic current

# Show history
alembic history

# Show SQL without executing
alembic upgrade head --sql

# Run specific migration
alembic upgrade abc123
```

## Windows Invocation

On Windows, do NOT use `python -m alembic`. The package has no `__main__.py` module.

**Correct pattern:**

```powershell
# Use alembic.exe directly from venv Scripts
.venv\Scripts\alembic.exe -c alembic_xxx.ini revision -m "name"
.venv\Scripts\alembic.exe -c alembic_xxx.ini upgrade head
.venv\Scripts\alembic.exe -c alembic_xxx.ini current
```

**Common error:**

```
python -m alembic: No module named alembic.__main__; 'alembic' is a package and cannot be directly executed
```

**Source:** Sprint 104 - multiple retries before discovering correct invocation

## PostgreSQL Enum Gotchas

When creating tables with PostgreSQL enum columns in Alembic:

**Problem**: `sa.Enum(..., create_type=False)` doesn't reliably prevent SQLAlchemy
from attempting to create the enum type, causing "type already exists" errors.

**Solution**: Use raw SQL for the entire table creation when enums are involved:

```python
def upgrade() -> None:
    """Create table with enum using raw SQL to avoid SQLAlchemy enum issues."""
    op.execute("""
        -- Create enum type with idempotency
        DO $$ BEGIN
            CREATE TYPE schema.my_enum AS ENUM ('VAL1', 'VAL2', 'VAL3');
        EXCEPTION
            WHEN duplicate_object THEN null;
        END $$;

        -- Create table using the enum
        CREATE TABLE schema.my_table (
            id UUID PRIMARY KEY DEFAULT gen_random_uuid(),
            status schema.my_enum NOT NULL,
            created_at TIMESTAMPTZ NOT NULL DEFAULT now()
        );
    """)


def downgrade() -> None:
    """Drop table and enum type."""
    op.execute("DROP TABLE IF EXISTS schema.my_table CASCADE;")
    op.execute("DROP TYPE IF EXISTS schema.my_enum;")
```

**Why**: SQLAlchemy's enum handling creates the type during table creation regardless
of `create_type=False` in some cases, especially when using `op.create_table()`.

## Pre-Migration Verification (MANDATORY)

Before writing UPDATE or INSERT statements in migrations, verify actual column names:

```python
from sqlalchemy import create_engine, inspect
engine = create_engine('postgresql+psycopg://postgres:password@localhost:5432/<db>')
insp = inspect(engine)
cols = insp.get_columns('table_name', schema='schema_name')
print([c['name'] for c in cols])
```

**Common column name gotchas (Sprint 105):**

| Table | Correct Column | Wrong Assumptions |
|-------|----------------|-------------------|
| `agents.agents` | `agent_name` | `name` |
| `agents.councils` | `name`, `abbrev`, `parent_code` | `council_name`, `council_code`, `parent_council_id` |

**Source:** Sprint 105 - Multiple column name mismatches in migrations 066 and seed scripts.

## Revision Chain Validation (MANDATORY)

Before creating new migrations, verify the previous revision ID:

```powershell
.venv\Scripts\alembic.exe -c alembic_<db>.ini history --verbose
```

**CRITICAL:** Use the **exact** revision string (e.g., `'065_skill_tracking'`), not abbreviated (`'065'`).

```python
# WRONG - abbreviated revision
down_revision = '065'

# CORRECT - full revision string
down_revision = '065_skill_tracking'
```

**Source:** Sprint 105 - Revision chain error blocked migration (KeyError: '065')

## Best Practices

1. **Atomic migrations**: Each migration should be complete and reversible
2. **Test downgrades**: Always test downgrade path before deploying
3. **Backfill before constraint**: Add nullable, backfill data, then add constraint
4. **Use batches**: For large data migrations, use batched updates
5. **Schema prefix**: Always specify schema in multi-schema databases
6. **Index strategy**: Add indexes after data migration completes
7. **Document**: Add clear docstrings explaining the change
8. **Check data**: Validate data won't be lost on downgrade
9. **Use raw SQL for enums**: Avoid SQLAlchemy enum handling issues (see Gotchas above)
10. **Revision ID length**: Keep <= 32 characters (Alembic uses `VARCHAR(32)`)

## Migration Test Requirements (MANDATORY)

Every migration MUST have corresponding tests that verify:

### Required Test Cases

| Test | Purpose | Assertion Type |
|------|---------|----------------|
| `test_upgrade_creates_tables` | Tables created | `== N` tables (exact count) |
| `test_downgrade_removes_tables` | Reversibility | `== 0` migration tables |
| `test_fk_constraints` | Relationships | `== N` FKs (exact count per table) |
| `test_seed_data` | Data seeding | `== N` rows (exact count) |

### FORBIDDEN Test Patterns

```python
# WRONG - accepts fewer constraints than defined
assert fk_count >= 1, "should have FK constraints"

# CORRECT - verifies exact count matches migration
assert fk_count == 4, "argument_links has exactly 4 FKs"
```

### Test Template

```python
class TestMigrationUpgrade:
    EXPECTED_TABLES = ["table1", "table2"]  # List ALL
    EXPECTED_FKS = {"table1": 2, "table2": 3}  # Exact counts

    def test_upgrade_creates_all_tables(self, db, config):
        command.upgrade(config, "head")
        for table in self.EXPECTED_TABLES:
            assert table_exists(db, table)

    def test_fk_constraints_exact(self, db):
        for table, expected in self.EXPECTED_FKS.items():
            actual = count_fks(db, table)
            assert actual == expected, f"{table}: {actual} != {expected}"


class TestMigrationDowngrade:
    def test_downgrade_removes_tables(self, db, config):
        command.upgrade(config, "head")
        command.downgrade(config, "-1")
        for table in TestMigrationUpgrade.EXPECTED_TABLES:
            assert not table_exists(db, table)
```

See `/test-quality` skill for complete requirements.

## Migration Naming Convention

Alembic stores revision IDs in `alembic_version.version_num VARCHAR(32)`. Revision IDs exceeding 32 characters will cause migration failures.

**Pattern:** `NNN_short_description` (max 32 chars total)

| Good (<=32 chars) | Bad (>32 chars) |
|-------------------|-----------------|
| `059_drop_unused_eval_tables` | `059_drop_unused_evaluation_tables` |
| `060_drop_unused_views` | `060_drop_unused_evaluation_views_and_tables` |
| `061_cleanup_wf_types` | `061_cleanup_workflow_types_table` |

**Tips:**

- Use abbreviations: `eval` not `evaluation`, `wf` not `workflow`
- Count characters before creating the file
- If description needs more detail, put it in the docstring

## Related Skills

| Skill | Relationship |
|-------|--------------|
| postgresql | Target database for migrations |
| sqlalchemy-orm | ORM models that migrations modify |
| run-tests | Tests must pass after migrations |
| **test-quality** | MANDATORY: validates migration test assertions |
| commit | Commit migrations with descriptive messages |

**Family:** database (see [family_registry.md](../_shared/family_registry.md))

## Constraints

See: [constraints.md](../_shared/constraints.md)

Required: APPROVAL_REQUIRED, NO_DELETE
