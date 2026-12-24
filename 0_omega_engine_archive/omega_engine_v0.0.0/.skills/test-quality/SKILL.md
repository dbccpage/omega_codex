---
name: test-quality
description: Enforces test quality standards, detects weak assertions, and validates tests actually test what they claim. Use during code review, sprint review, and before marking stories DONE. Triggers on "test quality", "review tests", "validate tests".
---

# Test Quality Enforcement

This skill enforces test quality standards to prevent "bullshit tests" - tests that pass but don't verify what they claim.

## When to Use This Skill

Trigger phrases:
- "test quality"
- "review tests"
- "validate tests"
- "check test assertions"
- During code review of test files
- Before marking migration stories DONE
- During sprint review quality gate checks

---

## VETO AUTHORITY (Soviet Inspector Mode)

The test-quality skill has **ABSOLUTE VETO POWER** at these checkpoints:

| Checkpoint | Trigger | VETO Condition |
|------------|---------|----------------|
| Sprint Planning | Story has test requirements | No test file path specified |
| Sprint Review | Before APPROVED status | ANY weak assertion found |
| Story DONE | Before status change | Test file missing or weak |
| Pre-Commit | Before git commit | ANY test quality failure |
| PR Review | Before merge approval | Unchecked test quality |

**VETO = FULL STOP. No exceptions. No overrides except ooutwire.**

### Automated Enforcement Script

```bash
# Run the Soviet Inspector
python scripts/test_quality_inspector.py

# Scan specific file
python scripts/test_quality_inspector.py tests/test_foo.py

# Verbose mode
python scripts/test_quality_inspector.py tests/ --verbose
```

Exit codes:
- `0` = PASS - proceed with workflow
- `1` = VETO - STOP, fix issues before proceeding

---

## Mandatory Invocation Protocol

When test-quality is invoked, it MUST:

1. **Scan ALL test files in scope** (not just changed files)
2. **Report findings with line numbers** (EVIDENCE_BASED)
3. **Issue VETO or PASS verdict** (no "warnings" - binary decision)
4. **Block proceeding workflow** if VETO issued

### VETO Triggers (ANY of these = FULL STOP)

| Trigger | Pattern | Action |
|---------|---------|--------|
| Weak numeric assertion | `>= 1`, `>= 0` | VETO - use exact count |
| Tautological assertion | `assert True`, `assert 1 == 1` | VETO - meaningless test |
| Dead assertion | `assert False` | VETO - unreachable or broken |
| Missing downgrade test | Migration with upgrade only | VETO - incomplete coverage |
| Docstring without test | Claimed test missing | VETO - false documentation |
| Unguarded type annotation | Non-TYPE_CHECKING import | VETO - runtime failure risk |
| Test file missing | New code without tests | VETO - untested code |
| Coverage below threshold | Below configured minimum | VETO - insufficient coverage |

### PASS Requirements (ALL must be true)

- Zero weak assertions
- All claimed tests exist
- Migration tests include upgrade AND downgrade
- Coverage meets threshold
- Type annotations properly guarded

### Verdict Output Format

```
VETO: Test quality violations found
======================================================================
WEAK ASSERTIONS:
--------------------------------------------------
tests/test_example.py:
  Line 42: [WEAK_NUMERIC] Weak numeric assertion (>= 1) - use exact count
    assert count >= 1, "should have items"

======================================================================
FIX THESE ISSUES BEFORE PROCEEDING

The Soviet Inspector has spoken.
======================================================================
```

---

## CRITICAL: The Problem This Solves

**A test that passes is NOT necessarily a good test.**

Bad tests:
- Give false confidence
- Miss regressions
- Waste CI time
- Create technical debt

---

## Anti-Patterns (FORBIDDEN)

### 1. Weak Numeric Assertions

```python
# FORBIDDEN - Accepts wrong count
assert fk_count >= 1, "should have FK constraints"  # Migration defines 4 FKs!

# REQUIRED - Exact count matches specification
assert fk_count == 4, "argument_links should have exactly 4 FK constraints"
```

**Rule:** If specification defines N items, test must assert `== N`, not `>= 1`.

### 2. Existence-Only Tests

```python
# FORBIDDEN - Only checks existence
def test_all_tables_exist_after_upgrade(self, db_connection):
    for table in self.TABLES:
        assert table_exists(cur, table)  # Never actually runs upgrade!

# REQUIRED - Actually run the operation
def test_upgrade_creates_tables(self, db_connection, alembic_config):
    # Run actual upgrade
    alembic.command.upgrade(alembic_config, "head")

    for table in self.TABLES:
        assert table_exists(cur, table)
```

### 3. Missing Downgrade Tests

```python
# FORBIDDEN - Claims reversibility but never tests it
"""
Tests:
- Upgrade creates 7 expected tables
- Downgrade removes tables cleanly  <- LIE: no downgrade test exists
"""

# REQUIRED - Test what you claim
def test_downgrade_removes_tables(self, db_connection, alembic_config):
    alembic.command.upgrade(alembic_config, "head")
    alembic.command.downgrade(alembic_config, "-1")

    for table in self.TABLES:
        assert not table_exists(cur, table)
```

### 4. Type Annotations Without Guard

```python
# FORBIDDEN - Will raise NameError if alembic not installed
def alembic_script_dir(self, alembic_config: Config) -> ScriptDirectory:
    pass

# REQUIRED - Guard imports with TYPE_CHECKING
from typing import TYPE_CHECKING

if TYPE_CHECKING:
    from alembic.config import Config
    from alembic.script import ScriptDirectory

def alembic_script_dir(self, alembic_config: "Config") -> "ScriptDirectory":
    pass
```

### 5. Tautological Assertions

```python
# FORBIDDEN - Always true
assert True
assert 1 == 1
assert result is not None  # When result is never None

# REQUIRED - Meaningful assertions
assert result.status == "success"
assert len(result.items) == expected_count
```

### 6. Contradictory Documentation

```python
# FORBIDDEN - Documentation contradicts output
"""Quality gates claim "0 errors / PASS" but mypy output shows "Found 2 errors" """

# REQUIRED - Documentation matches reality
# If there are errors, document them as errors
# If you're ignoring errors, explain why explicitly
```

---

## Migration Test Requirements

When testing Alembic migrations, tests MUST include:

### Mandatory Test Cases

| Test | Purpose | Assertion |
|------|---------|-----------|
| `test_upgrade_creates_tables` | Verify upgrade works | `== N` tables exist |
| `test_downgrade_removes_tables` | Verify reversibility | `== 0` tables remain |
| `test_fk_constraints_exact` | Verify relationships | `== N` FKs per table |
| `test_indexes_created` | Verify performance | `== N` indexes exist |
| `test_seed_data_count` | Verify seeding | `== N` rows seeded |

### Migration Test Template

```python
"""Integration tests for {migration_name}.

Tests:
- Upgrade creates N expected tables
- Downgrade removes all N tables
- FK constraints enforced (exact counts)
- Indexes created for performance
- Seed data populated correctly

Sprint: NNN
Story: STORY-NNN-XXX
"""

import pytest
from alembic import command
from alembic.config import Config

class TestMigrationUpgrade:
    """Tests that upgrade works correctly."""

    EXPECTED_TABLES = ["table1", "table2", "table3"]  # List ALL tables
    EXPECTED_FKS = {
        "table1": 2,   # Exact FK count
        "table2": 3,
        "table3": 1,
    }

    def test_upgrade_creates_all_tables(self, db_connection, alembic_config):
        """Upgrade creates exactly N tables."""
        command.upgrade(alembic_config, "head")

        for table in self.EXPECTED_TABLES:
            assert table_exists(cur, table), f"Table {table} not created"

        # Verify exact count
        actual_count = count_tables_in_schema(cur, "myschema")
        assert actual_count == len(self.EXPECTED_TABLES)

    def test_fk_constraints_exact_count(self, db_connection):
        """Each table has exactly N FK constraints."""
        for table, expected_fk_count in self.EXPECTED_FKS.items():
            actual_fk_count = count_fk_constraints(cur, table)
            assert actual_fk_count == expected_fk_count, \
                f"{table} should have {expected_fk_count} FKs, got {actual_fk_count}"


class TestMigrationDowngrade:
    """Tests that downgrade works correctly."""

    def test_downgrade_removes_all_tables(self, db_connection, alembic_config):
        """Downgrade removes all migration tables."""
        # First upgrade
        command.upgrade(alembic_config, "head")

        # Then downgrade
        command.downgrade(alembic_config, "-1")

        for table in TestMigrationUpgrade.EXPECTED_TABLES:
            assert not table_exists(cur, table), f"Table {table} not removed"
```

---

## Test Quality Gates

### Gate 1: No Weak Assertions

```bash
# Scan for weak assertion patterns
grep -rn "assert.*>= 1" tests/
grep -rn "assert.*>= 0" tests/
grep -rn "assert True" tests/
grep -rn "assert.*is not None" tests/  # Review each for validity
```

### Gate 2: Docstring-Test Alignment

For every claim in test docstring, there MUST be a corresponding test:

```bash
# Extract docstring claims
grep -A5 '""".*Tests:' tests/ | grep "^- "

# Verify test methods exist for each claim
```

### Gate 3: Migration Coverage

```bash
# For each migration, verify tests exist:
# 1. test_upgrade_*
# 2. test_downgrade_*
# 3. test_fk_* or test_constraint_*
```

### Gate 4: No Unguarded Type Annotations

```bash
# Find type annotations that may fail at runtime
grep -rn "def.*Config\)" tests/
grep -rn "def.*ScriptDirectory\)" tests/
# Verify each has TYPE_CHECKING guard
```

---

## Integration with Sprint Workflow

### During sprint-planning

Add to story template:

```markdown
### Test Requirements

- [ ] Test type: (unit/integration/e2e)
- [ ] Test file: path/to/test_file
- [ ] Coverage target: X%
- [ ] **Assertion quality:**
  - [ ] No `>= 1` when exact count known
  - [ ] No existence-only tests
  - [ ] Downgrade tested if applicable
  - [ ] All docstring claims have tests
```

### During sprint-review

Blackrod quality review MUST include:

```markdown
## Test Quality Review

| Check | Status |
|-------|--------|
| No weak assertions (`>= 1`, `>= 0`) | PASS/FAIL |
| All claimed tests exist | PASS/FAIL |
| Migrations have downgrade tests | PASS/FAIL |
| Type annotations guarded | PASS/FAIL |
```

### During sprint-execution

Before marking story DONE:

```bash
# Run test quality scan
python -m pytest tests/test_*.py --collect-only  # Verify collection
grep -rn "assert.*>= 1\|assert True" tests/       # Check for weak assertions
```

### During code-review

Add to review checklist:

```markdown
### Test Quality (CRITICAL)

- [ ] Tests assert exact values, not minimums
- [ ] Every docstring claim has corresponding test
- [ ] Migration tests include upgrade AND downgrade
- [ ] No tautological assertions
```

---

## Enforcement Commands

### Quick Scan

```bash
# Find all potential weak assertions
grep -rn "assert.*>=\s*[01]" tests/ --include="*.py"
grep -rn "assert\s+True" tests/ --include="*.py"
grep -rn "assert\s+False" tests/ --include="*.py"  # Usually wrong
```

### Full Audit

```python
# test_quality_audit.py
import ast
import sys
from pathlib import Path

WEAK_PATTERNS = [
    "assert .* >= 1",
    "assert .* >= 0",
    "assert True",
    "assert .* is not None",  # Often lazy
]

def audit_test_file(path: Path) -> list[str]:
    """Find weak assertions in test file."""
    issues = []
    content = path.read_text()

    for i, line in enumerate(content.splitlines(), 1):
        for pattern in WEAK_PATTERNS:
            if re.search(pattern, line):
                issues.append(f"{path}:{i}: Weak assertion: {line.strip()}")

    return issues

if __name__ == "__main__":
    all_issues = []
    for test_file in Path("tests").rglob("test_*.py"):
        all_issues.extend(audit_test_file(test_file))

    if all_issues:
        print("TEST QUALITY ISSUES FOUND:")
        for issue in all_issues:
            print(f"  {issue}")
        sys.exit(1)
    else:
        print("Test quality: PASS")
```

---

## Related Skills

| Skill | Relationship |
|-------|--------------|
| run-tests | Executes tests; this skill validates quality |
| code-review | Add test quality to review checklist |
| sprint-review | Include in quality gate checks |
| alembic-migration | Migration-specific test requirements |
| sprint-planning | Design-time test quality criteria |

**Family:** code-quality (see [family_registry.md](../_shared/family_registry.md))

## Constraints

See: [constraints.md](../_shared/constraints.md)

Required: EVIDENCE_BASED, QUALITY_GATES

Summary:
- All weak assertion findings must cite line numbers (EVIDENCE_BASED)
- Test quality gates must pass before story completion (QUALITY_GATES)
- No exceptions for "it works anyway" - either fix or document why pattern is acceptable

---

## Example Session

```
User: /test-quality tests/test_news_migration.py

Claude: Running test quality audit on tests/test_news_migration.py

**ISSUES FOUND:**

### Critical (must fix)

1. **Weak assertion** at line 237:
   ```python
   assert fk_count >= 1, "claim_mentions should have FK constraints"
   ```
   Migration defines 4 FKs. Change to `assert fk_count == 4`

2. **Weak assertion** at line 255:
   ```python
   assert fk_count >= 1, "argument_links should have FK constraints"
   ```
   Migration defines 4 FKs. Change to `assert fk_count == 4`

3. **Missing test** - Docstring claims:
   ```
   - Downgrade removes tables cleanly
   ```
   But NO `test_downgrade_*` method exists.

4. **Unguarded type annotation** at line 290:
   ```python
   def alembic_script_dir(self, alembic_config: Config) -> ScriptDirectory:
   ```
   Will raise NameError if alembic not installed. Add TYPE_CHECKING guard.

### Summary

| Category | Count |
|----------|-------|
| Weak assertions | 2 |
| Missing tests | 1 |
| Unguarded annotations | 1 |

**Status: FAIL** - 4 issues must be fixed before merge.
```
