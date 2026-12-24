"""
--- yaml
title: cartographer_core
file_name: cartographer_core.py
file_location: ~/anomalon/anomalon_kernel/agents/
status: Goo
invariance_level: Tier 5
logic_system: Subobject Classifier (Omega)
substrate: Python
---
"""

from __future__ import annotations

import logging
import re
from dataclasses import dataclass, field
from pathlib import Path
from typing import Any

logger = logging.getLogger(__name__)

# Allowlist of table names for L3 DB claims (prevents SQL injection)
ALLOWED_TABLES = {
    "agents.agents",
    "agents.evaluations_sprints",
    "agents.skills",
    "agents.skill_invocations",
    "engines.engines",
    "sentinel.execution_logs",
    "sentinel.crystallizer_memory",
    "sentinel.sentinel_alerts",
    "sentinel.sentinel_enforcements",
    "sprints.sprints",
    "sprints.stories",
}

# Valid table name pattern: schema.table (alphanumeric + underscore only)
TABLE_NAME_PATTERN = re.compile(r"^[a-z_]+\.[a-z_]+$")


@dataclass
class CongruenceFailure:
    """Single failure in congruence validation."""

    level: str  # "L1", "L2", "L3"
    claim: str
    expected: str
    actual: str
    detail: str = ""


@dataclass
class CongruenceResult:
    """Result of congruence validation across all levels."""

    l1_checks: int = 0
    l1_pass: int = 0
    l2_checks: int = 0
    l2_pass: int = 0
    l3_checks: int = 0
    l3_pass: int = 0
    failures: list[CongruenceFailure] = field(default_factory=list)

    @property
    def total_checks(self) -> int:
        return self.l1_checks + self.l2_checks + self.l3_checks

    @property
    def total_pass(self) -> int:
        return self.l1_pass + self.l2_pass + self.l3_pass

    @property
    def score(self) -> float:
        """Congruence score: 0.0 (nothing matches) to 1.0 (everything matches)."""
        if self.total_checks == 0:
            return 1.0  # No claims means no failures
        return self.total_pass / self.total_checks


def validate_l1(outputs_produced: list[str], base_path: Path | None = None) -> tuple[int, int, list[CongruenceFailure]]:
    """L1: Validate file existence claims.

    Args:
        outputs_produced: List of file paths claimed in Outcome data.
        base_path: Base directory for relative paths. Defaults to cwd.

    Returns:
        Tuple of (checks, passes, failures).
    """
    if base_path is None:
        base_path = Path.cwd()

    checks = 0
    passes = 0
    failures = []

    for file_path in outputs_produced:
        checks += 1
        full_path = base_path / file_path if not Path(file_path).is_absolute() else Path(file_path)

        if full_path.exists():
            passes += 1
        else:
            failures.append(
                CongruenceFailure(
                    level="L1",
                    claim=file_path,
                    expected="file exists",
                    actual="file not found",
                    detail=str(full_path),
                )
            )

    return checks, passes, failures


def validate_l2(outputs_produced: list[str], base_path: Path | None = None) -> tuple[int, int, list[CongruenceFailure]]:
    """L2: Validate file schema (basic structural checks).

    Checks:
    - .md files: must have content (non-empty)
    - .yaml/.yml files: must have valid YAML frontmatter
    - .json files: must be valid JSON
    - .py files: must be valid Python syntax

    Args:
        outputs_produced: List of file paths to validate.
        base_path: Base directory for relative paths.

    Returns:
        Tuple of (checks, passes, failures).
    """
    import json

    import yaml

    if base_path is None:
        base_path = Path.cwd()

    checks = 0
    passes = 0
    failures = []

    for file_path in outputs_produced:
        full_path = base_path / file_path if not Path(file_path).is_absolute() else Path(file_path)
        if not full_path.exists():
            continue  # L1 already checks existence

        checks += 1
        suffix = full_path.suffix.lower()

        try:
            content = full_path.read_text(encoding="utf-8")

            if suffix == ".md":
                if len(content.strip()) == 0:
                    failures.append(
                        CongruenceFailure(
                            level="L2",
                            claim=file_path,
                            expected="non-empty markdown",
                            actual="empty file",
                        )
                    )
                    continue

            elif suffix in (".yaml", ".yml"):
                yaml.safe_load(content)

            elif suffix == ".json":
                json.loads(content)

            elif suffix == ".py":
                compile(content, file_path, "exec")

            passes += 1

        except Exception as e:
            failures.append(
                CongruenceFailure(
                    level="L2",
                    claim=file_path,
                    expected=f"valid {suffix} file",
                    actual=f"parse error: {e}",
                )
            )

    return checks, passes, failures


def validate_table_name(table_name: str) -> bool:
    """Validate table name against allowlist to prevent SQL injection."""
    if not TABLE_NAME_PATTERN.match(table_name):
        return False
    return table_name in ALLOWED_TABLES


def validate_l3(
    db_claims: list[dict[str, Any]],
    db_connection: Any | None = None,
) -> tuple[int, int, list[CongruenceFailure]]:
    """L3: Validate database row claims.

    Checks claims like {"table": "engines.engines", "expected_count": 8}
    by executing SELECT count(*) and comparing.

    Args:
        db_claims: List of claim dicts with 'table', 'expected_count', optional 'condition'.
        db_connection: Synchronous DB connection (psycopg2-style). If None, L3 is skipped.

    Returns:
        Tuple of (checks, passes, failures).
    """
    if not db_claims:
        return 0, 0, []

    if db_connection is None:
        logger.warning("L3 check skipped: no database connection available")
        return (
            0,
            0,
            [
                CongruenceFailure(
                    level="L3",
                    claim="database",
                    expected="connection available",
                    actual="no connection",
                    detail="L3 checks skipped (DB unavailable)",
                )
            ],
        )

    checks = 0
    passes = 0
    failures = []

    for claim in db_claims:
        table = claim.get("table", "")
        expected_count = claim.get("expected_count", 0)

        # Validate table name against allowlist
        if not validate_table_name(table):
            checks += 1
            failures.append(
                CongruenceFailure(
                    level="L3",
                    claim=table,
                    expected="table in allowlist",
                    actual="table not allowed",
                    detail=f"Table '{table}' not in ALLOWED_TABLES. Allowed: {sorted(ALLOWED_TABLES)}",
                )
            )
            continue

        # Build query (table name is validated against allowlist above)
        condition = claim.get("condition", "")
        query = f"SELECT count(*) FROM {table}"  # noqa: S608 -- table validated above
        if condition:
            # Only allow simple WHERE clauses
            # SECURITY NOTE: condition is trusted to be internal-only.
            # This function should NOT be exposed to external user input.
            # The condition parameter is used only in internal test/audit scenarios
            # where the caller (Cartographer/test code) constructs safe WHERE clauses.
            if not condition.strip().upper().startswith("WHERE"):
                failures.append(
                    CongruenceFailure(
                        level="L3",
                        claim=table,
                        expected="valid WHERE clause",
                        actual=f"invalid condition: {condition}",
                    )
                )
                checks += 1
                continue
            query += f" {condition}"

        checks += 1
        try:
            cursor = db_connection.cursor()
            cursor.execute(query)
            row = cursor.fetchone()
            actual_count = row[0] if row else 0
            cursor.close()

            if actual_count == expected_count:
                passes += 1
            else:
                failures.append(
                    CongruenceFailure(
                        level="L3",
                        claim=table,
                        expected=f"count = {expected_count}",
                        actual=f"count = {actual_count}",
                        detail=query,
                    )
                )

        except Exception as e:
            failures.append(
                CongruenceFailure(
                    level="L3",
                    claim=table,
                    expected=f"count = {expected_count}",
                    actual=f"query error: {e}",
                    detail=query,
                )
            )

    return checks, passes, failures


def validate_blob_integrity(
    blob_data: dict[str, Any],
    base_path: Path | None = None,
    db_connection: Any | None = None,
) -> CongruenceResult:
    """Validate Outcome (BLOB-2) claims against reality.

    Integrates L1 (file existence), L2 (schema validity), and L3 (DB row verification)
    into a single congruence score.

    Args:
        blob_data: The Outcome/BLOB-2 data dict with 'outputs_produced' and optional 'db_claims'.
        base_path: Base directory for file path resolution.
        db_connection: Optional sync DB connection for L3 checks.

    Returns:
        CongruenceResult with integrated score.

    Example::

        blob_2 = {
            "outputs_produced": ["scripts/cartographer_validate.py", "tests/test_cartographer.py"],
            "db_claims": [
                {"table": "engines.engines", "expected_count": 8},
            ]
        }
        result = validate_blob_integrity(blob_2)
        print(f"Congruence: {result.score:.0%}")
    """
    result = CongruenceResult()

    # L1: File existence
    outputs = blob_data.get("outputs_produced", [])
    if outputs:
        l1_checks, l1_pass, l1_failures = validate_l1(outputs, base_path)
        result.l1_checks = l1_checks
        result.l1_pass = l1_pass
        result.failures.extend(l1_failures)

    # L2: Schema validity (only for files that exist)
    if outputs:
        l2_checks, l2_pass, l2_failures = validate_l2(outputs, base_path)
        result.l2_checks = l2_checks
        result.l2_pass = l2_pass
        result.failures.extend(l2_failures)

    # L3: DB row verification (optional)
    db_claims = blob_data.get("db_claims", [])
    if db_claims:
        l3_checks, l3_pass, l3_failures = validate_l3(db_claims, db_connection)
        result.l3_checks = l3_checks
        result.l3_pass = l3_pass
        result.failures.extend(l3_failures)

    return result
