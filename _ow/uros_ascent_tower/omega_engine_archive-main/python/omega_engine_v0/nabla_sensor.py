"""
--- yaml
title: nabla_sensor
file_name: nabla_sensor.py
file_location: ~/anomalon/anomalon_kernel/application/services/functions/migration/nabla_sensor.py
status: Goo
invariance_level: Tier 0
logic_system: Subobject Classifier (Omega)
substrate: Python
---

Cartographer Nabla Sensor -- measures gradient distance to valid PostgreSQL.

The Nabla represents the gradient of error:
- nabla = 0.0: Perfect -- executes cleanly in Postgres
- 0 < nabla < 1: Syntax/semantic issues (distance proportional to error count)
- nabla = inf: Hallucination -- output is not SQL at all

The Hessian (second-order check) perturbs the solution to verify stability:
- If small perturbations break it -> local optimum (unstable "vibe")
- If solution survives perturbation -> global stability point (commit-worthy)

Sprint 132 -- Cartographer Migration Tool.
"""

from __future__ import annotations

import logging
import re
from dataclasses import dataclass, field
from typing import Any

logger = logging.getLogger(__name__)


@dataclass
class NablaVector:
    """Gradient measurement for a SQL candidate."""

    nabla: float  # 0.0 = perfect, inf = hallucination
    syntax_errors: list[str] = field(default_factory=list)
    semantic_warnings: list[str] = field(default_factory=list)
    tsql_residue: list[str] = field(default_factory=list)  # T-SQL patterns still present
    statement_count: int = 0
    valid_statement_count: int = 0
    hessian_stable: bool | None = None  # None = not tested
    perturbation_results: list[dict[str, Any]] = field(default_factory=list)

    @property
    def is_stationary_point(self) -> bool:
        """True if nabla is approximately 0 (at a minimum in the error manifold)."""
        return self.nabla < 0.05

    @property
    def is_globally_stable(self) -> bool:
        """True if both nabla is approximately 0 AND Hessian confirms stability."""
        return self.is_stationary_point and self.hessian_stable is True

    def to_dict(self) -> dict[str, Any]:
        """Convert to dictionary for JSON serialization."""
        return {
            "nabla": self.nabla if self.nabla != float("inf") else "infinity",
            "syntax_errors": self.syntax_errors,
            "semantic_warnings": self.semantic_warnings,
            "tsql_residue": self.tsql_residue,
            "statement_count": self.statement_count,
            "valid_statement_count": self.valid_statement_count,
            "hessian_stable": self.hessian_stable,
            "perturbation_results": self.perturbation_results,
            "is_stationary_point": self.is_stationary_point,
            "is_globally_stable": self.is_globally_stable,
        }


class NablaSensor:
    """Measures the gradient distance of SQL output from valid PostgreSQL."""

    # T-SQL residue patterns that should NOT be in PostgreSQL
    TSQL_RESIDUE_PATTERNS: list[tuple[str, re.Pattern[str]]] = [
        ("GO batch separator", re.compile(r"^\s*GO\s*$", re.MULTILINE)),
        ("SET ANSI_NULLS", re.compile(r"SET\s+ANSI_NULLS", re.IGNORECASE)),
        ("SET QUOTED_IDENTIFIER", re.compile(r"SET\s+QUOTED_IDENTIFIER", re.IGNORECASE)),
        ("NVARCHAR type", re.compile(r"\bNVARCHAR\b", re.IGNORECASE)),
        ("UNIQUEIDENTIFIER type", re.compile(r"\bUNIQUEIDENTIFIER\b", re.IGNORECASE)),
        ("DATETIME2 type", re.compile(r"\bDATETIME2\b", re.IGNORECASE)),
        ("Square brackets", re.compile(r"\[[a-zA-Z_]\w*\]")),
        ("IDENTITY(", re.compile(r"\bIDENTITY\s*\(", re.IGNORECASE)),
        ("ON [PRIMARY/DATA]", re.compile(r"\bON\s+\[(PRIMARY|DATA)\]", re.IGNORECASE)),
        ("TEXTIMAGE_ON", re.compile(r"\bTEXTIMAGE_ON\b", re.IGNORECASE)),
        ("CLUSTERED keyword", re.compile(r"\bCLUSTERED\b", re.IGNORECASE)),
        ("PAD_INDEX", re.compile(r"\bPAD_INDEX\b", re.IGNORECASE)),
        ("COLLATE SQL_Latin1", re.compile(r"COLLATE\s+SQL_Latin1", re.IGNORECASE)),
        ("USE [database]", re.compile(r"^\s*USE\s+\[", re.MULTILINE | re.IGNORECASE)),
        ("GETDATE()", re.compile(r"\bGETDATE\s*\(\)", re.IGNORECASE)),
        ("NEWID()", re.compile(r"\bNEWID\s*\(\)", re.IGNORECASE)),
        ("ISNULL function", re.compile(r"\bISNULL\s*\(", re.IGNORECASE)),
    ]

    # Basic PostgreSQL statement validators
    PG_STATEMENT_PATTERNS: list[re.Pattern[str]] = [
        re.compile(
            r"^\s*CREATE\s+(?:OR\s+REPLACE\s+)?(?:TEMP(?:ORARY)?\s+)?(TABLE|SCHEMA|VIEW|INDEX|SEQUENCE|FUNCTION|DATABASE|TYPE|EXTENSION|TRIGGER|PROCEDURE)",
            re.IGNORECASE,
        ),
        re.compile(r"^\s*ALTER\s+(TABLE|SCHEMA|SEQUENCE|TYPE)", re.IGNORECASE),
        re.compile(r"^\s*INSERT\s+INTO", re.IGNORECASE),
        re.compile(r"^\s*SELECT\b", re.IGNORECASE),
        re.compile(r"^\s*UPDATE\s+\w+\s+SET", re.IGNORECASE),
        re.compile(r"^\s*DELETE\s+FROM", re.IGNORECASE),
        re.compile(r"^\s*DROP\s+(TABLE|SCHEMA|VIEW|INDEX|SEQUENCE|FUNCTION|TYPE)", re.IGNORECASE),
        re.compile(r"^\s*COMMENT\s+ON", re.IGNORECASE),
        re.compile(r"^\s*GRANT\b", re.IGNORECASE),
        re.compile(r"^\s*REVOKE\b", re.IGNORECASE),
        re.compile(r"^\s*SET\s+\w+", re.IGNORECASE),
        re.compile(r"^\s*BEGIN\b", re.IGNORECASE),
        re.compile(r"^\s*COMMIT\b", re.IGNORECASE),
        re.compile(r"^\s*ROLLBACK\b", re.IGNORECASE),
        re.compile(r"^\s*WITH\s+\w+\s+AS", re.IGNORECASE),
        re.compile(r"^\s*DO\s*\$", re.IGNORECASE),  # Anonymous DO blocks
        re.compile(r"^\s*TRUNCATE\s+", re.IGNORECASE),
        re.compile(r"^\s*VACUUM\b", re.IGNORECASE),
        re.compile(r"^\s*ANALYZE\b", re.IGNORECASE),
        re.compile(r"^\s*COPY\s+", re.IGNORECASE),
    ]

    # Pattern to detect non-SQL output (hallucination indicators)
    NON_SQL_PATTERNS: list[re.Pattern[str]] = [
        re.compile(r"^```", re.MULTILINE),  # Markdown code blocks
        re.compile(r"^#\s+", re.MULTILINE),  # Markdown headers
        re.compile(r"^\*\*\w+\*\*", re.MULTILINE),  # Markdown bold
        re.compile(r"^def\s+\w+\(", re.MULTILINE),  # Python function
        re.compile(r"^class\s+\w+", re.MULTILINE),  # Python class
        re.compile(r"^import\s+\w+", re.MULTILINE),  # Python import
        re.compile(r"^function\s+\w+", re.MULTILINE),  # JavaScript function
        re.compile(r"^const\s+\w+\s*=", re.MULTILINE),  # JavaScript const
    ]

    def __init__(self) -> None:
        """Initialize the Nabla Sensor."""
        self._statement_delimiter = re.compile(r";\s*(?=\n|$|CREATE|ALTER|INSERT|SELECT|UPDATE|DELETE|DROP|GRANT)")

    def _split_statements(self, sql: str) -> list[str]:
        """Split SQL into individual statements.

        Handles:
        - Semicolon-delimited statements
        - Function bodies with $$ delimiters
        - DO blocks
        """
        # Preserve function bodies by temporarily replacing $$ content
        preserved: list[tuple[str, str]] = []
        dollar_pattern = re.compile(r"\$[a-zA-Z_]*\$.*?\$[a-zA-Z_]*\$", re.DOTALL)

        def preserve_dollar_quoted(match: re.Match[str]) -> str:
            placeholder = f"__DOLLAR_QUOTED_{len(preserved)}__"
            preserved.append((placeholder, match.group(0)))
            return placeholder

        protected_sql = dollar_pattern.sub(preserve_dollar_quoted, sql)

        # Split on semicolons
        raw_statements = protected_sql.split(";")

        statements: list[str] = []
        for stmt in raw_statements:
            stmt = stmt.strip()
            if not stmt:
                continue

            # Restore dollar-quoted content
            for placeholder, original in preserved:
                stmt = stmt.replace(placeholder, original)

            statements.append(stmt)

        return statements

    def _is_valid_pg_statement(self, statement: str) -> bool:
        """Check if a statement matches known PostgreSQL patterns."""
        for pattern in self.PG_STATEMENT_PATTERNS:
            if pattern.search(statement):
                return True
        return False

    def _detect_tsql_residue(self, sql: str) -> list[str]:
        """Scan for T-SQL patterns that should not be in PostgreSQL output."""
        residue: list[str] = []
        for name, pattern in self.TSQL_RESIDUE_PATTERNS:
            if pattern.search(sql):
                residue.append(name)
        return residue

    def _is_hallucination(self, sql: str) -> bool:
        """Check if output is not SQL at all (e.g., markdown, Python code)."""
        for pattern in self.NON_SQL_PATTERNS:
            if pattern.search(sql):
                return True

        # Also check if there are zero SQL-like statements
        statements = self._split_statements(sql)
        if not statements:
            return True

        # Check if any statement looks remotely like SQL
        sql_like_count = 0
        for stmt in statements:
            # Very basic check: does it contain SQL keywords?
            if re.search(
                r"\b(SELECT|INSERT|CREATE|ALTER|DROP|UPDATE|DELETE|FROM|INTO|TABLE|WHERE)\b", stmt, re.IGNORECASE
            ):
                sql_like_count += 1

        return sql_like_count == 0

    def _validate_statement_syntax(self, statement: str) -> list[str]:
        """Perform basic syntax validation on a statement.

        Returns a list of syntax errors found.
        """
        errors: list[str] = []

        # Check for unbalanced parentheses
        open_count = statement.count("(")
        close_count = statement.count(")")
        if open_count != close_count:
            errors.append(f"Unbalanced parentheses: {open_count} open, {close_count} close")

        # Check for unbalanced quotes (basic check)
        # Strip SQL comments first to avoid false positives from apostrophes
        # in comments like "document's"
        stmt_no_comments = re.sub(r"--[^\n]*", "", statement)
        single_quotes = stmt_no_comments.count("'") - stmt_no_comments.count("\\'") - stmt_no_comments.count("''")
        if single_quotes % 2 != 0:
            errors.append("Unbalanced single quotes")

        # Check for common syntax issues
        if re.search(r",\s*\)", statement):
            errors.append("Trailing comma before closing parenthesis")

        if re.search(r",\s*FROM\b", statement, re.IGNORECASE):
            errors.append("Trailing comma before FROM clause")

        if re.search(r"CREATE\s+TABLE\s+\w+\s*\(\s*\)", statement, re.IGNORECASE):
            errors.append("Empty CREATE TABLE (no columns)")

        return errors

    def measure(self, sql: str) -> NablaVector:
        """Compute the Nabla vector for a SQL candidate.

        Args:
            sql: The SQL string to analyze.

        Returns:
            NablaVector with gradient measurement and diagnostics.
        """
        # Handle edge cases
        if not sql or not sql.strip():
            return NablaVector(
                nabla=float("inf"),
                syntax_errors=["Empty SQL input"],
                statement_count=0,
                valid_statement_count=0,
            )

        sql = sql.strip()

        # Check for hallucination (non-SQL output)
        if self._is_hallucination(sql):
            return NablaVector(
                nabla=float("inf"),
                syntax_errors=["Output is not SQL (hallucination detected)"],
                statement_count=0,
                valid_statement_count=0,
            )

        # Detect T-SQL residue
        tsql_residue = self._detect_tsql_residue(sql)

        # Split into statements
        statements = self._split_statements(sql)
        statement_count = len(statements)

        if statement_count == 0:
            return NablaVector(
                nabla=float("inf"),
                syntax_errors=["No valid SQL statements found"],
                tsql_residue=tsql_residue,
                statement_count=0,
                valid_statement_count=0,
            )

        # Validate each statement
        syntax_errors: list[str] = []
        semantic_warnings: list[str] = []
        valid_statement_count = 0

        for i, stmt in enumerate(statements, start=1):
            # Check if it matches PostgreSQL patterns
            if self._is_valid_pg_statement(stmt):
                valid_statement_count += 1
            else:
                # Check if it is a T-SQL-only construct
                if re.search(r"^\s*(GO|SET\s+ANSI_NULLS|SET\s+QUOTED_IDENTIFIER|USE\s+\[)", stmt, re.IGNORECASE):
                    syntax_errors.append(f"Statement {i}: T-SQL construct not valid in PostgreSQL")
                else:
                    semantic_warnings.append(f"Statement {i}: Unrecognized statement pattern")

            # Validate syntax
            stmt_errors = self._validate_statement_syntax(stmt)
            for err in stmt_errors:
                syntax_errors.append(f"Statement {i}: {err}")

        # Calculate nabla
        # Errors from: T-SQL residue + syntax errors
        # Normalize by statement count
        total_errors = len(tsql_residue) + len(syntax_errors)

        if total_errors == 0 and valid_statement_count == statement_count:
            nabla = 0.0
        else:
            # Proportional error distance
            nabla = min(1.0, total_errors / max(statement_count, 1))
            # Also penalize low valid statement ratio
            valid_ratio = valid_statement_count / max(statement_count, 1)
            if valid_ratio < 0.5:
                nabla = min(1.0, nabla + (1.0 - valid_ratio) * 0.5)

        return NablaVector(
            nabla=nabla,
            syntax_errors=syntax_errors,
            semantic_warnings=semantic_warnings,
            tsql_residue=tsql_residue,
            statement_count=statement_count,
            valid_statement_count=valid_statement_count,
        )

    def _apply_perturbation(self, sql: str, perturbation_type: str) -> str:
        """Apply a deterministic perturbation to the SQL.

        Args:
            sql: Original SQL string.
            perturbation_type: Type of perturbation to apply.

        Returns:
            Perturbed SQL string.
        """
        if perturbation_type == "swap_columns":
            # Find a CREATE TABLE and swap first two columns
            pattern = re.compile(
                r"(CREATE\s+TABLE\s+\w+\s*\()([^,]+),\s*([^,]+)(.*?\))",
                re.IGNORECASE | re.DOTALL,
            )
            match = pattern.search(sql)
            if match:
                return pattern.sub(r"\1\3, \2\4", sql, count=1)
            return sql

        elif perturbation_type == "change_varchar_length":
            # Change a VARCHAR(100) to VARCHAR(150)
            pattern = re.compile(r"VARCHAR\s*\(\s*(\d+)\s*\)", re.IGNORECASE)
            match = pattern.search(sql)
            if match:
                old_len = int(match.group(1))
                new_len = old_len + 50
                return pattern.sub(f"VARCHAR({new_len})", sql, count=1)
            return sql

        elif perturbation_type == "add_trailing_semicolon":
            # Ensure trailing semicolon
            if not sql.rstrip().endswith(";"):
                return sql.rstrip() + ";"
            return sql

        elif perturbation_type == "remove_not_null":
            # Remove a single NOT NULL constraint
            pattern = re.compile(r"\bNOT\s+NULL\b", re.IGNORECASE)
            return pattern.sub("", sql, count=1)

        elif perturbation_type == "rename_column":
            # Rename a column by appending _modified
            pattern = re.compile(r"(\b)(\w+)(\s+(?:INTEGER|TEXT|VARCHAR|BOOLEAN|UUID|TIMESTAMP))", re.IGNORECASE)
            match = pattern.search(sql)
            if match:
                return pattern.sub(r"\1\2_modified\3", sql, count=1)
            return sql

        return sql

    def hessian_check(self, sql: str, perturbations: int = 5) -> NablaVector:
        """Second-order stability check: perturb the solution and re-measure.

        Perturbations include:
        - Swap column order in a CREATE TABLE
        - Change a VARCHAR length
        - Add a trailing semicolon
        - Remove a NOT NULL constraint
        - Rename a column

        If nabla stays near 0 under perturbation -> globally stable.
        If nabla jumps -> local vibe only.

        Args:
            sql: The SQL string to analyze.
            perturbations: Number of perturbations to apply (max 5).

        Returns:
            NablaVector with hessian_stable set and perturbation_results populated.
        """
        # First measure the original
        original_result = self.measure(sql)

        if original_result.nabla == float("inf"):
            # Cannot perturb a hallucination
            original_result.hessian_stable = False
            return original_result

        perturbation_types = [
            "swap_columns",
            "change_varchar_length",
            "add_trailing_semicolon",
            "remove_not_null",
            "rename_column",
        ]

        perturbation_results: list[dict[str, Any]] = []
        max_delta = 0.0

        for ptype in perturbation_types[:perturbations]:
            perturbed_sql = self._apply_perturbation(sql, ptype)

            # Only measure if perturbation actually changed the SQL
            if perturbed_sql != sql:
                perturbed_result = self.measure(perturbed_sql)
                delta = abs(perturbed_result.nabla - original_result.nabla)

                if perturbed_result.nabla != float("inf"):
                    max_delta = max(max_delta, delta)

                perturbation_results.append(
                    {
                        "type": ptype,
                        "original_nabla": original_result.nabla,
                        "perturbed_nabla": perturbed_result.nabla
                        if perturbed_result.nabla != float("inf")
                        else "infinity",
                        "delta": delta if perturbed_result.nabla != float("inf") else "infinity",
                        "changed": True,
                    }
                )
            else:
                perturbation_results.append(
                    {
                        "type": ptype,
                        "changed": False,
                        "reason": "Perturbation did not modify SQL",
                    }
                )

        # Stable if all deltas are < 0.1
        is_stable = max_delta < 0.1

        return NablaVector(
            nabla=original_result.nabla,
            syntax_errors=original_result.syntax_errors,
            semantic_warnings=original_result.semantic_warnings,
            tsql_residue=original_result.tsql_residue,
            statement_count=original_result.statement_count,
            valid_statement_count=original_result.valid_statement_count,
            hessian_stable=is_stable,
            perturbation_results=perturbation_results,
        )

    async def dry_run(self, sql: str, connection_string: str | None = None) -> NablaVector:
        """Execute against actual Postgres in a rolled-back transaction.

        Uses: BEGIN; <sql>; ROLLBACK; pattern to test without side effects.
        Requires asyncpg connection.

        Args:
            sql: The SQL string to test.
            connection_string: PostgreSQL connection string. If None, uses
                environment variables (PG_HOST, PG_PORT, PG_USER, PG_PASSWORD, PG_DATABASE).

        Returns:
            NablaVector with results from actual database execution.
        """
        import os

        try:
            import asyncpg
        except ImportError:
            return NablaVector(
                nabla=float("inf"),
                syntax_errors=["asyncpg not installed - cannot perform dry run"],
                statement_count=0,
                valid_statement_count=0,
            )

        # First do static analysis
        static_result = self.measure(sql)

        if static_result.nabla == float("inf"):
            return static_result

        # Build connection parameters
        if connection_string:
            conn_params = {"dsn": connection_string}
        else:
            conn_params = {
                "host": os.getenv("PG_HOST", "localhost"),
                "port": int(os.getenv("PG_PORT", "5432")),
                "database": os.getenv("PG_DATABASE", "postgres"),
                "user": os.getenv("PG_USER", "postgres"),
                "password": os.getenv("PG_PASSWORD", "password"),
            }

        conn: asyncpg.Connection | None = None
        syntax_errors: list[str] = list(static_result.syntax_errors)

        try:
            conn = await asyncpg.connect(**conn_params)

            # Start transaction
            tr = conn.transaction()
            await tr.start()

            try:
                # Execute the SQL
                statements = self._split_statements(sql)
                executed_count = 0

                for i, stmt in enumerate(statements, start=1):
                    try:
                        await conn.execute(stmt)
                        executed_count += 1
                    except asyncpg.PostgresSyntaxError as e:
                        syntax_errors.append(f"Statement {i}: PostgreSQL syntax error: {e.message}")
                    except asyncpg.UndefinedTableError as e:
                        # This is expected for dry runs that reference tables
                        # that do not exist yet - treat as semantic warning
                        static_result.semantic_warnings.append(
                            f"Statement {i}: References undefined table: {e.message}"
                        )
                        executed_count += 1  # Count as "would work" syntactically
                    except asyncpg.UndefinedColumnError as e:
                        static_result.semantic_warnings.append(
                            f"Statement {i}: References undefined column: {e.message}"
                        )
                        executed_count += 1
                    except asyncpg.PostgresError as e:
                        syntax_errors.append(f"Statement {i}: PostgreSQL error: {e.message}")

            finally:
                # Always rollback
                await tr.rollback()

        except asyncpg.InvalidCatalogNameError:
            syntax_errors.append("Database does not exist")
        except asyncpg.InvalidPasswordError:
            syntax_errors.append("Invalid database credentials")
        except asyncpg.PostgresConnectionError as e:
            syntax_errors.append(f"Connection error: {e}")
        except Exception as e:
            syntax_errors.append(f"Unexpected error during dry run: {e}")
        finally:
            if conn:
                await conn.close()

        # Calculate nabla based on execution results
        error_count = len(syntax_errors) - len(static_result.syntax_errors)  # New errors from dry run

        if error_count == 0:
            nabla = 0.0
        else:
            nabla = min(1.0, error_count / max(static_result.statement_count, 1))

        return NablaVector(
            nabla=nabla,
            syntax_errors=syntax_errors,
            semantic_warnings=static_result.semantic_warnings,
            tsql_residue=static_result.tsql_residue,
            statement_count=static_result.statement_count,
            valid_statement_count=static_result.valid_statement_count,
        )


def measure_gradient(sql_text: str) -> dict[str, Any]:
    """MCP-compatible entry point for the Cartographer tool.

    Returns a dict suitable for the MCP tool response format.

    Args:
        sql_text: The SQL string to analyze.

    Returns:
        Dictionary with nabla measurement and diagnostics.
    """
    sensor = NablaSensor()
    result = sensor.measure(sql_text)
    return result.to_dict()


async def measure_gradient_with_dry_run(
    sql_text: str,
    connection_string: str | None = None,
) -> dict[str, Any]:
    """MCP-compatible entry point with database validation.

    Args:
        sql_text: The SQL string to analyze.
        connection_string: Optional PostgreSQL connection string.

    Returns:
        Dictionary with nabla measurement including dry run results.
    """
    sensor = NablaSensor()
    result = await sensor.dry_run(sql_text, connection_string)
    return result.to_dict()


def measure_gradient_with_hessian(sql_text: str) -> dict[str, Any]:
    """MCP-compatible entry point with stability check.

    Args:
        sql_text: The SQL string to analyze.

    Returns:
        Dictionary with nabla measurement and Hessian stability check.
    """
    sensor = NablaSensor()
    result = sensor.hessian_check(sql_text)
    return result.to_dict()
