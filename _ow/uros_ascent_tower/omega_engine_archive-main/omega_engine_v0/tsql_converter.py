"""
--- yaml
title: tsql_converter
file_name: tsql_converter.py
file_location: ~/anomalon/anomalon_kernel/application/services/functions/migration/tsql_converter.py
status: Goo
invariance_level: Tier 0
logic_system: Subobject Classifier (Omega)
substrate: Python
---

Tier 0 deterministic T-SQL to PostgreSQL converter.

Applies regex-based transformations with zero LLM cost.
Tracks conversion confidence via Nabla scores.

Nabla scores:
    0.0 = deterministic/confident (trivially safe regex)
    0.1-0.3 = context-dependent transformations
    0.5+ = potentially ambiguous, may need review
    0.8+ = needs manual review
    1.0 = cannot be converted automatically
"""

from __future__ import annotations

import json
import logging
import re
from dataclasses import dataclass, field
from pathlib import Path
from typing import Any

logger = logging.getLogger(__name__)


@dataclass
class ConversionResult:
    """Result of a single regex transformation."""

    rule_name: str
    matches_found: int
    nabla: float  # 0.0 = deterministic/confident, >0 = uncertain


@dataclass
class MigrationReport:
    """Full report from Tier 0 conversion."""

    input_file: str
    output_file: str
    total_lines_input: int
    total_lines_output: int
    rules_applied: list[ConversionResult] = field(default_factory=list)
    warnings: list[str] = field(default_factory=list)
    nabla_aggregate: float = 0.0  # Weighted average of all rule nablas

    def to_dict(self) -> dict[str, Any]:
        """Convert report to dictionary."""
        return {
            "input_file": self.input_file,
            "output_file": self.output_file,
            "total_lines_input": self.total_lines_input,
            "total_lines_output": self.total_lines_output,
            "rules_applied": [
                {
                    "rule_name": r.rule_name,
                    "matches_found": r.matches_found,
                    "nabla": r.nabla,
                }
                for r in self.rules_applied
            ],
            "warnings": self.warnings,
            "nabla_aggregate": self.nabla_aggregate,
        }

    def to_json(self, path: Path) -> None:
        """Write report to JSON file."""
        with open(path, "w", encoding="utf-8") as f:
            json.dump(self.to_dict(), f, indent=2)


class TsqlToPostgresConverter:
    """Deterministic Tier 0 converter: T-SQL DDL to PostgreSQL DDL.

    Supports runtime rule injection from the hallucination registry JSON.
    Latched rules (Tier -1 Lambdas) are loaded from the registry at
    initialization and prepended to the rule list with highest priority.
    """

    # Default path to the hallucination registry with latched rules
    DEFAULT_REGISTRY_PATH = Path(".anomalon/sprints/132/artifacts/hallucination_registry.json")

    def __init__(
        self,
        registry_path: Path | None = None,
        load_registry: bool = True,
    ) -> None:
        # Each rule: (name, pattern, replacement, nabla)
        self._rules: list[tuple[str, re.Pattern[str], str | Any, float]] = []
        self._registry_path = registry_path or self.DEFAULT_REGISTRY_PATH
        self._injected_rule_names: set[str] = set()
        self._register_rules()
        if load_registry:
            self._load_latched_rules()

    def _register_rules(self) -> None:
        """Register all transformation rules as (name, pattern, replacement, nabla)."""
        # Order matters: more specific patterns should come before general ones

        # ===== REMOVAL RULES (nabla=0.0, trivially safe) =====

        # GO batch separators - remove entire line
        self._rules.append(
            (
                "remove_go_statements",
                re.compile(r"^\s*GO\s*$", re.MULTILINE | re.IGNORECASE),
                "",
                0.0,
            )
        )

        # USE [dbname]; statements
        self._rules.append(
            (
                "remove_use_statements",
                re.compile(r"^\s*USE\s+\[?\w+\]?\s*;?\s*$", re.MULTILINE | re.IGNORECASE),
                "",
                0.0,
            )
        )

        # SET ANSI_NULLS ON/OFF
        self._rules.append(
            (
                "remove_set_ansi_nulls",
                re.compile(
                    r"^\s*SET\s+ANSI_NULLS\s+(ON|OFF)\s*;?\s*$",
                    re.MULTILINE | re.IGNORECASE,
                ),
                "",
                0.0,
            )
        )

        # SET QUOTED_IDENTIFIER ON/OFF
        self._rules.append(
            (
                "remove_set_quoted_identifier",
                re.compile(
                    r"^\s*SET\s+QUOTED_IDENTIFIER\s+(ON|OFF)\s*;?\s*$",
                    re.MULTILINE | re.IGNORECASE,
                ),
                "",
                0.0,
            )
        )

        # COLLATE clauses
        self._rules.append(
            (
                "remove_collate",
                re.compile(r"\s*COLLATE\s+\w+", re.IGNORECASE),
                "",
                0.0,
            )
        )

        # WITH (PAD_INDEX = OFF, ...) storage options - multiline
        self._rules.append(
            (
                "remove_with_storage_options",
                re.compile(
                    r"\s*WITH\s*\(\s*PAD_INDEX\s*=\s*(?:ON|OFF)[^)]*\)",
                    re.IGNORECASE | re.DOTALL,
                ),
                "",
                0.0,
            )
        )

        # ON [PRIMARY] / ON [DATA] / ON "primary" / ON "data" filegroup specifications
        # Handles both bracketed and already-converted quoted forms
        self._rules.append(
            (
                "remove_on_filegroup",
                re.compile(
                    r'\s+ON\s+(?:\[\s*(?:PRIMARY|DATA)\s*\]|"(?:primary|data)")',
                    re.IGNORECASE,
                ),
                "",
                0.0,
            )
        )

        # TEXTIMAGE_ON [DATA] / TEXTIMAGE_ON "data"
        # Handles both bracketed and already-converted quoted forms
        self._rules.append(
            (
                "remove_textimage_on",
                re.compile(
                    r'\s*TEXTIMAGE_ON\s+(?:\[\s*\w+\s*\]|"\w+")',
                    re.IGNORECASE,
                ),
                "",
                0.0,
            )
        )

        # CLUSTERED keyword (PRIMARY KEY CLUSTERED -> PRIMARY KEY)
        self._rules.append(
            (
                "remove_clustered",
                re.compile(r"\bCLUSTERED\b", re.IGNORECASE),
                "",
                0.0,
            )
        )

        # NONCLUSTERED keyword
        self._rules.append(
            (
                "remove_nonclustered",
                re.compile(r"\bNONCLUSTERED\b", re.IGNORECASE),
                "",
                0.0,
            )
        )

        # ASC in PRIMARY KEY/constraint definitions (when preceded by column name)
        # Be careful: only remove when it's clearly a sort direction, not part of a name
        self._rules.append(
            (
                "remove_pk_asc",
                re.compile(r"(\]|\)|\w)\s+ASC\b(?=\s*[,\)\]])", re.IGNORECASE),
                r"\1",
                0.1,
            )
        )

        # ===== COMMENT CONVERSION (nabla=0.0) =====

        # Script date comments: /***** Object: ... Script Date ... *****/
        self._rules.append(
            (
                "convert_script_comments",
                re.compile(
                    r"/\*+\s*(Object:\s*[^*]+(?:\*(?!/)[^*]*)*)\s*\*+/",
                    re.IGNORECASE,
                ),
                r"-- \1",
                0.0,
            )
        )

        # ===== TYPE CONVERSIONS (nabla=0.0-0.1) =====
        # NOTE: Bare-word type rules use (?<!\[) negative lookbehind to avoid
        # matching inside brackets like [NVARCHAR]. Bracketed types are handled
        # separately AFTER these rules (before the bracket-to-quotes rule).

        # NVARCHAR(MAX) -> TEXT (before general NVARCHAR)
        self._rules.append(
            (
                "nvarchar_max_to_text",
                re.compile(r"(?<!\[)\bNVARCHAR\s*\(\s*MAX\s*\)", re.IGNORECASE),
                "TEXT",
                0.0,
            )
        )

        # NVARCHAR(n) -> VARCHAR(n)
        self._rules.append(
            (
                "nvarchar_to_varchar",
                re.compile(r"(?<!\[)\bNVARCHAR\s*\((\s*\d+\s*)\)", re.IGNORECASE),
                r"VARCHAR(\1)",
                0.0,
            )
        )

        # VARCHAR(MAX) -> TEXT
        self._rules.append(
            (
                "varchar_max_to_text",
                re.compile(r"(?<!\[)\bVARCHAR\s*\(\s*MAX\s*\)", re.IGNORECASE),
                "TEXT",
                0.0,
            )
        )

        # NCHAR(n) -> CHAR(n)
        self._rules.append(
            (
                "nchar_to_char",
                re.compile(r"(?<!\[)\bNCHAR\s*\((\s*\d+\s*)\)", re.IGNORECASE),
                r"CHAR(\1)",
                0.0,
            )
        )

        # NTEXT -> TEXT
        self._rules.append(
            (
                "ntext_to_text",
                re.compile(r"(?<!\[)\bNTEXT\b", re.IGNORECASE),
                "TEXT",
                0.0,
            )
        )

        # DATETIME2(7) / DATETIME2(n) -> TIMESTAMPTZ
        self._rules.append(
            (
                "datetime2_n_to_timestamptz",
                re.compile(r"(?<!\[)\bDATETIME2\s*\(\s*\d+\s*\)", re.IGNORECASE),
                "TIMESTAMPTZ",
                0.0,
            )
        )

        # DATETIME2 (without precision) -> TIMESTAMPTZ
        self._rules.append(
            (
                "datetime2_to_timestamptz",
                re.compile(r"(?<!\[)\bDATETIME2\b", re.IGNORECASE),
                "TIMESTAMPTZ",
                0.0,
            )
        )

        # DATETIME -> TIMESTAMPTZ
        self._rules.append(
            (
                "datetime_to_timestamptz",
                re.compile(r"(?<!\[)\bDATETIME\b", re.IGNORECASE),
                "TIMESTAMPTZ",
                0.0,
            )
        )

        # SMALLDATETIME -> TIMESTAMPTZ
        self._rules.append(
            (
                "smalldatetime_to_timestamptz",
                re.compile(r"(?<!\[)\bSMALLDATETIME\b", re.IGNORECASE),
                "TIMESTAMPTZ",
                0.0,
            )
        )

        # UNIQUEIDENTIFIER -> UUID
        self._rules.append(
            (
                "uniqueidentifier_to_uuid",
                re.compile(r"(?<!\[)\bUNIQUEIDENTIFIER\b", re.IGNORECASE),
                "UUID",
                0.0,
            )
        )

        # BIT -> BOOLEAN
        self._rules.append(
            (
                "bit_to_boolean",
                re.compile(r"(?<!\[)\bBIT\b", re.IGNORECASE),
                "BOOLEAN",
                0.0,
            )
        )

        # MONEY -> NUMERIC(19,4)
        self._rules.append(
            (
                "money_to_numeric",
                re.compile(r"(?<!\[)\bMONEY\b(?!\s*\()", re.IGNORECASE),
                "NUMERIC(19,4)",
                0.0,
            )
        )

        # SMALLMONEY -> NUMERIC(10,4)
        self._rules.append(
            (
                "smallmoney_to_numeric",
                re.compile(r"(?<!\[)\bSMALLMONEY\b", re.IGNORECASE),
                "NUMERIC(10,4)",
                0.0,
            )
        )

        # IMAGE -> BYTEA
        self._rules.append(
            (
                "image_to_bytea",
                re.compile(r"(?<!\[)\bIMAGE\b", re.IGNORECASE),
                "BYTEA",
                0.0,
            )
        )

        # VARBINARY(MAX) -> BYTEA
        self._rules.append(
            (
                "varbinary_max_to_bytea",
                re.compile(r"(?<!\[)\bVARBINARY\s*\(\s*MAX\s*\)", re.IGNORECASE),
                "BYTEA",
                0.1,
            )
        )

        # VARBINARY(n) -> BYTEA (Postgres doesn't have sized binary)
        self._rules.append(
            (
                "varbinary_to_bytea",
                re.compile(r"(?<!\[)\bVARBINARY\s*\(\s*\d+\s*\)", re.IGNORECASE),
                "BYTEA",
                0.1,
            )
        )

        # FLOAT -> DOUBLE PRECISION
        self._rules.append(
            (
                "float_to_double",
                re.compile(r"(?<!\[)\bFLOAT\b(?!\s*\()", re.IGNORECASE),
                "DOUBLE PRECISION",
                0.0,
            )
        )

        # FLOAT(n) where n > 24 -> DOUBLE PRECISION, else REAL
        # Simplified: treat all FLOAT(n) as DOUBLE PRECISION
        self._rules.append(
            (
                "float_n_to_double",
                re.compile(r"(?<!\[)\bFLOAT\s*\(\s*\d+\s*\)", re.IGNORECASE),
                "DOUBLE PRECISION",
                0.1,
            )
        )

        # TINYINT -> SMALLINT
        self._rules.append(
            (
                "tinyint_to_smallint",
                re.compile(r"(?<!\[)\bTINYINT\b", re.IGNORECASE),
                "SMALLINT",
                0.0,
            )
        )

        # ===== IDENTITY CONVERSION (nabla=0.1) =====

        # IDENTITY(1,1) or IDENTITY(seed, increment)
        self._rules.append(
            (
                "identity_to_generated",
                re.compile(r"\bIDENTITY\s*\(\s*\d+\s*,\s*\d+\s*\)", re.IGNORECASE),
                "GENERATED ALWAYS AS IDENTITY",
                0.1,
            )
        )

        # Plain IDENTITY without parameters
        # Use negative lookbehind to avoid matching "AS IDENTITY" from prior conversion
        self._rules.append(
            (
                "identity_plain_to_generated",
                re.compile(r"(?<!AS )\bIDENTITY\b(?!\s*\()", re.IGNORECASE),
                "GENERATED ALWAYS AS IDENTITY",
                0.1,
            )
        )

        # ===== FUNCTION CONVERSIONS (nabla=0.0-0.2) =====

        # GETUTCDATE() -> NOW() AT TIME ZONE 'UTC'
        self._rules.append(
            (
                "getutcdate_to_now_utc",
                re.compile(r"\bGETUTCDATE\s*\(\s*\)", re.IGNORECASE),
                "NOW() AT TIME ZONE 'UTC'",
                0.0,
            )
        )

        # SYSUTCDATETIME() -> NOW() AT TIME ZONE 'UTC'
        self._rules.append(
            (
                "sysutcdatetime_to_now_utc",
                re.compile(r"\bSYSUTCDATETIME\s*\(\s*\)", re.IGNORECASE),
                "NOW() AT TIME ZONE 'UTC'",
                0.0,
            )
        )

        # GETDATE() -> NOW()
        self._rules.append(
            (
                "getdate_to_now",
                re.compile(r"\bGETDATE\s*\(\s*\)", re.IGNORECASE),
                "NOW()",
                0.0,
            )
        )

        # SYSDATETIME() -> NOW()
        self._rules.append(
            (
                "sysdatetime_to_now",
                re.compile(r"\bSYSDATETIME\s*\(\s*\)", re.IGNORECASE),
                "NOW()",
                0.0,
            )
        )

        # NEWID() -> gen_random_uuid()
        self._rules.append(
            (
                "newid_to_gen_random_uuid",
                re.compile(r"\bNEWID\s*\(\s*\)", re.IGNORECASE),
                "gen_random_uuid()",
                0.0,
            )
        )

        # ISNULL(x, y) -> COALESCE(x, y)
        # This is a simplified pattern - complex nested cases may need review
        self._rules.append(
            (
                "isnull_to_coalesce",
                re.compile(r"\bISNULL\s*\(", re.IGNORECASE),
                "COALESCE(",
                0.2,
            )
        )

        # LEN(x) -> LENGTH(x)
        self._rules.append(
            (
                "len_to_length",
                re.compile(r"\bLEN\s*\(", re.IGNORECASE),
                "LENGTH(",
                0.0,
            )
        )

        # DATALENGTH(x) -> OCTET_LENGTH(x)
        self._rules.append(
            (
                "datalength_to_octet_length",
                re.compile(r"\bDATALENGTH\s*\(", re.IGNORECASE),
                "OCTET_LENGTH(",
                0.0,
            )
        )

        # ===== BRACKETED TYPE CONVERSIONS (nabla=0.0) =====
        # T-SQL wraps data types in brackets: [nvarchar](500), [int], [uniqueidentifier]
        # These MUST be handled before the general bracket-to-quotes rule.

        # [nvarchar](max) -> TEXT
        self._rules.append(
            (
                "bracketed_nvarchar_max_to_text",
                re.compile(r"\[nvarchar\]\s*\(\s*max\s*\)", re.IGNORECASE),
                "TEXT",
                0.0,
            )
        )

        # [nvarchar](n) -> VARCHAR(n)
        self._rules.append(
            (
                "bracketed_nvarchar_to_varchar",
                re.compile(r"\[nvarchar\]\s*\((\s*\d+\s*)\)", re.IGNORECASE),
                r"VARCHAR(\1)",
                0.0,
            )
        )

        # [varchar](max) -> TEXT
        self._rules.append(
            (
                "bracketed_varchar_max_to_text",
                re.compile(r"\[varchar\]\s*\(\s*max\s*\)", re.IGNORECASE),
                "TEXT",
                0.0,
            )
        )

        # [varchar](n) -> VARCHAR(n)
        self._rules.append(
            (
                "bracketed_varchar_to_varchar",
                re.compile(r"\[varchar\]\s*\((\s*\d+\s*)\)", re.IGNORECASE),
                r"VARCHAR(\1)",
                0.0,
            )
        )

        # [nchar](n) -> CHAR(n)
        self._rules.append(
            (
                "bracketed_nchar_to_char",
                re.compile(r"\[nchar\]\s*\((\s*\d+\s*)\)", re.IGNORECASE),
                r"CHAR(\1)",
                0.0,
            )
        )

        # [char](n) -> CHAR(n)
        self._rules.append(
            (
                "bracketed_char_to_char",
                re.compile(r"\[char\]\s*\((\s*\d+\s*)\)", re.IGNORECASE),
                r"CHAR(\1)",
                0.0,
            )
        )

        # [datetime2](n) -> TIMESTAMPTZ
        self._rules.append(
            (
                "bracketed_datetime2_n_to_timestamptz",
                re.compile(r"\[datetime2\]\s*\(\s*\d+\s*\)", re.IGNORECASE),
                "TIMESTAMPTZ",
                0.0,
            )
        )

        # [datetime2] -> TIMESTAMPTZ
        self._rules.append(
            (
                "bracketed_datetime2_to_timestamptz",
                re.compile(r"\[datetime2\]", re.IGNORECASE),
                "TIMESTAMPTZ",
                0.0,
            )
        )

        # [datetime] -> TIMESTAMPTZ
        self._rules.append(
            (
                "bracketed_datetime_to_timestamptz",
                re.compile(r"\[datetime\]", re.IGNORECASE),
                "TIMESTAMPTZ",
                0.0,
            )
        )

        # [uniqueidentifier] -> UUID
        self._rules.append(
            (
                "bracketed_uniqueidentifier_to_uuid",
                re.compile(r"\[uniqueidentifier\]", re.IGNORECASE),
                "UUID",
                0.0,
            )
        )

        # [bit] -> BOOLEAN
        self._rules.append(
            (
                "bracketed_bit_to_boolean",
                re.compile(r"\[bit\]", re.IGNORECASE),
                "BOOLEAN",
                0.0,
            )
        )

        # [int] -> INT
        self._rules.append(
            (
                "bracketed_int_to_int",
                re.compile(r"\[int\]", re.IGNORECASE),
                "INT",
                0.0,
            )
        )

        # [bigint] -> BIGINT
        self._rules.append(
            (
                "bracketed_bigint_to_bigint",
                re.compile(r"\[bigint\]", re.IGNORECASE),
                "BIGINT",
                0.0,
            )
        )

        # [smallint] -> SMALLINT
        self._rules.append(
            (
                "bracketed_smallint_to_smallint",
                re.compile(r"\[smallint\]", re.IGNORECASE),
                "SMALLINT",
                0.0,
            )
        )

        # [tinyint] -> SMALLINT
        self._rules.append(
            (
                "bracketed_tinyint_to_smallint",
                re.compile(r"\[tinyint\]", re.IGNORECASE),
                "SMALLINT",
                0.0,
            )
        )

        # [decimal](p, s) -> DECIMAL(p, s)
        self._rules.append(
            (
                "bracketed_decimal_to_decimal",
                re.compile(r"\[decimal\]\s*\((\s*\d+\s*,\s*\d+\s*)\)", re.IGNORECASE),
                r"DECIMAL(\1)",
                0.0,
            )
        )

        # [decimal] -> DECIMAL
        self._rules.append(
            (
                "bracketed_decimal_bare_to_decimal",
                re.compile(r"\[decimal\]", re.IGNORECASE),
                "DECIMAL",
                0.0,
            )
        )

        # [numeric](p, s) -> NUMERIC(p, s)
        self._rules.append(
            (
                "bracketed_numeric_to_numeric",
                re.compile(r"\[numeric\]\s*\((\s*\d+\s*,\s*\d+\s*)\)", re.IGNORECASE),
                r"NUMERIC(\1)",
                0.0,
            )
        )

        # [float] -> DOUBLE PRECISION
        self._rules.append(
            (
                "bracketed_float_to_double",
                re.compile(r"\[float\]", re.IGNORECASE),
                "DOUBLE PRECISION",
                0.0,
            )
        )

        # [real] -> REAL
        self._rules.append(
            (
                "bracketed_real_to_real",
                re.compile(r"\[real\]", re.IGNORECASE),
                "REAL",
                0.0,
            )
        )

        # [image] -> BYTEA
        self._rules.append(
            (
                "bracketed_image_to_bytea",
                re.compile(r"\[image\]", re.IGNORECASE),
                "BYTEA",
                0.0,
            )
        )

        # [varbinary](max) -> BYTEA
        self._rules.append(
            (
                "bracketed_varbinary_max_to_bytea",
                re.compile(r"\[varbinary\]\s*\(\s*max\s*\)", re.IGNORECASE),
                "BYTEA",
                0.0,
            )
        )

        # [varbinary](n) -> BYTEA
        self._rules.append(
            (
                "bracketed_varbinary_to_bytea",
                re.compile(r"\[varbinary\]\s*\(\s*\d+\s*\)", re.IGNORECASE),
                "BYTEA",
                0.0,
            )
        )

        # [text] -> TEXT
        self._rules.append(
            (
                "bracketed_text_to_text",
                re.compile(r"\[text\]", re.IGNORECASE),
                "TEXT",
                0.0,
            )
        )

        # [ntext] -> TEXT
        self._rules.append(
            (
                "bracketed_ntext_to_text",
                re.compile(r"\[ntext\]", re.IGNORECASE),
                "TEXT",
                0.0,
            )
        )

        # [money] -> NUMERIC(19,4)
        self._rules.append(
            (
                "bracketed_money_to_numeric",
                re.compile(r"\[money\]", re.IGNORECASE),
                "NUMERIC(19,4)",
                0.0,
            )
        )

        # [xml] -> TEXT (Postgres has XML type but TEXT is safer default)
        self._rules.append(
            (
                "bracketed_xml_to_text",
                re.compile(r"\[xml\]", re.IGNORECASE),
                "XML",
                0.0,
            )
        )

        # ===== BRACKET IDENTIFIERS (nabla=0.0) =====
        # Must come AFTER all bracketed type conversions
        # Convert [identifier] to "identifier" (lowercase)
        self._rules.append(
            (
                "brackets_to_quotes",
                re.compile(r"\[([^\]]+)\]"),
                self._lowercase_quoted_identifier,
                0.0,
            )
        )

    def _load_latched_rules(self) -> None:
        """Load latched Tier -1 rules from the JSON hallucination registry.

        Reads the ``latched_rules`` array from the registry file and prepends
        each rule to ``self._rules``.  This gives crystallized rules highest
        priority without requiring source-code modifications.

        Rules are inserted at position 0 (before all hard-coded rules) so they
        take effect first during conversion.
        """
        if not self._registry_path.exists():
            logger.debug(
                "Registry not found at %s -- skipping runtime injection",
                self._registry_path,
            )
            return

        try:
            raw = json.loads(self._registry_path.read_text(encoding="utf-8"))
        except (json.JSONDecodeError, OSError) as e:
            logger.warning("Failed to load hallucination registry: %s", e)
            return

        # v2 format: object with latched_rules key
        # v1 format: flat array (no latched_rules)
        if isinstance(raw, dict):
            latched = raw.get("latched_rules", [])
        else:
            # v1 format -- no latched_rules section
            return

        existing_names = {name for name, _, _, _ in self._rules}
        injected = 0

        for entry in latched:
            rule_name = entry.get("rule_name", "")
            pattern_str = entry.get("pattern", "")
            replacement = entry.get("replacement", "")
            nabla = entry.get("nabla", 0.0)

            if not rule_name or not pattern_str:
                continue
            if rule_name in existing_names:
                logger.debug("Skipping duplicate latched rule: %s", rule_name)
                continue

            try:
                compiled = re.compile(pattern_str, re.IGNORECASE)
            except re.error as e:
                logger.warning("Invalid regex in latched rule '%s': %s", rule_name, e)
                continue

            # Prepend: Tier -1 rules have highest priority
            self._rules.insert(0, (rule_name, compiled, replacement, nabla))
            existing_names.add(rule_name)
            self._injected_rule_names.add(rule_name)
            injected += 1

        if injected:
            logger.info("Loaded %d latched Tier -1 rule(s) from registry", injected)

    def _lowercase_quoted_identifier(self, match: re.Match[str]) -> str:
        """Convert [Identifier] to "identifier" (lowercase)."""
        return f'"{match.group(1).lower()}"'

    def _count_matches(self, pattern: re.Pattern[str], text: str) -> int:
        """Count number of matches for a pattern."""
        return len(pattern.findall(text))

    def _detect_unsupported_constructs(self, sql: str) -> list[str]:
        """Detect T-SQL constructs that cannot be auto-converted."""
        warnings = []

        # TOP n requires manual conversion to LIMIT
        top_pattern = re.compile(r"\bTOP\s+\d+\b", re.IGNORECASE)
        top_matches = top_pattern.findall(sql)
        if top_matches:
            warnings.append(
                f"Found {len(top_matches)} TOP clause(s) - requires manual conversion to LIMIT (move to end of query)"
            )

        # Stored procedures
        proc_pattern = re.compile(
            r"\b(?:CREATE|ALTER)\s+PROC(?:EDURE)?\b",
            re.IGNORECASE,
        )
        proc_matches = proc_pattern.findall(sql)
        if proc_matches:
            warnings.append(
                f"Found {len(proc_matches)} stored procedure(s) - requires manual conversion to PL/pgSQL functions"
            )

        # Triggers with T-SQL syntax
        trigger_pattern = re.compile(
            r"\bCREATE\s+TRIGGER\b.*?\bON\b",
            re.IGNORECASE | re.DOTALL,
        )
        trigger_matches = trigger_pattern.findall(sql)
        if trigger_matches:
            warnings.append(
                f"Found {len(trigger_matches)} trigger(s) - requires manual review for PostgreSQL trigger syntax"
            )

        # CURSOR declarations
        cursor_pattern = re.compile(r"\bDECLARE\s+\w+\s+CURSOR\b", re.IGNORECASE)
        cursor_matches = cursor_pattern.findall(sql)
        if cursor_matches:
            warnings.append(f"Found {len(cursor_matches)} cursor(s) - requires manual conversion")

        # MERGE statements
        merge_pattern = re.compile(r"\bMERGE\s+(?:INTO\s+)?", re.IGNORECASE)
        merge_matches = merge_pattern.findall(sql)
        if merge_matches:
            warnings.append(f"Found {len(merge_matches)} MERGE statement(s) - convert to INSERT ... ON CONFLICT")

        # CTE with UPDATE/DELETE (may need different handling)
        cte_update_pattern = re.compile(
            r"\bWITH\b.*?\bAS\b.*?\b(?:UPDATE|DELETE)\b",
            re.IGNORECASE | re.DOTALL,
        )
        if cte_update_pattern.search(sql):
            warnings.append("Found CTE with UPDATE/DELETE - verify PostgreSQL CTE semantics")

        # CROSS APPLY / OUTER APPLY
        apply_pattern = re.compile(r"\b(?:CROSS|OUTER)\s+APPLY\b", re.IGNORECASE)
        apply_matches = apply_pattern.findall(sql)
        if apply_matches:
            warnings.append(f"Found {len(apply_matches)} APPLY clause(s) - convert to LATERAL JOIN")

        # PIVOT / UNPIVOT
        pivot_pattern = re.compile(r"\b(?:PIVOT|UNPIVOT)\b", re.IGNORECASE)
        pivot_matches = pivot_pattern.findall(sql)
        if pivot_matches:
            warnings.append(
                f"Found {len(pivot_matches)} PIVOT/UNPIVOT clause(s) - requires "
                "manual conversion using crosstab or CASE expressions"
            )

        # Table variables
        table_var_pattern = re.compile(r"\bDECLARE\s+@\w+\s+TABLE\b", re.IGNORECASE)
        table_var_matches = table_var_pattern.findall(sql)
        if table_var_matches:
            warnings.append(f"Found {len(table_var_matches)} table variable(s) - convert to temp tables or CTEs")

        return warnings

    def convert_text(self, sql: str) -> tuple[str, list[ConversionResult]]:
        """Convert T-SQL text to PostgreSQL, returning (converted_sql, results)."""
        results: list[ConversionResult] = []
        converted = sql

        for name, pattern, replacement, nabla in self._rules:
            match_count = self._count_matches(pattern, converted)
            if match_count > 0:
                # Handle callable replacements (for bracket conversion)
                if callable(replacement):
                    converted = pattern.sub(replacement, converted)
                else:
                    converted = pattern.sub(replacement, converted)
                results.append(
                    ConversionResult(
                        rule_name=name,
                        matches_found=match_count,
                        nabla=nabla,
                    )
                )

        # Clean up multiple consecutive blank lines
        converted = re.sub(r"\n{3,}", "\n\n", converted)

        # Clean up trailing whitespace on lines
        converted = re.sub(r"[ \t]+$", "", converted, flags=re.MULTILINE)

        return converted, results

    def convert_file(self, input_path: Path, output_path: Path) -> MigrationReport:
        """Convert a T-SQL DDL file to PostgreSQL."""
        # Read input
        with open(input_path, encoding="utf-8") as f:
            sql = f.read()

        input_lines = len(sql.splitlines())

        # Detect unsupported constructs first
        warnings = self._detect_unsupported_constructs(sql)

        # Apply conversions
        converted, results = self.convert_text(sql)

        output_lines = len(converted.splitlines())

        # Write output
        output_path.parent.mkdir(parents=True, exist_ok=True)
        with open(output_path, "w", encoding="utf-8") as f:
            f.write(converted)

        # Calculate aggregate nabla
        if results:
            total_weight = sum(r.matches_found for r in results)
            if total_weight > 0:
                nabla_aggregate = sum(r.nabla * r.matches_found for r in results) / total_weight
            else:
                nabla_aggregate = 0.0
        else:
            nabla_aggregate = 0.0

        return MigrationReport(
            input_file=str(input_path),
            output_file=str(output_path),
            total_lines_input=input_lines,
            total_lines_output=output_lines,
            rules_applied=results,
            warnings=warnings,
            nabla_aggregate=nabla_aggregate,
        )


def main() -> None:
    """CLI entry point for standalone execution."""
    import argparse

    parser = argparse.ArgumentParser(description="Tier 0 T-SQL to PostgreSQL converter")
    parser.add_argument("input", type=Path, help="Input T-SQL file")
    parser.add_argument("output", type=Path, help="Output PostgreSQL file")
    parser.add_argument("--report", type=Path, help="Output JSON report path")
    args = parser.parse_args()

    converter = TsqlToPostgresConverter()
    report = converter.convert_file(args.input, args.output)

    if args.report:
        report.to_json(args.report)

    print(f"Converted {report.total_lines_input} -> {report.total_lines_output} lines")
    print(f"Rules applied: {len(report.rules_applied)}")
    print(f"Aggregate Nabla: {report.nabla_aggregate:.4f}")

    if report.warnings:
        print("\nWarnings:")
        for w in report.warnings:
            print(f"  - {w}")


if __name__ == "__main__":
    main()
