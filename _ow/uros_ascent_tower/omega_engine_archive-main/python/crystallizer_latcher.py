"""
--- yaml
title: crystallizer_latcher
file_name: crystallizer_latcher.py
file_location: ~/anomalon/anomalon_kernel/application/services/functions/migration/crystallizer_latcher.py
status: Goo
invariance_level: Tier 0
logic_system: Subobject Classifier (Omega)
substrate: Python
---

Crystallizer Latcher -- promotes Tier 2/3 resolutions to latched Tier -1 rules.

Queries the PostgreSQL ``sentinel.observations`` table for successful migration
resolutions (Tier 2/3) and, once they cross the Rule-of-5 threshold, validates
them against a live Postgres transaction via NablaSensor before upserting them
into the hallucination registry's ``latched_rules`` array.

Pipeline:
    PostgreSQL (sentinel.observations)
        -> filter Tier 2/3 successes (nabla < 0.05)
        -> aggregate by pattern_hash (count >= RULE_OF_5)
        -> NablaSensor dry_run validation
        -> upsert to hallucination_registry.json latched_rules

Sprint 132 -- STORY-132-CRYSTALLIZER-LATCHER.
"""

from __future__ import annotations

import json
import logging
import re
from dataclasses import dataclass
from datetime import datetime, timezone
from pathlib import Path
from typing import Any

from sqlalchemy import text
from sqlalchemy.engine import Engine

from backend.functions.migration.nabla_sensor import NablaSensor

logger = logging.getLogger(__name__)

# Minimum occurrences before a resolution can be latched
RULE_OF_5 = 5

# Maximum nabla allowed for a resolution to be considered "successful"
NABLA_CEILING = 0.05

# Default registry path
DEFAULT_REGISTRY_PATH = Path(".anomalon/sprints/132/artifacts/hallucination_registry.json")


@dataclass
class ResolutionCandidate:
    """A Tier 2/3 resolution candidate extracted from sentinel_observations."""

    pattern_hash: str
    noise_pattern: str
    suggested_replacement: str
    source_tier: int
    occurrence_count: int
    avg_nabla: float
    regex_pattern: str  # The regex string to compile


@dataclass
class LatchResult:
    """Result of a latch attempt for a single candidate."""

    rule_name: str
    pattern_hash: str
    latched: bool
    validation_nabla: float | None = None
    reason: str = ""


class CrystallizerLatcher:
    """Promotes recurring Tier 2/3 resolutions into latched Tier -1 rules.

    Workflow:
        1. query_candidates() -- pull high-confidence resolutions from Postgres
        2. validate_candidate() -- run NablaSensor dry_run on each candidate
        3. latch() -- upsert validated rules into the JSON registry
        4. run() -- full pipeline: query -> validate -> latch
    """

    # Known T-SQL -> PostgreSQL function mappings for regex synthesis
    KNOWN_PATTERNS: dict[str, tuple[str, str]] = {
        "GETDATE()": (r"\bGETDATE\s*\(\)", "NOW()"),
        "NEWID()": (r"\bNEWID\s*\(\)", "gen_random_uuid()"),
        "ISNULL": (r"\bISNULL\s*\(", "COALESCE("),
        "SCOPE_IDENTITY()": (r"\bSCOPE_IDENTITY\s*\(\)", "lastval()"),
        "@@IDENTITY": (r"@@IDENTITY\b", "lastval()"),
        "@@ROWCOUNT": (r"@@ROWCOUNT\b", "ROW_COUNT"),
        "CHARINDEX": (r"\bCHARINDEX\s*\(", "POSITION("),
        "LEN(": (r"\bLEN\s*\(", "LENGTH("),
        "DATALENGTH(": (r"\bDATALENGTH\s*\(", "OCTET_LENGTH("),
        "GETUTCDATE()": (r"\bGETUTCDATE\s*\(\)", "NOW() AT TIME ZONE 'UTC'"),
        "SYSDATETIME()": (r"\bSYSDATETIME\s*\(\)", "NOW()"),
        "SYSUTCDATETIME()": (r"\bSYSUTCDATETIME\s*\(\)", "NOW() AT TIME ZONE 'UTC'"),
        "CONVERT(": (r"\bCONVERT\s*\(", "CAST("),
        "PRINT ": (r"\bPRINT\s+", "RAISE NOTICE "),
        "RAISERROR": (r"\bRAISERROR\s*\(", "RAISE EXCEPTION USING MESSAGE = ("),
    }

    def __init__(
        self,
        engine: Engine,
        registry_path: Path | None = None,
        rule_of_5: int = RULE_OF_5,
        nabla_ceiling: float = NABLA_CEILING,
    ) -> None:
        self._engine = engine
        self._registry_path = registry_path or DEFAULT_REGISTRY_PATH
        self._rule_of_5 = rule_of_5
        self._nabla_ceiling = nabla_ceiling
        self._sensor = NablaSensor()

    # ------------------------------------------------------------------ #
    # Step 1: Query PostgreSQL for Tier 2/3 resolution candidates
    # ------------------------------------------------------------------ #

    def query_candidates(self) -> list[ResolutionCandidate]:
        """Query sentinel.observations for Tier 2/3 resolutions that cross Rule-of-5.

        Looks for observation records where:
        - observation_type = 'complete'
        - subject_type = 'migration_resolution'
        - details->>'source_tier' in (2, 3)
        - details->>'nabla' < nabla_ceiling
        - grouped by pattern_hash with count >= rule_of_5

        Returns:
            List of ResolutionCandidate objects ready for validation.
        """
        query = text("""
            SELECT
                details->>'pattern_hash' AS pattern_hash,
                details->>'noise_pattern' AS noise_pattern,
                details->>'suggested_replacement' AS suggested_replacement,
                (details->>'source_tier')::int AS source_tier,
                COUNT(*) AS occurrence_count,
                AVG((details->>'nabla')::float) AS avg_nabla
            FROM sentinel.observations
            WHERE observation_type = 'complete'
              AND subject_type = 'migration_resolution'
              AND (details->>'source_tier')::int IN (2, 3)
              AND (details->>'nabla')::float < :nabla_ceiling
            GROUP BY
                details->>'pattern_hash',
                details->>'noise_pattern',
                details->>'suggested_replacement',
                (details->>'source_tier')::int
            HAVING COUNT(*) >= :rule_of_5
            ORDER BY COUNT(*) DESC
        """)

        candidates: list[ResolutionCandidate] = []

        try:
            with self._engine.connect() as conn:
                result = conn.execute(
                    query,
                    {"nabla_ceiling": self._nabla_ceiling, "rule_of_5": self._rule_of_5},
                )
                for row in result.mappings():
                    noise_pattern = row["noise_pattern"] or ""
                    regex_str = self._resolve_regex(noise_pattern)
                    if not regex_str:
                        logger.debug(
                            "No regex mapping for pattern '%s' -- skipping",
                            noise_pattern,
                        )
                        continue

                    candidates.append(
                        ResolutionCandidate(
                            pattern_hash=row["pattern_hash"],
                            noise_pattern=noise_pattern,
                            suggested_replacement=row["suggested_replacement"] or "",
                            source_tier=row["source_tier"],
                            occurrence_count=row["occurrence_count"],
                            avg_nabla=float(row["avg_nabla"]),
                            regex_pattern=regex_str,
                        )
                    )
        except Exception as e:
            logger.error("Failed to query sentinel.observations: %s", e)

        logger.info(
            "Found %d Tier 2/3 resolution candidates crossing Rule-of-%d",
            len(candidates),
            self._rule_of_5,
        )
        return candidates

    def _resolve_regex(self, noise_pattern: str) -> str:
        """Resolve a noise pattern to a validated regex string.

        Checks KNOWN_PATTERNS first, then falls back to word-boundary
        matching for simple single-token patterns.
        """
        # Check KNOWN_PATTERNS
        for known_key, (regex_str, _) in self.KNOWN_PATTERNS.items():
            if known_key.lower() in noise_pattern.lower():
                return regex_str

        # Fallback: simple word-boundary regex for single-token identifiers
        if re.fullmatch(r"[A-Za-z_]+", noise_pattern):
            return rf"\b{re.escape(noise_pattern)}\b"

        return ""

    # ------------------------------------------------------------------ #
    # Step 2: Validate candidate against live Postgres via NablaSensor
    # ------------------------------------------------------------------ #

    def validate_candidate(self, candidate: ResolutionCandidate) -> bool:
        """Validate a candidate rule by running NablaSensor on a test substitution.

        Constructs a minimal test SQL statement that exercises the replacement,
        measures its nabla, and returns True only if nabla < NABLA_CEILING.
        """
        # Build a minimal test SQL that uses the replacement
        test_sql = self._build_test_sql(candidate)
        if not test_sql:
            return False

        result = self._sensor.measure(test_sql)

        if result.nabla < self._nabla_ceiling:
            logger.info(
                "Candidate '%s' PASSED validation (nabla=%.4f)",
                candidate.noise_pattern,
                result.nabla,
            )
            return True

        logger.warning(
            "Candidate '%s' FAILED validation (nabla=%.4f > ceiling=%.4f)",
            candidate.noise_pattern,
            result.nabla,
            self._nabla_ceiling,
        )
        return False

    async def validate_candidate_dry_run(
        self, candidate: ResolutionCandidate, connection_string: str | None = None
    ) -> tuple[bool, float]:
        """Validate a candidate via NablaSensor.dry_run against live Postgres.

        Returns:
            (passed, nabla) -- whether validation passed and the measured nabla.
        """
        test_sql = self._build_test_sql(candidate)
        if not test_sql:
            return False, float("inf")

        result = await self._sensor.dry_run(test_sql, connection_string)

        passed = result.nabla < self._nabla_ceiling
        if passed:
            logger.info(
                "Candidate '%s' PASSED dry_run validation (nabla=%.4f)",
                candidate.noise_pattern,
                result.nabla,
            )
        else:
            logger.warning(
                "Candidate '%s' FAILED dry_run validation (nabla=%.4f)",
                candidate.noise_pattern,
                result.nabla,
            )
        return passed, result.nabla

    @staticmethod
    def _build_test_sql(candidate: ResolutionCandidate) -> str:
        """Build a minimal PostgreSQL test statement for a candidate rule.

        The test exercises the *replacement* (not the original T-SQL pattern)
        to confirm the output is valid PostgreSQL.
        """
        replacement = candidate.suggested_replacement.strip()
        if not replacement:
            return ""

        # For function replacements, wrap in a SELECT
        if "(" in replacement or replacement.endswith("()"):
            return f"SELECT {replacement};"

        # For type replacements or keywords, wrap in a CREATE TABLE
        if replacement.upper() in (
            "TEXT",
            "BYTEA",
            "BOOLEAN",
            "UUID",
            "TIMESTAMPTZ",
            "SMALLINT",
            "INTEGER",
            "BIGINT",
            "DOUBLE PRECISION",
            "NUMERIC(19,4)",
            "NUMERIC(10,4)",
            "REAL",
            "XML",
        ):
            return f"CREATE TABLE _latcher_test (_col {replacement});"

        # Generic: attempt a SELECT with the replacement as an expression
        return f"SELECT {replacement};"

    # ------------------------------------------------------------------ #
    # Step 3: Latch validated rules into the JSON registry
    # ------------------------------------------------------------------ #

    def latch(self, candidates: list[ResolutionCandidate]) -> list[LatchResult]:
        """Validate and upsert candidates into the registry's latched_rules array.

        Each candidate is:
        1. Validated via NablaSensor.measure() (static analysis)
        2. If valid, upserted into latched_rules with full provenance

        Returns:
            List of LatchResult objects describing what happened for each candidate.
        """
        registry = self._load_registry()
        latched_rules = registry.get("latched_rules", [])
        existing_names = {r["rule_name"] for r in latched_rules}

        results: list[LatchResult] = []
        now = datetime.now(timezone.utc).isoformat()

        for candidate in candidates:
            rule_name = self._make_rule_name(candidate.noise_pattern, candidate.suggested_replacement)

            if rule_name in existing_names:
                results.append(
                    LatchResult(
                        rule_name=rule_name,
                        pattern_hash=candidate.pattern_hash,
                        latched=False,
                        reason="Already latched",
                    )
                )
                continue

            # Validate
            if not self.validate_candidate(candidate):
                results.append(
                    LatchResult(
                        rule_name=rule_name,
                        pattern_hash=candidate.pattern_hash,
                        latched=False,
                        reason="Failed NablaSensor validation",
                    )
                )
                continue

            # Compile regex to verify it's valid
            try:
                re.compile(candidate.regex_pattern, re.IGNORECASE)
            except re.error as e:
                results.append(
                    LatchResult(
                        rule_name=rule_name,
                        pattern_hash=candidate.pattern_hash,
                        latched=False,
                        reason=f"Invalid regex: {e}",
                    )
                )
                continue

            # Upsert into latched_rules
            latched_rules.append(
                {
                    "rule_name": rule_name,
                    "pattern": candidate.regex_pattern,
                    "replacement": candidate.suggested_replacement,
                    "nabla": 0.0,
                    "source_hash": candidate.pattern_hash,
                    "source_tier": candidate.source_tier,
                    "occurrence_count_at_latch": candidate.occurrence_count,
                    "nabla_at_validation": candidate.avg_nabla,
                    "latched_at": now,
                    "validated_by": "nabla_sensor_static",
                }
            )
            existing_names.add(rule_name)

            # Also mark the noise_vector as crystallized
            self._mark_crystallized(registry, candidate.pattern_hash, rule_name)

            results.append(
                LatchResult(
                    rule_name=rule_name,
                    pattern_hash=candidate.pattern_hash,
                    latched=True,
                    validation_nabla=candidate.avg_nabla,
                )
            )

        # Save back
        registry["latched_rules"] = latched_rules
        self._save_registry(registry)

        latched_count = sum(1 for r in results if r.latched)
        logger.info(
            "Latch complete: %d/%d candidates latched into registry",
            latched_count,
            len(candidates),
        )
        return results

    async def latch_with_dry_run(
        self,
        candidates: list[ResolutionCandidate],
        connection_string: str | None = None,
    ) -> list[LatchResult]:
        """Validate via dry_run (live Postgres) and latch candidates.

        This is the gold-standard validation path -- each candidate is tested
        against a real Postgres transaction (rolled back) before latching.
        """
        registry = self._load_registry()
        latched_rules = registry.get("latched_rules", [])
        existing_names = {r["rule_name"] for r in latched_rules}

        results: list[LatchResult] = []
        now = datetime.now(timezone.utc).isoformat()

        for candidate in candidates:
            rule_name = self._make_rule_name(candidate.noise_pattern, candidate.suggested_replacement)

            if rule_name in existing_names:
                results.append(
                    LatchResult(
                        rule_name=rule_name,
                        pattern_hash=candidate.pattern_hash,
                        latched=False,
                        reason="Already latched",
                    )
                )
                continue

            passed, nabla = await self.validate_candidate_dry_run(candidate, connection_string)
            if not passed:
                results.append(
                    LatchResult(
                        rule_name=rule_name,
                        pattern_hash=candidate.pattern_hash,
                        latched=False,
                        validation_nabla=nabla,
                        reason=f"Failed dry_run validation (nabla={nabla:.4f})",
                    )
                )
                continue

            try:
                re.compile(candidate.regex_pattern, re.IGNORECASE)
            except re.error as e:
                results.append(
                    LatchResult(
                        rule_name=rule_name,
                        pattern_hash=candidate.pattern_hash,
                        latched=False,
                        reason=f"Invalid regex: {e}",
                    )
                )
                continue

            latched_rules.append(
                {
                    "rule_name": rule_name,
                    "pattern": candidate.regex_pattern,
                    "replacement": candidate.suggested_replacement,
                    "nabla": 0.0,
                    "source_hash": candidate.pattern_hash,
                    "source_tier": candidate.source_tier,
                    "occurrence_count_at_latch": candidate.occurrence_count,
                    "nabla_at_validation": nabla,
                    "latched_at": now,
                    "validated_by": "nabla_sensor_dry_run",
                }
            )
            existing_names.add(rule_name)
            self._mark_crystallized(registry, candidate.pattern_hash, rule_name)

            results.append(
                LatchResult(
                    rule_name=rule_name,
                    pattern_hash=candidate.pattern_hash,
                    latched=True,
                    validation_nabla=nabla,
                )
            )

        registry["latched_rules"] = latched_rules
        self._save_registry(registry)

        latched_count = sum(1 for r in results if r.latched)
        logger.info(
            "Dry-run latch complete: %d/%d candidates latched",
            latched_count,
            len(candidates),
        )
        return results

    # ------------------------------------------------------------------ #
    # Step 4: Full pipeline
    # ------------------------------------------------------------------ #

    def run(self) -> dict[str, Any]:
        """Full latch pipeline: query -> validate (static) -> latch.

        Returns:
            Summary dict suitable for MCP tool response or logging.
        """
        candidates = self.query_candidates()
        if not candidates:
            return {
                "candidates_found": 0,
                "latched": 0,
                "failed": 0,
                "results": [],
            }

        results = self.latch(candidates)

        return {
            "candidates_found": len(candidates),
            "latched": sum(1 for r in results if r.latched),
            "failed": sum(1 for r in results if not r.latched),
            "results": [
                {
                    "rule_name": r.rule_name,
                    "pattern_hash": r.pattern_hash,
                    "latched": r.latched,
                    "validation_nabla": r.validation_nabla,
                    "reason": r.reason,
                }
                for r in results
            ],
        }

    async def run_with_dry_run(self, connection_string: str | None = None) -> dict[str, Any]:
        """Full latch pipeline with dry_run validation against live Postgres.

        Returns:
            Summary dict suitable for MCP tool response or logging.
        """
        candidates = self.query_candidates()
        if not candidates:
            return {
                "candidates_found": 0,
                "latched": 0,
                "failed": 0,
                "results": [],
            }

        results = await self.latch_with_dry_run(candidates, connection_string)

        return {
            "candidates_found": len(candidates),
            "latched": sum(1 for r in results if r.latched),
            "failed": sum(1 for r in results if not r.latched),
            "results": [
                {
                    "rule_name": r.rule_name,
                    "pattern_hash": r.pattern_hash,
                    "latched": r.latched,
                    "validation_nabla": r.validation_nabla,
                    "reason": r.reason,
                }
                for r in results
            ],
        }

    # ------------------------------------------------------------------ #
    # Registry I/O (v2 format)
    # ------------------------------------------------------------------ #

    def _load_registry(self) -> dict[str, Any]:
        """Load the v2-format registry from disk."""
        if not self._registry_path.exists():
            return {
                "_schema_version": "2.0.0",
                "_description": (
                    "Hallucination Registry -- stores observed noise vectors "
                    "and latched deterministic rules for runtime injection "
                    "into TsqlToPostgresConverter."
                ),
                "noise_vectors": [],
                "latched_rules": [],
            }

        try:
            raw = json.loads(self._registry_path.read_text(encoding="utf-8"))
        except (json.JSONDecodeError, OSError) as e:
            logger.warning("Failed to load registry: %s", e)
            return {
                "_schema_version": "2.0.0",
                "_description": "Hallucination Registry (recovered after load failure).",
                "noise_vectors": [],
                "latched_rules": [],
            }

        # Handle v1 format (flat array) -> upgrade to v2
        if isinstance(raw, list):
            noise_vectors = [entry for entry in raw if isinstance(entry, dict) and "_schema_version" not in entry]
            return {
                "_schema_version": "2.0.0",
                "_description": "Hallucination Registry (upgraded from v1).",
                "noise_vectors": noise_vectors,
                "latched_rules": [],
            }

        return raw

    def _save_registry(self, registry: dict[str, Any]) -> None:
        """Persist registry to disk."""
        self._registry_path.parent.mkdir(parents=True, exist_ok=True)
        self._registry_path.write_text(
            json.dumps(registry, indent=2, default=str) + "\n",
            encoding="utf-8",
        )

    @staticmethod
    def _mark_crystallized(registry: dict[str, Any], pattern_hash: str, rule_name: str) -> None:
        """Mark a noise_vector entry as crystallized in the registry."""
        for entry in registry.get("noise_vectors", []):
            if entry.get("pattern_hash") == pattern_hash:
                entry["crystallized"] = True
                entry["crystallized_rule_name"] = rule_name

    @staticmethod
    def _make_rule_name(noise: str, replacement: str) -> str:
        """Generate a converter-compatible rule name."""
        noise_clean = re.sub(r"[^a-z0-9]", "_", noise.lower()).strip("_")
        repl_clean = re.sub(r"[^a-z0-9]", "_", replacement.lower()).strip("_")
        return f"tier_minus_1_{noise_clean}_to_{repl_clean}"
