"""
--- yaml
title: hallucination_guard
file_name: hallucination_guard.py
file_location: ~/anomalon/anomalon_kernel/application/services/functions/migration/hallucination_guard.py
status: Goo
invariance_level: Tier 0
logic_system: Subobject Classifier (Omega)
substrate: Python
---

HallucinationGuard -- Vector Space Anomaly Detector and Tier -1 Lambda Factory.

Detects LLM-generated SQL noise by measuring Nabla (gradient distance from valid
PostgreSQL). When a solution's Nabla exceeds the anomaly threshold, the specific
syntax patterns are logged as "Noise Vectors" to the hallucination registry.

The Crystallizer write-side then reads crystallized patterns (occurrence_count >= 5)
and synthesizes deterministic regex rules ("Tier -1 Lambdas") that can be injected
into TsqlToPostgresConverter.

Pipeline:
    LLM output -> NablaSensor.measure() -> HallucinationGuard.scan()
                                           |-> high Nabla? -> log Noise Vector to registry
                                           |-> crystallized? -> generate Tier -1 Lambda
                                                                -> inject into converter

Sprint 132 -- STORY-132-CRYSTALLIZER.
"""

from __future__ import annotations

import hashlib
import json
import logging
import os
import re
from dataclasses import dataclass, field
from datetime import datetime, timezone
from pathlib import Path
from typing import Any

from backend.functions.migration.nabla_sensor import NablaSensor, NablaVector

logger = logging.getLogger(__name__)

# Nabla threshold above which a solution is flagged as anomalous
ANOMALY_THRESHOLD = 0.2

# Minimum occurrences before a noise vector crystallizes into a Tier -1 Lambda
CRYSTALLIZE_THRESHOLD = 5

# Default registry directory (OS-specific cache/data location)
_DEFAULT_REGISTRY_DIR = Path(
    os.environ.get(
        "ANOMALON_DATA_DIR",
        str(Path.home() / ".anomalon" / "data"),
    )
)


@dataclass
class NoiseVector:
    """A detected anomaly in LLM-generated SQL."""

    pattern_hash: str
    category: str  # phantom_api | syntax_bleed | type_hallucination | tsql_residue | non_sql_output
    noise_pattern: str
    suggested_replacement: str
    nabla_at_detection: float
    tsql_residue_names: list[str] = field(default_factory=list)
    source_tier: int = 2
    occurrence_count: int = 1
    crystallized: bool = False
    crystallized_rule_name: str | None = None
    first_seen: str = ""
    last_seen: str = ""

    def to_dict(self) -> dict[str, Any]:
        return {
            "pattern_hash": self.pattern_hash,
            "category": self.category,
            "noise_pattern": self.noise_pattern,
            "suggested_replacement": self.suggested_replacement,
            "nabla_at_detection": self.nabla_at_detection,
            "tsql_residue_names": self.tsql_residue_names,
            "source_tier": self.source_tier,
            "occurrence_count": self.occurrence_count,
            "crystallized": self.crystallized,
            "crystallized_rule_name": self.crystallized_rule_name,
            "first_seen": self.first_seen,
            "last_seen": self.last_seen,
        }


@dataclass
class TierMinusOneLambda:
    """A deterministic regex rule synthesized from a crystallized noise vector.

    This is the output of the Crystallizer write-side -- a rule ready to be
    injected into TsqlToPostgresConverter._rules.
    """

    rule_name: str
    pattern: re.Pattern[str]
    replacement: str
    nabla: float  # Always 0.0 for Tier -1 (deterministic by definition)
    source_hash: str  # Pattern hash from the noise vector that spawned this rule

    def as_converter_tuple(self) -> tuple[str, re.Pattern[str], str, float]:
        """Return the (name, pattern, replacement, nabla) tuple for the converter."""
        return (self.rule_name, self.pattern, self.replacement, self.nabla)


# Known T-SQL -> PostgreSQL function replacements.
# These are the "collapse dimensions" the Crystallizer can synthesize into Lambdas.
KNOWN_FUNCTION_REPLACEMENTS: dict[str, tuple[str, str]] = {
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
    "TOP ": (r"\bTOP\s+(\d+)\b", r"/* TOP \1 -> use LIMIT \1 at end */"),
    "PRINT ": (r"\bPRINT\s+", "RAISE NOTICE "),
    "RAISERROR": (r"\bRAISERROR\s*\(", "RAISE EXCEPTION USING MESSAGE = ("),
}


class HallucinationGuard:
    """Vector Space Anomaly Detector for LLM-generated SQL.

    Workflow:
        1. scan() -- Measure Nabla, extract noise vectors from high-Nabla output
        2. log_to_registry() -- Persist noise vectors to the JSON registry
        3. crystallize() -- Read registry, generate Tier -1 Lambdas from recurring patterns
        4. inject_rules() -- Load Tier -1 Lambdas into a TsqlToPostgresConverter instance
    """

    def __init__(
        self,
        registry_path: Path | None = None,
        anomaly_threshold: float = ANOMALY_THRESHOLD,
        crystallize_threshold: int = CRYSTALLIZE_THRESHOLD,
    ) -> None:
        self._sensor = NablaSensor()
        self._anomaly_threshold = anomaly_threshold
        self._crystallize_threshold = crystallize_threshold
        self._registry_path = registry_path or _DEFAULT_REGISTRY_DIR / "hallucination_registry.json"
        self._registry: list[dict[str, Any]] = []
        self._load_registry()

    # ------------------------------------------------------------------ #
    # Registry I/O
    # ------------------------------------------------------------------ #

    def _load_registry(self) -> None:
        """Load the registry from disk. Creates empty list if missing/corrupt.

        Supports both v1 (flat array) and v2 (object with noise_vectors key) formats.
        """
        if self._registry_path.exists():
            try:
                raw = json.loads(self._registry_path.read_text(encoding="utf-8"))
                if isinstance(raw, dict):
                    # v2 format: object with noise_vectors key
                    self._registry = raw.get("noise_vectors", [])
                elif isinstance(raw, list):
                    # v1 format: flat array, filter out schema header
                    self._registry = [
                        entry for entry in raw if isinstance(entry, dict) and "_schema_version" not in entry
                    ]
                else:
                    self._registry = []
            except (json.JSONDecodeError, OSError) as e:
                logger.warning("Failed to load hallucination registry: %s", e)
                self._registry = []
        else:
            self._registry = []

    def _save_registry(self) -> None:
        """Persist registry to disk in v2 format, preserving latched_rules."""
        self._registry_path.parent.mkdir(parents=True, exist_ok=True)

        # Load existing file to preserve latched_rules if present
        existing_latched: list[dict[str, Any]] = []
        if self._registry_path.exists():
            try:
                raw = json.loads(self._registry_path.read_text(encoding="utf-8"))
                if isinstance(raw, dict):
                    existing_latched = raw.get("latched_rules", [])
            except (json.JSONDecodeError, OSError):
                logger.warning(
                    "Failed to read existing registry at %s, starting fresh",
                    self._registry_path,
                )

        output = {
            "_schema_version": "2.0.0",
            "_description": (
                "Hallucination Registry -- stores observed noise vectors "
                "and latched deterministic rules for runtime injection "
                "into TsqlToPostgresConverter."
            ),
            "noise_vectors": self._registry,
            "latched_rules": existing_latched,
        }
        self._registry_path.write_text(
            json.dumps(output, indent=2, default=str) + "\n",
            encoding="utf-8",
        )

    @staticmethod
    def _hash_pattern(text: str) -> str:
        """SHA-256 hash of normalized noise pattern text."""
        normalized = " ".join(text.strip().lower().split())
        return hashlib.sha256(normalized.encode("utf-8")).hexdigest()[:16]

    # ------------------------------------------------------------------ #
    # Scan -- Vector Space Anomaly Detection
    # ------------------------------------------------------------------ #

    def scan(self, sql: str, source_tier: int = 2) -> tuple[NablaVector, list[NoiseVector]]:
        """Measure a SQL candidate and extract noise vectors if anomalous.

        Args:
            sql: The SQL string produced by an LLM or converter.
            source_tier: Which tier produced this output (0-3).

        Returns:
            (nabla_vector, noise_vectors) -- the measurement and any detected anomalies.
        """
        nabla = self._sensor.measure(sql)
        noise_vectors: list[NoiseVector] = []

        if nabla.nabla <= self._anomaly_threshold and not nabla.tsql_residue:
            # Clean output -- no noise vectors
            return nabla, noise_vectors

        now = datetime.now(timezone.utc).isoformat()

        # Extract noise vectors from T-SQL residue
        for residue_name in nabla.tsql_residue:
            nv = self._residue_to_noise_vector(residue_name, nabla.nabla, source_tier, now)
            if nv:
                noise_vectors.append(nv)

        # Extract noise from syntax errors that indicate hallucination
        if nabla.nabla == float("inf"):
            noise_vectors.append(
                NoiseVector(
                    pattern_hash=self._hash_pattern("non_sql_hallucination"),
                    category="non_sql_output",
                    noise_pattern="Full output is not SQL",
                    suggested_replacement="",
                    nabla_at_detection=float("inf"),
                    source_tier=source_tier,
                    first_seen=now,
                    last_seen=now,
                )
            )

        return nabla, noise_vectors

    def _residue_to_noise_vector(
        self, residue_name: str, nabla_score: float, source_tier: int, timestamp: str
    ) -> NoiseVector | None:
        """Convert a NablaSensor residue name into a typed NoiseVector."""
        # Map residue names to categories and known replacements
        for known_pattern, (_regex_str, replacement) in KNOWN_FUNCTION_REPLACEMENTS.items():
            if known_pattern.lower() in residue_name.lower():
                return NoiseVector(
                    pattern_hash=self._hash_pattern(known_pattern),
                    category="syntax_bleed" if "(" in known_pattern else "tsql_residue",
                    noise_pattern=known_pattern,
                    suggested_replacement=replacement,
                    nabla_at_detection=nabla_score,
                    tsql_residue_names=[residue_name],
                    source_tier=source_tier,
                    first_seen=timestamp,
                    last_seen=timestamp,
                )

        # Generic T-SQL residue without a known replacement
        return NoiseVector(
            pattern_hash=self._hash_pattern(residue_name),
            category="tsql_residue",
            noise_pattern=residue_name,
            suggested_replacement="",
            nabla_at_detection=nabla_score,
            tsql_residue_names=[residue_name],
            source_tier=source_tier,
            first_seen=timestamp,
            last_seen=timestamp,
        )

    # ------------------------------------------------------------------ #
    # Log -- Persist noise vectors to registry
    # ------------------------------------------------------------------ #

    def log_to_registry(self, noise_vectors: list[NoiseVector]) -> int:
        """Upsert noise vectors into the registry (increment occurrence_count on match).

        Returns the number of new entries added (vs. updated).
        """
        new_count = 0
        now = datetime.now(timezone.utc).isoformat()

        for nv in noise_vectors:
            existing = self._find_by_hash(nv.pattern_hash)
            if existing is not None:
                existing["occurrence_count"] = existing.get("occurrence_count", 1) + 1
                existing["last_seen"] = now
                if nv.nabla_at_detection != float("inf"):
                    existing["nabla_at_detection"] = nv.nabla_at_detection
            else:
                next_id = max((e.get("id", 0) for e in self._registry), default=0) + 1
                entry = {
                    "id": next_id,
                    **nv.to_dict(),
                    "first_seen": now,
                    "last_seen": now,
                }
                self._registry.append(entry)
                new_count += 1

        self._save_registry()
        return new_count

    def _find_by_hash(self, pattern_hash: str) -> dict[str, Any] | None:
        for entry in self._registry:
            if entry.get("pattern_hash") == pattern_hash:
                return entry
        return None

    # ------------------------------------------------------------------ #
    # Crystallize -- Generate Tier -1 Lambdas from recurring patterns
    # ------------------------------------------------------------------ #

    def crystallize(self) -> list[TierMinusOneLambda]:
        """Read registry and generate Tier -1 Lambdas for patterns that recur >= threshold.

        Only generates lambdas for entries that:
        1. Have occurrence_count >= crystallize_threshold
        2. Are NOT already marked as crystallized
        3. Have a non-empty suggested_replacement OR match a KNOWN_FUNCTION_REPLACEMENT

        Returns list of newly crystallized lambdas. Also marks registry entries
        as crystallized and saves to disk.
        """
        lambdas: list[TierMinusOneLambda] = []

        for entry in self._registry:
            if entry.get("crystallized", False):
                continue
            if entry.get("occurrence_count", 0) < self._crystallize_threshold:
                continue

            lam = self._synthesize_lambda(entry)
            if lam is not None:
                lambdas.append(lam)
                entry["crystallized"] = True
                entry["crystallized_rule_name"] = lam.rule_name

        if lambdas:
            self._save_registry()
            logger.info(
                "Crystallized %d new Tier -1 Lambda(s): %s",
                len(lambdas),
                [lam.rule_name for lam in lambdas],
            )

        return lambdas

    def _synthesize_lambda(self, entry: dict[str, Any]) -> TierMinusOneLambda | None:
        """Attempt to synthesize a deterministic regex rule from a registry entry."""
        noise_pattern = entry.get("noise_pattern", "")
        suggested_replacement = entry.get("suggested_replacement", "")

        if not noise_pattern:
            return None

        # Check KNOWN_FUNCTION_REPLACEMENTS for a pre-validated regex
        for known_key, (regex_str, replacement) in KNOWN_FUNCTION_REPLACEMENTS.items():
            if known_key.lower() in noise_pattern.lower():
                rule_name = self._make_rule_name(known_key, replacement)
                return TierMinusOneLambda(
                    rule_name=rule_name,
                    pattern=re.compile(regex_str, re.IGNORECASE),
                    replacement=replacement,
                    nabla=0.0,
                    source_hash=entry.get("pattern_hash", ""),
                )

        # If we have a suggested replacement but no known regex, attempt
        # to build a safe word-boundary regex from the literal noise pattern.
        # Only do this for simple single-token patterns (no parens, no spaces).
        if suggested_replacement and re.fullmatch(r"[A-Za-z_]+", noise_pattern):
            rule_name = self._make_rule_name(noise_pattern, suggested_replacement)
            return TierMinusOneLambda(
                rule_name=rule_name,
                pattern=re.compile(rf"\b{re.escape(noise_pattern)}\b", re.IGNORECASE),
                replacement=suggested_replacement,
                nabla=0.0,
                source_hash=entry.get("pattern_hash", ""),
            )

        logger.debug(
            "Cannot synthesize Tier -1 Lambda for pattern '%s' -- complex pattern requires manual rule authoring",
            noise_pattern,
        )
        return None

    @staticmethod
    def _make_rule_name(noise: str, replacement: str) -> str:
        """Generate a converter-compatible rule name from noise -> replacement."""
        noise_clean = re.sub(r"[^a-z0-9]", "_", noise.lower()).strip("_")
        repl_clean = re.sub(r"[^a-z0-9]", "_", replacement.lower()).strip("_")
        return f"tier_minus_1_{noise_clean}_to_{repl_clean}"

    # ------------------------------------------------------------------ #
    # Inject -- Load Tier -1 Lambdas into a converter instance
    # ------------------------------------------------------------------ #

    def inject_rules(self, converter: Any) -> int:
        """Inject crystallized Tier -1 Lambdas into a TsqlToPostgresConverter.

        Lambdas are prepended to the converter's rule list (highest priority).
        Duplicate rule names are skipped.

        Args:
            converter: A TsqlToPostgresConverter instance.

        Returns:
            Number of rules injected.
        """
        lambdas = self.crystallize()

        if not lambdas:
            return 0

        existing_names = {name for name, _, _, _ in converter._rules}
        injected = 0

        for lam in lambdas:
            if lam.rule_name in existing_names:
                logger.debug("Skipping duplicate rule: %s", lam.rule_name)
                continue
            # Prepend: Tier -1 rules have highest priority
            converter._rules.insert(0, lam.as_converter_tuple())
            existing_names.add(lam.rule_name)
            injected += 1

        if injected:
            logger.info("Injected %d Tier -1 Lambda(s) into converter", injected)

        return injected

    # ------------------------------------------------------------------ #
    # Metabolic Gate -- EFF enforcement
    # ------------------------------------------------------------------ #

    def check_metabolic_gate(self, nabla: NablaVector, iteration_count: int) -> bool:
        """Economic Fitness Function check.

        EFF = (1 - nabla) / max(iteration_count, 1)

        If EFF < 1.0 threshold scaled by iteration cost, the solution is rejected
        and the agent should be pruned or retried with a different tier.

        Args:
            nabla: The measurement result.
            iteration_count: Number of correction iterations so far.

        Returns:
            True if the solution passes the metabolic gate (EFF acceptable).
            False if the agent should be pruned.
        """
        if nabla.nabla == float("inf"):
            return False

        # EFF: quality-per-iteration. Diminishing returns after many iterations.
        eff = (1.0 - nabla.nabla) / max(iteration_count, 1)

        # Gate: EFF must exceed 0.1 (10% quality gain per iteration minimum)
        # After 10 iterations at nabla=0.5, EFF = 0.5/10 = 0.05 -> FAIL
        passes = eff >= 0.1
        if not passes:
            logger.warning(
                "Metabolic gate FAILED: EFF=%.3f (nabla=%.3f, iterations=%d)",
                eff,
                nabla.nabla,
                iteration_count,
            )
        return passes

    # ------------------------------------------------------------------ #
    # Lambda Factory: O(1) Boolean Predicates for all registry entries
    # ------------------------------------------------------------------ #

    def generate_all_predicates(self) -> list[TierMinusOneLambda]:
        """Generate O(1) boolean predicates (compiled regex lambdas) for EVERY entry
        in the hallucination registry, regardless of occurrence count.

        Unlike ``crystallize()`` which waits for the Rule-of-5 threshold,
        this method eagerly generates predicates for all entries that have
        a resolvable pattern. Predicates are compiled regexes -- O(1) match
        cost against any input string.

        Returns:
            List of TierMinusOneLambda objects, one per registry entry that
            can be synthesized into a deterministic rule.
        """
        predicates: list[TierMinusOneLambda] = []

        for entry in self._registry:
            lam = self._synthesize_lambda(entry)
            if lam is not None:
                predicates.append(lam)

        # Also generate predicates from latched_rules in the raw registry file
        if self._registry_path.exists():
            try:
                raw = json.loads(self._registry_path.read_text(encoding="utf-8"))
                if isinstance(raw, dict):
                    for latched in raw.get("latched_rules", []):
                        pattern_str = latched.get("pattern", "")
                        replacement = latched.get("replacement", "")
                        rule_name = latched.get("rule_name", "")
                        source_hash = latched.get("source_hash", "")

                        if not pattern_str or not rule_name:
                            continue

                        # Avoid duplicates
                        if any(p.rule_name == rule_name for p in predicates):
                            continue

                        try:
                            predicates.append(
                                TierMinusOneLambda(
                                    rule_name=rule_name,
                                    pattern=re.compile(pattern_str, re.IGNORECASE),
                                    replacement=replacement,
                                    nabla=0.0,
                                    source_hash=source_hash,
                                )
                            )
                        except re.error:
                            logger.debug(
                                "Skipping latched rule '%s' -- invalid regex",
                                rule_name,
                            )
            except (json.JSONDecodeError, OSError):
                pass

        logger.info(
            "Lambda Factory: generated %d O(1) boolean predicates from %d registry entries",
            len(predicates),
            len(self._registry),
        )
        return predicates

    def apply_all_predicates(self, sql: str) -> tuple[str, list[str]]:
        """Apply all O(1) predicates to a SQL string, returning transformed output.

        Args:
            sql: Input SQL string.

        Returns:
            (transformed_sql, applied_rule_names) -- the cleaned SQL and which
            predicates fired.
        """
        predicates = self.generate_all_predicates()
        applied: list[str] = []

        for pred in predicates:
            if pred.pattern.search(sql):
                sql = pred.pattern.sub(pred.replacement, sql)
                applied.append(pred.rule_name)

        return sql, applied

    # ------------------------------------------------------------------ #
    # Convenience: Full pipeline
    # ------------------------------------------------------------------ #

    def guard(self, sql: str, source_tier: int = 2, iteration_count: int = 1) -> dict[str, Any]:
        """Full guard pipeline: scan -> log -> crystallize -> gate check.

        Returns a summary dict suitable for MCP tool response or event spine emission.
        """
        nabla, noise_vectors = self.scan(sql, source_tier=source_tier)
        new_entries = 0
        crystallized_count = 0

        if noise_vectors:
            new_entries = self.log_to_registry(noise_vectors)
            crystallized = self.crystallize()
            crystallized_count = len(crystallized)

        passes_gate = self.check_metabolic_gate(nabla, iteration_count)

        return {
            "nabla": nabla.to_dict(),
            "noise_vectors_detected": len(noise_vectors),
            "new_registry_entries": new_entries,
            "newly_crystallized": crystallized_count,
            "passes_metabolic_gate": passes_gate,
            "anomaly_threshold": self._anomaly_threshold,
            "source_tier": source_tier,
            "iteration_count": iteration_count,
        }
