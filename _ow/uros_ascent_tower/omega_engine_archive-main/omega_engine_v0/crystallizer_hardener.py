"""
--- yaml
title: crystallizer_hardener
file_name: crystallizer_hardener.py
file_location: ~/anomalon/anomalon_kernel/application/services/marketing/crystallizer_hardener.py
status: Goo
invariance_level: Tier 0
logic_system: Subobject Classifier (Omega)
substrate: Python
---

Crystallizer Hardener -- Promotes noise vectors to latched Tier -1 rules.

The Crystallizer Hardener scans the hallucination registry JSON for noise
vectors that have crossed the crystallization threshold (occurrence >= 5).
When a noise vector qualifies, it is promoted to a latched Tier -1 rule
in the same JSON registry file.

This enables runtime rule injection into the TsqlToPostgresConverter
WITHOUT modifying Python source code. The converter loads latched_rules
from the JSON at initialization.

Crystallization Criteria:
    1. occurrence_count >= CRYSTALLIZE_THRESHOLD (default: 5)
    2. noise_pattern must be non-empty
    3. suggested_replacement must be non-empty
    4. The noise vector must NOT already have a latched rule with the same name

Sprint 132 -- Agent 4: The Crystallizer Hardener.
"""

from __future__ import annotations

import json
import logging
import re
from dataclasses import dataclass, field
from datetime import datetime, timezone
from pathlib import Path
from typing import Any

from anomalon_kernel.application.ports.engine_port import Engine, EngineInput, EngineOutput

logger = logging.getLogger(__name__)

CRYSTALLIZE_THRESHOLD = 5

DEFAULT_REGISTRY_PATH = Path(".anomalon/sprints/132/artifacts/hallucination_registry.json")


@dataclass(frozen=True)
class HardeningResult:
    """Result of a single noise vector hardening attempt.

    Attributes:
        noise_id: The ID of the noise vector.
        pattern_hash: The hash of the noise pattern.
        rule_name: The generated latched rule name.
        promoted: Whether the vector was successfully promoted.
        reason: Explanation of the outcome.
    """

    noise_id: int
    pattern_hash: str
    rule_name: str
    promoted: bool
    reason: str


@dataclass
class HardeningReport:
    """Report from a full hardening pass.

    Attributes:
        registry_path: Path to the registry file.
        noise_vectors_scanned: Total noise vectors examined.
        eligible_count: Vectors that met crystallization criteria.
        promoted_count: Vectors successfully promoted to latched rules.
        skipped_count: Vectors skipped (already latched or invalid).
        results: Per-vector results.
        registry_written: Whether the registry was updated on disk.
    """

    registry_path: str
    noise_vectors_scanned: int
    eligible_count: int
    promoted_count: int
    skipped_count: int
    results: list[HardeningResult] = field(default_factory=list)
    registry_written: bool = False

    def to_dict(self) -> dict[str, Any]:
        """Convert report to dictionary."""
        return {
            "registry_path": self.registry_path,
            "noise_vectors_scanned": self.noise_vectors_scanned,
            "eligible_count": self.eligible_count,
            "promoted_count": self.promoted_count,
            "skipped_count": self.skipped_count,
            "results": [
                {
                    "noise_id": r.noise_id,
                    "pattern_hash": r.pattern_hash,
                    "rule_name": r.rule_name,
                    "promoted": r.promoted,
                    "reason": r.reason,
                }
                for r in self.results
            ],
            "registry_written": self.registry_written,
        }


def generate_rule_name(noise_pattern: str) -> str:
    """Generate a deterministic rule name from a noise pattern.

    Converts pattern to a sanitised snake_case identifier:
        "GETDATE()" -> "tier_minus_1_getdate"
        "ISNULL(expr, default)" -> "tier_minus_1_isnull_expr_default"
    """
    sanitised = re.sub(r"[^a-zA-Z0-9]+", "_", noise_pattern.lower()).strip("_")
    if len(sanitised) > 50:
        sanitised = sanitised[:50].rstrip("_")
    return f"tier_minus_1_{sanitised}"


def build_regex_pattern(noise_pattern: str) -> str | None:
    """Build a regex pattern string from a noise pattern.

    Attempts to create a valid regex. Returns None if the pattern
    cannot be safely converted.
    """
    # Common T-SQL function patterns: FUNCNAME()
    func_match = re.match(r"^([A-Z_]+)\s*\(", noise_pattern.strip())
    if func_match:
        func_name = func_match.group(1)
        return rf"\b{func_name}\s*\("

    # Bare identifier patterns
    bare_match = re.match(r"^([A-Z_]+)$", noise_pattern.strip())
    if bare_match:
        return rf"\b{bare_match.group(1)}\b"

    # Fallback: try to escape the pattern as a literal
    try:
        escaped = re.escape(noise_pattern)
        re.compile(escaped)
        return escaped
    except re.error:
        return None


def load_registry(path: Path) -> dict[str, Any]:
    """Load the hallucination registry from disk.

    Returns:
        Registry dict with 'noise_vectors' and 'latched_rules' keys.
    """
    if not path.exists():
        return {
            "_schema_version": "2.0.0",
            "_description": "Hallucination Registry",
            "noise_vectors": [],
            "latched_rules": [],
        }

    raw = json.loads(path.read_text(encoding="utf-8"))
    if isinstance(raw, dict):
        return raw
    return {
        "_schema_version": "2.0.0",
        "noise_vectors": raw if isinstance(raw, list) else [],
        "latched_rules": [],
    }


def save_registry(registry: dict[str, Any], path: Path) -> None:
    """Write the registry back to disk with pretty formatting."""
    path.parent.mkdir(parents=True, exist_ok=True)
    with open(path, "w", encoding="utf-8") as f:
        json.dump(registry, f, indent=2, ensure_ascii=False)
        f.write("\n")


def harden_registry(
    registry: dict[str, Any],
    threshold: int = CRYSTALLIZE_THRESHOLD,
    dry_run: bool = False,
) -> tuple[dict[str, Any], HardeningReport]:
    """Scan noise vectors and promote eligible ones to latched rules.

    Args:
        registry: The loaded registry dict.
        threshold: Minimum occurrence_count for promotion.
        dry_run: If True, compute results but don't modify the registry.

    Returns:
        (updated_registry, report)
    """
    noise_vectors = registry.get("noise_vectors", [])
    latched_rules = registry.get("latched_rules", [])

    # Index existing latched rule names for fast lookup
    existing_names: set[str] = {r.get("rule_name", "") for r in latched_rules}
    existing_hashes: set[str] = {r.get("source_hash", "") for r in latched_rules}

    report = HardeningReport(
        registry_path="",
        noise_vectors_scanned=len(noise_vectors),
        eligible_count=0,
        promoted_count=0,
        skipped_count=0,
    )

    for nv in noise_vectors:
        noise_id = nv.get("id", 0)
        pattern_hash = nv.get("pattern_hash", "")
        noise_pattern = nv.get("noise_pattern", "")
        replacement = nv.get("suggested_replacement", "")
        occurrence_count = nv.get("occurrence_count", 0)
        source_tier = nv.get("source_tier", 0)
        crystallized = nv.get("crystallized", False)

        rule_name = generate_rule_name(noise_pattern)

        # Check crystallization criteria
        if occurrence_count < threshold and not crystallized:
            continue

        report.eligible_count += 1

        # Skip if already latched
        if rule_name in existing_names or pattern_hash in existing_hashes:
            report.skipped_count += 1
            report.results.append(
                HardeningResult(
                    noise_id=noise_id,
                    pattern_hash=pattern_hash,
                    rule_name=rule_name,
                    promoted=False,
                    reason=f"Already latched as '{rule_name}'",
                )
            )
            continue

        # Skip if pattern or replacement is empty
        if not noise_pattern.strip() or not replacement.strip():
            report.skipped_count += 1
            report.results.append(
                HardeningResult(
                    noise_id=noise_id,
                    pattern_hash=pattern_hash,
                    rule_name=rule_name,
                    promoted=False,
                    reason="Empty pattern or replacement",
                )
            )
            continue

        # Build regex
        regex_str = build_regex_pattern(noise_pattern)
        if regex_str is None:
            report.skipped_count += 1
            report.results.append(
                HardeningResult(
                    noise_id=noise_id,
                    pattern_hash=pattern_hash,
                    rule_name=rule_name,
                    promoted=False,
                    reason=f"Cannot build regex from pattern: {noise_pattern}",
                )
            )
            continue

        # Validate the regex compiles
        try:
            re.compile(regex_str, re.IGNORECASE)
        except re.error as e:
            report.skipped_count += 1
            report.results.append(
                HardeningResult(
                    noise_id=noise_id,
                    pattern_hash=pattern_hash,
                    rule_name=rule_name,
                    promoted=False,
                    reason=f"Invalid regex: {e}",
                )
            )
            continue

        # Promote to latched rule
        new_rule = {
            "rule_name": rule_name,
            "pattern": regex_str,
            "replacement": replacement,
            "nabla": 0.0,  # Tier -1 = deterministic after crystallization
            "source_hash": pattern_hash,
            "source_tier": source_tier,
            "occurrence_count_at_latch": occurrence_count,
            "nabla_at_validation": 0.0,
            "latched_at": datetime.now(timezone.utc).isoformat(),
            "validated_by": "crystallizer_hardener",
        }

        if not dry_run:
            latched_rules.append(new_rule)
            existing_names.add(rule_name)
            existing_hashes.add(pattern_hash)

            # Mark the noise vector as crystallized
            nv["crystallized"] = True
            nv["crystallized_rule_name"] = rule_name

        report.promoted_count += 1
        report.results.append(
            HardeningResult(
                noise_id=noise_id,
                pattern_hash=pattern_hash,
                rule_name=rule_name,
                promoted=True,
                reason="Promoted to Tier -1 latched rule",
            )
        )

    if not dry_run:
        registry["latched_rules"] = latched_rules

    return registry, report


class CrystallizerHardenerEngine(Engine):
    """Engine that auto-promotes noise vectors to latched rules.

    Input content format:
        {
            "registry_path": str,          # optional, path to registry JSON
            "threshold": int,              # optional, override crystallize threshold
            "dry_run": bool,               # optional, default False
        }

    Output result format:
        {
            "report": <HardeningReport as dict>,
        }
    """

    name = "crystallizer_hardener"

    async def process(self, input: EngineInput) -> EngineOutput:
        """Run the hardening pass."""
        content = input.content
        if not isinstance(content, dict):
            return EngineOutput.failure(input.request_id, "content must be a dict")

        registry_path = Path(content.get("registry_path", str(DEFAULT_REGISTRY_PATH)))
        threshold = int(content.get("threshold", CRYSTALLIZE_THRESHOLD))
        dry_run = bool(content.get("dry_run", False))

        # Load registry
        registry = load_registry(registry_path)

        # Run hardening
        updated_registry, report = harden_registry(
            registry=registry,
            threshold=threshold,
            dry_run=dry_run,
        )
        report.registry_path = str(registry_path)

        # Write back if not dry run and promotions occurred
        if not dry_run and report.promoted_count > 0:
            save_registry(updated_registry, registry_path)
            report.registry_written = True
            logger.info(
                "Crystallizer Hardener: Promoted %d rule(s), written to %s",
                report.promoted_count,
                registry_path,
            )

        return EngineOutput(
            request_id=input.request_id,
            result={"report": report.to_dict()},
            metadata={
                "engine": self.name,
                "promoted": report.promoted_count,
                "skipped": report.skipped_count,
            },
            success=True,
        )
