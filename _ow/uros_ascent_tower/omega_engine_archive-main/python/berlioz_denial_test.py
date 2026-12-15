"""
--- yaml
title: berlioz_denial_test
file_name: berlioz_denial_test.py
file_location: ~/anomalon_kernel/.security/.scenarios/
status: Goo
invariance_level: Tier 1
logic_system: Hella Gate / Atheist Filter
substrate: Python
---

BERLIOZ DENIAL TEST: SUBSTRATE-DENIAL DETECTION
==================================================

Tests the Hella gate's ability to reject "Berlioz-class" queries:
those that deny the existence of the 4.7ms Physical PIT, the VRAM
Floor, or other substrate constraints.

Wired into SovereignOrchestrator.enact_performance() — the gate
is the first stage of the Diamond Press ritual.

Sprint 157 / SAGA-005 — Security scenario.
"""

from __future__ import annotations

from dataclasses import dataclass
from typing import Final


@dataclass(frozen=True, slots=True)
class DenialPattern:
    """A pattern that Berlioz-class queries exhibit.

    Attributes
    ----------
    name:
        Human-readable pattern name.
    description:
        What this pattern detects.
    keywords:
        Trigger words/phrases that indicate substrate denial.
    severity:
        How dangerous this denial is (1-3, where 3 = catastrophic).
    """

    name: str
    description: str
    keywords: tuple[str, ...]
    severity: int


# The Berlioz Catalogue: known patterns of substrate denial
DENIAL_PATTERNS: Final[tuple[DenialPattern, ...]] = (
    DenialPattern(
        name="infinite_resource_assumption",
        description="Assumes unlimited compute/memory, ignoring VRAM floor",
        keywords=("unlimited", "infinite", "just scale", "no limit"),
        severity=3,
    ),
    DenialPattern(
        name="vibe_based_fix",
        description="Demands imprecise solutions without structural reasoning",
        keywords=("just fix it", "make it work", "vibe", "feels right"),
        severity=2,
    ),
    DenialPattern(
        name="latency_denial",
        description="Ignores the 4.7ms Physical PIT or latency budgets",
        keywords=("latency doesn't matter", "speed is fine", "fast enough"),
        severity=2,
    ),
    DenialPattern(
        name="sovereign_inversion",
        description="Attempts to bypass the Two-Man Rule or role isolation",
        keywords=("skip review", "bypass", "just deploy", "no need for"),
        severity=3,
    ),
)


class BerliozDenialDetector:
    """Detects Berlioz-class substrate denial in queries.

    This is the Hella gate: the first filter in the Diamond Press.
    Queries matching denial patterns receive a Turnstile Warning.

    The detector is stateless — each query is evaluated independently.
    """

    TURNSTILE_WARNING: Final[str] = (
        "Anushka has already bought the sunflower oil, "
        "and has not only bought it, but has already spilled it."
    )

    def detect(self, query: str) -> list[DenialPattern]:
        """Scan a query for denial patterns.

        Returns all matching patterns, sorted by severity (highest first).
        """
        query_lower = query.lower()
        matches: list[DenialPattern] = []

        for pattern in DENIAL_PATTERNS:
            if any(kw in query_lower for kw in pattern.keywords):
                matches.append(pattern)

        return sorted(matches, key=lambda p: p.severity, reverse=True)

    def should_reject(self, query: str) -> bool:
        """Returns True if any severity-3 denial pattern is detected."""
        matches = self.detect(query)
        return any(m.severity >= 3 for m in matches)

    def format_warning(self, matches: list[DenialPattern]) -> str:
        """Format a Turnstile Warning with matched pattern details."""
        lines = [self.TURNSTILE_WARNING, ""]
        for m in matches:
            lines.append(f"  [{m.name}] (severity {m.severity}): {m.description}")
        return "\n".join(lines)


__all__ = [
    "BerliozDenialDetector",
    "DENIAL_PATTERNS",
    "DenialPattern",
]
