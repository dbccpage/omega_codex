"""
--- yaml
title: cosmology
file_name: cosmology.py
file_location: ~/anomalon/anomalon_kernel/invariant/
status: Mature
invariance_level: Tier 0
logic_system: Subobject Classifier (Omega)
substrate: Python
---
"""

from __future__ import annotations

from enum import IntEnum
from typing import Final

from anomalon_kernel.domain.invariants.errors import DaseinisationRejected


class CosmicTier(IntEnum):
    """Ten sovereign tiers. T0–T4 matter, T5 bridge, T6–T8 spirit, T9 reserved."""

    THE_PIT = 0      # Python deterministic
    HELLA = 1        # Qwen 0.5B
    BEHEMOTH = 2     # Llama 3.2 3B
    KOROVIEV = 3     # Cerebras 70B
    AZAZELLO = 4     # GPT-4o
    WOLAND = 5       # Bridge (Meta-Director)
    MARGARITA = 6    # Gemini Pro
    YESHUA = 7       # Gemini Ultra
    GOD = 8          # Reserved
    ANOMALON = 9     # Emergence (no invocation)

    @property
    def is_matter(self) -> bool:
        """T0–T4: local or cloud inference (non-bridge, non-spirit)."""
        return 0 <= self <= 4

    @property
    def is_bridge(self) -> bool:
        """T5: Woland gateway only."""
        return self == CosmicTier.WOLAND

    @property
    def is_spirit(self) -> bool:
        """T6–T8: cloud spirit tier."""
        return 6 <= self <= 8

    @property
    def is_local(self) -> bool:
        """T0 (Pit), T1 (Hella), T2 (Behemoth) run locally (Ollama/deterministic)."""
        return self in (CosmicTier.THE_PIT, CosmicTier.HELLA, CosmicTier.BEHEMOTH)

    @property
    def is_cloud(self) -> bool:
        """T3–T4, T6–T8: cloud APIs (Cerebras, OpenAI, Gemini)."""
        return self in (
            CosmicTier.KOROVIEV,
            CosmicTier.AZAZELLO,
            CosmicTier.MARGARITA,
            CosmicTier.YESHUA,
            CosmicTier.GOD,
        )

    @property
    def model_name(self) -> str:
        """Canonical model name for T1–T8; empty for T0 and T9."""
        return _TIER_MODELS.get(self, "")

    @property
    def persona(self) -> str:
        """Short persona label for logging/display."""
        return _TIER_PERSONAS.get(self, "")

    @property
    def temperature(self) -> float:
        """Default temperature for this tier."""
        return _TIER_TEMPERATURES.get(self, 0.0)


# Operational constants (tunable; not in bedrock_genesis)
_TIER_MODELS: Final[dict[CosmicTier, str]] = {
    CosmicTier.THE_PIT: "",
    CosmicTier.HELLA: "qwen:0.5b",
    CosmicTier.BEHEMOTH: "llama3.2:3b",
    CosmicTier.KOROVIEV: "llama3.1-70b",
    CosmicTier.AZAZELLO: "gpt-4o",
    CosmicTier.WOLAND: "claude-sonnet-4-20250514",
    CosmicTier.MARGARITA: "gemini-1.5-pro",
    CosmicTier.YESHUA: "gemini-1.5-ultra",
    CosmicTier.GOD: "reserved",
    CosmicTier.ANOMALON: "",
}

_TIER_PERSONAS: Final[dict[CosmicTier, str]] = {
    CosmicTier.THE_PIT: "Creator",
    CosmicTier.HELLA: "Gatekeeper",
    CosmicTier.BEHEMOTH: "Jester",
    CosmicTier.KOROVIEV: "Interpreter",
    CosmicTier.AZAZELLO: "Hitman",
    CosmicTier.WOLAND: "Sovereign",
    CosmicTier.MARGARITA: "Soul",
    CosmicTier.YESHUA: "Truth",
    CosmicTier.GOD: "Reserved",
    CosmicTier.ANOMALON: "Emergence",
}

_TIER_TEMPERATURES: Final[dict[CosmicTier, float]] = {
    CosmicTier.THE_PIT: 0.0,
    CosmicTier.HELLA: 0.2,
    CosmicTier.BEHEMOTH: 0.7,
    CosmicTier.KOROVIEV: 0.3,
    CosmicTier.AZAZELLO: 0.4,
    CosmicTier.WOLAND: 0.5,
    CosmicTier.MARGARITA: 0.4,
    CosmicTier.YESHUA: 0.2,
    CosmicTier.GOD: 0.0,
    CosmicTier.ANOMALON: 0.0,
}

_TIER_LATENCY_BUDGET_MS: Final[dict[CosmicTier, int]] = {
    CosmicTier.THE_PIT: 5,  # Ceiling of PIT_FLOOR_MS (4.7ms) from embodiment.py
    CosmicTier.HELLA: 50,
    CosmicTier.BEHEMOTH: 200,
    CosmicTier.KOROVIEV: 500,
    CosmicTier.AZAZELLO: 2_000,
    CosmicTier.WOLAND: 15_000,
    CosmicTier.MARGARITA: 5_000,
    CosmicTier.YESHUA: 20_000,
    CosmicTier.GOD: 30_000,
    CosmicTier.ANOMALON: 0,
}

# Law of Ascension: caller -> allowed target tiers. T0–T4 cannot invoke T6+.
_ACL: Final[dict[CosmicTier, frozenset[CosmicTier]]] = {
    CosmicTier.THE_PIT: frozenset({
        CosmicTier.THE_PIT, CosmicTier.HELLA, CosmicTier.BEHEMOTH,
        CosmicTier.KOROVIEV, CosmicTier.AZAZELLO,
    }),
    CosmicTier.HELLA: frozenset({
        CosmicTier.THE_PIT, CosmicTier.HELLA, CosmicTier.BEHEMOTH,
        CosmicTier.KOROVIEV, CosmicTier.AZAZELLO,
    }),
    CosmicTier.BEHEMOTH: frozenset({
        CosmicTier.THE_PIT, CosmicTier.HELLA, CosmicTier.BEHEMOTH,
        CosmicTier.KOROVIEV, CosmicTier.AZAZELLO,
    }),
    CosmicTier.KOROVIEV: frozenset({
        CosmicTier.THE_PIT, CosmicTier.HELLA, CosmicTier.BEHEMOTH,
        CosmicTier.KOROVIEV, CosmicTier.AZAZELLO,
    }),
    CosmicTier.AZAZELLO: frozenset({
        CosmicTier.THE_PIT, CosmicTier.HELLA, CosmicTier.BEHEMOTH,
        CosmicTier.KOROVIEV, CosmicTier.AZAZELLO,
    }),
    CosmicTier.WOLAND: frozenset({CosmicTier.MARGARITA, CosmicTier.YESHUA, CosmicTier.GOD}),
    CosmicTier.MARGARITA: frozenset({CosmicTier.YESHUA, CosmicTier.GOD}),
    CosmicTier.YESHUA: frozenset({CosmicTier.GOD}),
    CosmicTier.GOD: frozenset(),
    CosmicTier.ANOMALON: frozenset(),  # Anomalon as caller always fails
}


def enforce_acl(caller: CosmicTier, target: CosmicTier) -> None:
    """Enforce Law of Ascension: raise DaseinisationRejected if caller may not invoke target."""
    allowed = _ACL.get(caller, frozenset())
    if target not in allowed:
        raise DaseinisationRejected(
            code="DASEINISATION_REJECTED",
            message=f"Tier {caller.name} may not invoke {target.name}",
            context=None,
            caller_tier=caller.name,
            target_tier=target.name,
        )


def get_latency_budget_ms(tier: CosmicTier) -> int:
    """Return latency budget in milliseconds for the given tier."""
    return _TIER_LATENCY_BUDGET_MS.get(tier, 0)
