"""
--- yaml
title: embodiment
file_name: embodiment.py
file_location: ~/anomalon/anomalon_kernel/invariant/
status: Mature
invariance_level: Tier 0
logic_system: Subobject Classifier (Omega)
substrate: Python
---
"""

from __future__ import annotations

from dataclasses import dataclass
from enum import Enum
from typing import TYPE_CHECKING, Final

if TYPE_CHECKING:
    from anomalon_kernel.domain import Result

from anomalon_kernel.domain.invariants.cosmology import CosmicTier


class CognitionMode(Enum):
    """4E Cognition framework modes."""

    EMBODIED = "embodied"   # Physical state: THE_PIT, VRAM, latency
    EMBEDDED = "embedded"   # Context: tier routing, persona, temperature
    ENACTED = "enacted"     # Ritual traces: temporal contracts, witness DAG
    EXTENDED = "extended"   # Tool invocations: MCP, API calls, EventSpine
    SYSTEMIC = "systemic"   # Internal OS operations: caching, GC, logging


@dataclass(frozen=True)
class EmbodimentAnchor:
    """Maps a UROS tier to its 4E anchors."""

    tier: CosmicTier
    mode: CognitionMode
    substrate: str          # e.g. "python_deterministic", "cerebras_api"
    persistence: str        # e.g. "witness_dag", "blob_store", "event_spine"
    ritual_contract: str    # TemporalSpec name governing this tier


# Canonical UROS-to-4E mapping
TIER_EMBODIMENT: Final[dict[CosmicTier, EmbodimentAnchor]] = {
    CosmicTier.THE_PIT: EmbodimentAnchor(
        tier=CosmicTier.THE_PIT,
        mode=CognitionMode.EMBODIED,
        substrate="python_deterministic",
        persistence="witness_dag",
        ritual_contract="master_crystallization",
    ),
    CosmicTier.HELLA: EmbodimentAnchor(
        tier=CosmicTier.HELLA,
        mode=CognitionMode.EMBODIED,
        substrate="ollama_local",
        persistence="event_spine",
        ritual_contract="hella_gate_filter",
    ),
    CosmicTier.BEHEMOTH: EmbodimentAnchor(
        tier=CosmicTier.BEHEMOTH,
        mode=CognitionMode.ENACTED,
        substrate="ollama_local",
        persistence="blob_store",
        ritual_contract="monkey_expand_bound",
    ),
    CosmicTier.KOROVIEV: EmbodimentAnchor(
        tier=CosmicTier.KOROVIEV,
        mode=CognitionMode.EXTENDED,
        substrate="cerebras_api",
        persistence="event_spine",
        ritual_contract="koroviev_translate",
    ),
    CosmicTier.AZAZELLO: EmbodimentAnchor(
        tier=CosmicTier.AZAZELLO,
        mode=CognitionMode.ENACTED,
        substrate="openai_api",
        persistence="blob_store",
        ritual_contract="jester_prune_contract",
    ),
    CosmicTier.WOLAND: EmbodimentAnchor(
        tier=CosmicTier.WOLAND,
        mode=CognitionMode.EMBEDDED,
        substrate="anthropic_api",
        persistence="event_spine",
        ritual_contract="woland_orchestrate",
    ),
    CosmicTier.MARGARITA: EmbodimentAnchor(
        tier=CosmicTier.MARGARITA,
        mode=CognitionMode.EMBEDDED,
        substrate="vertex_ai",
        persistence="blob_store",
        ritual_contract="margarita_flyover",
    ),
    CosmicTier.YESHUA: EmbodimentAnchor(
        tier=CosmicTier.YESHUA,
        mode=CognitionMode.ENACTED,
        substrate="openai_o1",
        persistence="witness_dag",
        ritual_contract="yeshua_verdict",
    ),
    CosmicTier.GOD: EmbodimentAnchor(
        tier=CosmicTier.GOD,
        mode=CognitionMode.EMBODIED,
        substrate="silence",
        persistence="none",
        ritual_contract="god_silence",
    ),
    CosmicTier.ANOMALON: EmbodimentAnchor(
        tier=CosmicTier.ANOMALON,
        mode=CognitionMode.EXTENDED,
        substrate="emergent",
        persistence="blob_store",
        ritual_contract="anomalon_trace",
    ),
}

# Minimum latency floor for THE_PIT tier (deterministic Python).
PIT_FLOOR_MS: Final[float] = 4.7


def validate_embodiment() -> "Result[bool, str]":
    """Validate that TIER_EMBODIMENT is complete and all CognitionModes are used.

    Checks:
    1. Every CosmicTier member has an entry in TIER_EMBODIMENT.
    2. All four CognitionMode values appear at least once in the mapping.

    Returns Ok(True) on success, Err(description) on failure.
    """
    from anomalon_kernel.domain import Err, Ok

    # Check every CosmicTier has an entry
    missing_tiers = [t for t in CosmicTier if t not in TIER_EMBODIMENT]
    if missing_tiers:
        names = ", ".join(t.name for t in missing_tiers)
        return Err(f"Missing TIER_EMBODIMENT entries for: {names}")

    # Check all CognitionMode values are used at least once
    used_modes = {anchor.mode for anchor in TIER_EMBODIMENT.values()}
    missing_modes = [m for m in CognitionMode if m not in used_modes]
    if missing_modes:
        names = ", ".join(m.name for m in missing_modes)
        return Err(f"CognitionMode values never used in TIER_EMBODIMENT: {names}")

    return Ok(True)
