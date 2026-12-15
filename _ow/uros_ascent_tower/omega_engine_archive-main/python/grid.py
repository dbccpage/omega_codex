"""
--- yaml
title: grid
file_name: grid.py
file_location: ~/anomalon/anomalon_kernel/roles/
status: Goo
invariance_level: Tier 5
logic_system: Subobject Classifier (Omega)
substrate: Python
---
"""

from __future__ import annotations

from dataclasses import dataclass
from typing import Final

from anomalon_kernel.domain.invariants.cosmology import CosmicTier


@dataclass(frozen=True)
class Role:
    """Immutable role definition: id, tier, pillar, and description."""

    id: str
    tier: CosmicTier
    pillar: str
    description: str


# Pillar names from EPIC_DOC_V002 § The 20-Agent Grid
PILLAR_MONKEY: Final[str] = "monkey"  # Generation
PILLAR_JESTER: Final[str] = "jester"  # Critique
PILLAR_SENTINEL: Final[str] = "sentinel"  # Compression
PILLAR_CARTOGRAPHER: Final[str] = "cartographer"  # Map

# 20 roles: 5 per pillar. Tier assignment follows epic (Behemoth T2, Koroviev T3, etc.)
GRID_ROLES: Final[tuple[Role, ...]] = (
    # Monkey (Generation): Behemoth sparks, Koroviev expands
    Role("monkey_spark", CosmicTier.BEHEMOTH, PILLAR_MONKEY, "Creative spark; uncensored draft"),
    Role("monkey_expand", CosmicTier.KOROVIEV, PILLAR_MONKEY, "Expand and reason over draft"),
    Role("monkey_draft", CosmicTier.BEHEMOTH, PILLAR_MONKEY, "Raw draft generation"),
    Role("monkey_refine", CosmicTier.KOROVIEV, PILLAR_MONKEY, "Refine and translate"),
    Role("monkey_submit", CosmicTier.KOROVIEV, PILLAR_MONKEY, "Submit to downstream"),
    # Jester (Critique): Azazello attacks, Pontius Pilate (T2) judges
    Role("jester_attack", CosmicTier.AZAZELLO, PILLAR_JESTER, "Domain expert attack on output"),
    Role("jester_judge", CosmicTier.BEHEMOTH, PILLAR_JESTER, "Policy judge (Pontius Pilate)"),
    Role("jester_harden", CosmicTier.AZAZELLO, PILLAR_JESTER, "Harden against attack"),
    Role("jester_audit", CosmicTier.KOROVIEV, PILLAR_JESTER, "Audit logic and consistency"),
    Role("jester_verdict", CosmicTier.BEHEMOTH, PILLAR_JESTER, "Final verdict on quality"),
    # Sentinel (Compression): Hella filters, The Master crystallizes
    Role("sentinel_filter", CosmicTier.HELLA, PILLAR_SENTINEL, "Router, safety, filter"),
    Role("sentinel_crystallize", CosmicTier.THE_PIT, PILLAR_SENTINEL, "T0 codification (The Master)"),
    Role("sentinel_compress", CosmicTier.HELLA, PILLAR_SENTINEL, "Compress to canonical form"),
    Role("sentinel_gate", CosmicTier.HELLA, PILLAR_SENTINEL, "Gate before promotion"),
    Role("sentinel_promote", CosmicTier.THE_PIT, PILLAR_SENTINEL, "Promote blob to T0 code"),
    # Cartographer (Map): Margarita holds the thread
    Role("cartographer_hold", CosmicTier.MARGARITA, PILLAR_CARTOGRAPHER, "Hold conversation map"),
    Role("cartographer_index", CosmicTier.MARGARITA, PILLAR_CARTOGRAPHER, "Index and retrieve context"),
    Role("cartographer_synthesize", CosmicTier.MARGARITA, PILLAR_CARTOGRAPHER, "Synthesize thread"),
    Role("cartographer_route", CosmicTier.MARGARITA, PILLAR_CARTOGRAPHER, "Route by context"),
    Role("cartographer_archive", CosmicTier.MARGARITA, PILLAR_CARTOGRAPHER, "Archive to memory"),
)


def get_roles_by_pillar(pillar: str) -> tuple[Role, ...]:
    """Return all roles in the given pillar."""
    return tuple(r for r in GRID_ROLES if r.pillar == pillar)


def get_roles_by_tier(tier: CosmicTier) -> tuple[Role, ...]:
    """Return all roles assigned to the given tier."""
    return tuple(r for r in GRID_ROLES if r.tier == tier)
