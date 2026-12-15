"""
--- yaml
title: visual_rules
file_name: visual_rules.py
file_location: ~/anomalon/anomalon_kernel/ui/
status: Goo
invariance_level: Tier 5
logic_system: Subobject Classifier (Omega)
substrate: Python
---

VISUAL TRIGGER RULES: CHARACTER APPEARANCE CONTRACT
=====================================================

Typed contract for when and how characters appear on screen.
The Electron/Unity renderer (Sprint 159) consumes these rules.
Sprint 157 builds the data model only.

Sprint 157 / SAGA-005 — Story Engine foundation.
"""

from __future__ import annotations

from dataclasses import dataclass
from typing import Final

from anomalon_kernel.domain.invariants.cosmology import CosmicTier


@dataclass(frozen=True, slots=True)
class CharacterTriggerRule:
    """Defines when and how a character appears on screen.

    Attributes
    ----------
    character:
        Character name (matches CosmicTier persona).
    tier:
        Which CosmicTier this character belongs to.
    trigger_event:
        Kernel event that triggers this appearance.
    screen_zone:
        Where on screen the character appears.
    z_order:
        Stacking order (higher = in front).
    duration_ms:
        How long the character remains visible.
    visual_effect:
        Entry/exit animation style.
    """

    character: str
    tier: CosmicTier
    trigger_event: str
    screen_zone: str
    z_order: int
    duration_ms: int
    visual_effect: str


TRIGGER_RULES: Final[tuple[CharacterTriggerRule, ...]] = (
    # Self-repair detection triggers
    CharacterTriggerRule(
        character="Woland",
        tier=CosmicTier.WOLAND,
        trigger_event="regression_detected",
        screen_zone="center",
        z_order=100,
        duration_ms=5000,
        visual_effect="fade_in",
    ),
    CharacterTriggerRule(
        character="Hella",
        tier=CosmicTier.HELLA,
        trigger_event="chain_break",
        screen_zone="top-left",
        z_order=90,
        duration_ms=3000,
        visual_effect="slide_right",
    ),
    CharacterTriggerRule(
        character="Behemoth",
        tier=CosmicTier.BEHEMOTH,
        trigger_event="zombie_overflow",
        screen_zone="bottom-right",
        z_order=80,
        duration_ms=4000,
        visual_effect="bounce",
    ),
    CharacterTriggerRule(
        character="Koroviev",
        tier=CosmicTier.KOROVIEV,
        trigger_event="omega_degradation",
        screen_zone="top-right",
        z_order=85,
        duration_ms=3500,
        visual_effect="slide_left",
    ),
    CharacterTriggerRule(
        character="Azazello",
        tier=CosmicTier.AZAZELLO,
        trigger_event="repair_attempted",
        screen_zone="bottom-left",
        z_order=70,
        duration_ms=2000,
        visual_effect="pulse",
    ),
    # Repair outcome triggers
    CharacterTriggerRule(
        character="Margarita",
        tier=CosmicTier.MARGARITA,
        trigger_event="repair_succeeded",
        screen_zone="center",
        z_order=95,
        duration_ms=4000,
        visual_effect="glow",
    ),
    CharacterTriggerRule(
        character="Yeshua",
        tier=CosmicTier.YESHUA,
        trigger_event="escalation",
        screen_zone="top-center",
        z_order=110,
        duration_ms=6000,
        visual_effect="fade_in",
    ),
    CharacterTriggerRule(
        character="Master",
        tier=CosmicTier.THE_PIT,
        trigger_event="crystallization_complete",
        screen_zone="center",
        z_order=120,
        duration_ms=8000,
        visual_effect="fade_in",
    ),
    # Great Ball celebration
    CharacterTriggerRule(
        character="All",
        tier=CosmicTier.WOLAND,
        trigger_event="great_ball_celebration",
        screen_zone="fullscreen",
        z_order=200,
        duration_ms=10000,
        visual_effect="fireworks",
    ),
)


def rules_for_event(trigger_event: str) -> tuple[CharacterTriggerRule, ...]:
    """Return all trigger rules that match a given event name."""
    return tuple(r for r in TRIGGER_RULES if r.trigger_event == trigger_event)


def rules_for_tier(tier: CosmicTier) -> tuple[CharacterTriggerRule, ...]:
    """Return all trigger rules for a given tier."""
    return tuple(r for r in TRIGGER_RULES if r.tier == tier)


__all__ = [
    "CharacterTriggerRule",
    "TRIGGER_RULES",
    "rules_for_event",
    "rules_for_tier",
]
