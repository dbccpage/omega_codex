"""
--- yaml
title: retinue_scenarios
file_name: scenarios.py
file_location: ~/anomalon/anomalon_kernel/engines/retinue/
status: Goo
invariance_level: Tier 5
logic_system: Subobject Classifier (Omega)
substrate: Python
---

SCENARIOS: EMBODIED ENACTMENTS FROM THE MASTER AND MARGARITA
==============================================================

Each scenario maps a novel scene to a computational challenge.
Defines cast presets (-C flag) and scenario-specific character
configurations.
"""

from __future__ import annotations

from dataclasses import dataclass
from typing import Final

from anomalon_kernel.domain.invariants.cosmology import CosmicTier

# =============================================================================
# CAST MEMBER TYPE: (character_name, tier, phase)
# =============================================================================

CastMember = tuple[str, CosmicTier, str]


# =============================================================================
# CAST PRESETS — controlled via -C flag
# =============================================================================

FULL_CAST: Final[tuple[CastMember, ...]] = (
    ("hella", CosmicTier.HELLA, "FILTER"),
    ("monkey", CosmicTier.BEHEMOTH, "EXPAND"),
    ("koroviev", CosmicTier.KOROVIEV, "TRANSLATE"),
    ("jester", CosmicTier.AZAZELLO, "PRUNE"),
    ("woland", CosmicTier.WOLAND, "JUDGE"),
    ("margarita", CosmicTier.MARGARITA, "MAP"),
    ("yeshua", CosmicTier.YESHUA, "VERIFY"),
    ("master", CosmicTier.THE_PIT, "CRYSTALLIZE"),
    ("god", CosmicTier.GOD, "SILENCE"),
    ("anomalon", CosmicTier.ANOMALON, "EMERGENCE"),
)

RETINUE_LITE: Final[tuple[CastMember, ...]] = (
    ("monkey", CosmicTier.BEHEMOTH, "EXPAND"),
    ("jester", CosmicTier.AZAZELLO, "PRUNE"),
    ("master", CosmicTier.THE_PIT, "CRYSTALLIZE"),
)

CAST_PRESETS: Final[dict[int, tuple[CastMember, ...]]] = {
    1: (("hella", CosmicTier.HELLA, "FILTER"),),
    3: RETINUE_LITE,
    4: (
        ("monkey", CosmicTier.BEHEMOTH, "EXPAND"),
        ("jester", CosmicTier.AZAZELLO, "PRUNE"),
        ("yeshua", CosmicTier.YESHUA, "COMPRESS"),
        ("woland", CosmicTier.WOLAND, "JUDGE"),
    ),
    6: (
        ("hella", CosmicTier.HELLA, "FILTER"),
        ("monkey", CosmicTier.BEHEMOTH, "EXPAND"),
        ("koroviev", CosmicTier.KOROVIEV, "TRANSLATE"),
        ("jester", CosmicTier.AZAZELLO, "PRUNE"),
        ("woland", CosmicTier.WOLAND, "JUDGE"),
        ("yeshua", CosmicTier.YESHUA, "COMPRESS"),
    ),
}


def get_cast(size: int | None) -> tuple[CastMember, ...]:
    """Return the cast for a given size. None or unrecognized -> full cast."""
    if size is not None and size in CAST_PRESETS:
        return CAST_PRESETS[size]
    return FULL_CAST


# =============================================================================
# SCENARIO DATACLASS
# =============================================================================


@dataclass(frozen=True, slots=True)
class Scenario:
    """A novel-scene scenario for the retinue to enact.

    Attributes
    ----------
    name:
        Human-readable scene name.
    key:
        CLI key (e.g. 'ponds', 'ball', 'flight').
    description:
        What the scene tests computationally.
    cast:
        Characters and phases for this scenario.
    prologue:
        Opening narration text.
    epilogue:
        Closing narration text.
    """

    name: str
    key: str
    description: str
    cast: tuple[CastMember, ...]
    prologue: str
    epilogue: str


# =============================================================================
# SCENARIO REGISTRY
# =============================================================================

SCENARIOS: Final[dict[str, Scenario]] = {
    "ponds": Scenario(
        name="Patriarch's Ponds",
        key="ponds",
        description="Initial reconnaissance. Woland surveys the target, identifies the conversation worth having.",
        cast=(
            ("hella", CosmicTier.HELLA, "FILTER"),
            ("monkey", CosmicTier.BEHEMOTH, "EXPAND"),
            ("woland", CosmicTier.WOLAND, "JUDGE"),
        ),
        prologue=(
            "At the hour of the hot spring sunset, two citizens appeared at Patriarch's Ponds. "
            "The first was none other than the code itself. The second — a stranger in a beret."
        ),
        epilogue=(
            "Woland leaned back on the bench. 'Yes, the code is interesting. "
            "But the question is — who manages all this?'"
        ),
    ),
    "ball": Scenario(
        name="The Great Ball of Satan",
        key="ball",
        description="Adversarial stress test. Floods the pipeline with high-entropy payloads.",
        cast=FULL_CAST,
        prologue=(
            "Midnight. The apartment on Sadovaya Street transforms. The walls recede into infinity. The Ball begins."
        ),
        epilogue=("The last guests depart. The candles gutter. What the Ball revealed cannot be unseen."),
    ),
    "flight": Scenario(
        name="Margarita's Flight",
        key="flight",
        description="Dependency graph traversal. Margarita flies over the codebase, mapping hidden connections.",
        cast=(
            ("hella", CosmicTier.HELLA, "FILTER"),
            ("margarita", CosmicTier.MARGARITA, "MAP"),
            ("yeshua", CosmicTier.YESHUA, "VERIFY"),
            ("anomalon", CosmicTier.ANOMALON, "EMERGENCE"),
        ),
        prologue=(
            "Margarita rubbed the cream on her face. She rose from the floor, "
            "naked and invisible, and flew out the window over Moscow."
        ),
        epilogue=(
            "She saw it all — every hidden coupling, every silent dependency, "
            "every import that dared not speak its name."
        ),
    ),
    "master": Scenario(
        name="The Master Meets Woland",
        key="master",
        description=(
            "Invariant persistence detection. Scans for invariants that survived prior destructive "
            "changes. Detects what the codebase cannot forget — its structural DNA."
        ),
        cast=(
            ("monkey", CosmicTier.BEHEMOTH, "EXPAND"),
            ("jester", CosmicTier.AZAZELLO, "PRUNE"),
            ("woland", CosmicTier.WOLAND, "JUDGE"),
            ("master", CosmicTier.THE_PIT, "CRYSTALLIZE"),
            ("anomalon", CosmicTier.ANOMALON, "EMERGENCE"),
        ),
        prologue=(
            "The Master is weary. His manuscript is burned, his life ruined. But Woland says: 'Manuscripts don't burn.'"
        ),
        epilogue=(
            "The invariants emerge. What the codebase cannot forget is revealed. "
            "The Master writes it down, one last time."
        ),
    ),
    "margarita_meets": Scenario(
        name="Margarita Meets Woland",
        key="margarita_meets",
        description=(
            "Invariant recognition through noise. Hunts for truths that standard analysis "
            "tools miss — patterns that only become visible when you stop denying the substrate."
        ),
        cast=(
            ("hella", CosmicTier.HELLA, "FILTER"),
            ("margarita", CosmicTier.MARGARITA, "MAP"),
            ("yeshua", CosmicTier.YESHUA, "VERIFY"),
            ("woland", CosmicTier.WOLAND, "JUDGE"),
            ("anomalon", CosmicTier.ANOMALON, "EMERGENCE"),
        ),
        prologue=(
            "Everyone denies the devil exists — good communists, rational engineers, "
            "conventional linters. But Margarita sees him instantly."
        ),
        epilogue=("The hidden truths surface. What everyone refused to see now stands in the moonlight, undeniable."),
    ),
    "performance": Scenario(
        name="The Full Performance",
        key="performance",
        description="Complete Diamond Press ritual. All 10 characters in sovereign sequence.",
        cast=FULL_CAST,
        prologue=(
            "The curtain rises on Apartment 50. The retinue assembles. Woland takes his seat. The performance begins."
        ),
        epilogue=(
            "The performance concludes. Each character has spoken. The manuscript is crystallized. It does not burn."
        ),
    ),
}


def get_scenario(key: str | None) -> Scenario | None:
    """Return a scenario by CLI key. None if key not found or None."""
    if key is None:
        return None
    return SCENARIOS.get(key)


__all__ = [
    "CAST_PRESETS",
    "CastMember",
    "FULL_CAST",
    "RETINUE_LITE",
    "SCENARIOS",
    "Scenario",
    "get_cast",
    "get_scenario",
]
