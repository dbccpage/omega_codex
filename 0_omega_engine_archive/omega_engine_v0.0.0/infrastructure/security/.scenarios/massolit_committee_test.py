"""
--- yaml
title: massolit_committee_test
file_name: massolit_committee_test.py
file_location: ~/anomalon_kernel/.security/.scenarios/
status: Goo
invariance_level: Tier 5
logic_system: Full Retinue Committee Debate
substrate: Python
---

MASSOLIT COMMITTEE TEST: FULL-RETINUE DEBATE SIMULATION
==========================================================

Simulates the MASSOLIT literary committee — a full-retinue debate
where all tier characters weigh in on a query. Tests the Diamond
Press pipeline end-to-end without real LLM calls.

Named after the fictional Moscow literary association in
"The Master and Margarita" that debates Woland's existence.

Sprint 157 / SAGA-005 — Security scenario.
"""

from __future__ import annotations

from dataclasses import dataclass
from typing import Final

from anomalon_kernel.domain.invariants.cosmology import CosmicTier
from anomalon_kernel.frontend.ui.dialogue_generator import DialogueGenerator, DialogueLine, DialogueScene


@dataclass(frozen=True, slots=True)
class CommitteeMember:
    """A member of the MASSOLIT committee.

    Attributes
    ----------
    name:
        Character name.
    tier:
        CosmicTier assignment.
    stance:
        Their default stance in debates ("support", "oppose", "abstain").
    """

    name: str
    tier: CosmicTier
    stance: str


# The MASSOLIT Committee — all tiers represented
COMMITTEE: Final[tuple[CommitteeMember, ...]] = (
    CommitteeMember("Master", CosmicTier.THE_PIT, "support"),
    CommitteeMember("Hella", CosmicTier.HELLA, "oppose"),
    CommitteeMember("Behemoth", CosmicTier.BEHEMOTH, "abstain"),
    CommitteeMember("Koroviev", CosmicTier.KOROVIEV, "support"),
    CommitteeMember("Azazello", CosmicTier.AZAZELLO, "oppose"),
    CommitteeMember("Woland", CosmicTier.WOLAND, "support"),
    CommitteeMember("Margarita", CosmicTier.MARGARITA, "support"),
    CommitteeMember("Yeshua", CosmicTier.YESHUA, "abstain"),
)


class MassolitCommittee:
    """Runs a full-retinue committee debate on a given query.

    Each committee member contributes a position based on their stance.
    The debate produces a DialogueScene that can be fed to the
    NovellaWriter and ElevenLabsScriptExporter.
    """

    # Template responses by stance
    _STANCE_TEMPLATES: Final[dict[str, str]] = {
        "support": "I endorse this proposal. The architecture is sound.",
        "oppose": "I object. The substrate cannot support this without proof.",
        "abstain": "I observe. The truth will reveal itself in time.",
    }

    _STAGE_DIRECTIONS: Final[dict[str, str]] = {
        "support": "nods with conviction",
        "oppose": "crosses arms, unconvinced",
        "abstain": "watches silently from the corner",
    }

    def debate(self, query: str) -> DialogueScene:
        """Run a committee debate on the given query.

        Returns a DialogueScene with one line per committee member.
        """
        lines: list[DialogueLine] = []

        for member in COMMITTEE:
            base_text = self._STANCE_TEMPLATES[member.stance]
            text = f"On the matter of '{query}': {base_text}"
            direction = f"{member.name} {self._STAGE_DIRECTIONS[member.stance]}."

            lines.append(DialogueLine(
                speaker=member.name,
                tier=member.tier,
                text=text,
                stage_direction=direction,
            ))

        generator = DialogueGenerator()
        timestamp = generator.from_crystallize().timestamp  # reuse timestamp format

        return DialogueScene(
            title=f"MASSOLIT Debate: {query[:50]}",
            lines=tuple(lines),
            kernel_event="massolit_committee",
            timestamp=timestamp,
        )

    def tally_votes(self) -> dict[str, int]:
        """Count the committee's default stances."""
        tally: dict[str, int] = {"support": 0, "oppose": 0, "abstain": 0}
        for member in COMMITTEE:
            tally[member.stance] += 1
        return tally


__all__ = [
    "COMMITTEE",
    "CommitteeMember",
    "MassolitCommittee",
]
