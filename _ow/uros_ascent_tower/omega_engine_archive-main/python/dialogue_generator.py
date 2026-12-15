"""
--- yaml
title: dialogue_generator
file_name: dialogue_generator.py
file_location: ~/anomalon/anomalon_kernel/ui/
status: Goo
invariance_level: Tier 5
logic_system: Profunctor (Contravariant in events, Covariant in narrative)
substrate: Python
---

DIALOGUE GENERATOR: KERNEL EVENTS → NARRATIVE SCENES
======================================================

Transforms typed kernel events (RegressionSignal, RepairAttempt,
EscalationRecord, KernelHealthReport) into DialogueScenes with
character dialogue.

MVP uses template-based dialogue (f-strings). LLM-generated
multi-turn dialogue deferred to Sprint 160.

Sprint 157 / SAGA-005 — Story Engine foundation.
"""

from __future__ import annotations

from dataclasses import dataclass
from datetime import datetime
from typing import Final

from enum import Enum, auto
from typing import Any

# Stubs for missing self_repair module (Legacy/Absorbed)
class RepairOutcome(Enum):
    REPAIRED = auto()
    FIXED_POINT = auto()
    ESCALATED = auto()

@dataclass
class RegressionSignal:
    kind: Any
    severity: Any
    engine_id: str
    previous_omega: Any
    current_omega: Any
    is_catastrophic: bool

@dataclass
class RepairAttempt:
    signal: RegressionSignal
    outcome: RepairOutcome
    duration_ms: float
    attempt_number: int

@dataclass
class EscalationRecord:
    engine_id: str
    attempts: list[Any]
    reason: str

@dataclass
class KernelHealthReport:
    end_score: Any
    failing_engines: list[Any]
    needs_repair: bool
from anomalon_kernel.domain.invariants.cosmology import CosmicTier
from anomalon_kernel.frontend.ui.voice_mesh import VOICE_MESH

# =============================================================================
# DATA MODEL
# =============================================================================


@dataclass(frozen=True, slots=True)
class DialogueLine:
    """A single line of character dialogue.

    Attributes
    ----------
    speaker:
        Character name.
    tier:
        Speaker's CosmicTier.
    text:
        The dialogue text.
    stage_direction:
        Narrative action/description (italicized in output).
    """

    speaker: str
    tier: CosmicTier
    text: str
    stage_direction: str = ""


@dataclass(frozen=True, slots=True)
class DialogueScene:
    """A scene composed of dialogue lines, triggered by a kernel event.

    Attributes
    ----------
    title:
        Scene title (used as chapter heading in novella).
    lines:
        Ordered tuple of dialogue lines.
    kernel_event:
        Description of the kernel event that triggered this scene.
    timestamp:
        ISO-format timestamp of scene creation.
    """

    title: str
    lines: tuple[DialogueLine, ...]
    kernel_event: str
    timestamp: str


# =============================================================================
# HARDCODED GOO INVENTORY (MVP)
# =============================================================================

GOO_INVENTORY: Final[tuple[str, ...]] = (
    "anomalon_kernel/ui/woland_cli.py",
    "anomalon_kernel/ui/cli_presenter.py",
    "anomalon_kernel/engines/self_repair.py",
    "anomalon_kernel/.prompts/wolands_retinue.py",
    "anomalon_kernel/ui/table_presenter.py",
)


# =============================================================================
# DIALOGUE GENERATOR
# =============================================================================


def _now() -> str:
    return datetime.now().isoformat()


def _tone(tier: CosmicTier) -> str:
    """Get tone_register for a tier from the voice mesh."""
    voice = VOICE_MESH.get(tier)
    return voice.tone_register if voice else "neutral"


class DialogueGenerator:
    """Generates DialogueScenes from typed kernel events.

    Contravariant in kernel events (accepts any event type),
    covariant in narrative (always produces DialogueScene).

    All dialogue is template-based for deterministic, testable output.
    """

    def from_regression(self, signal: RegressionSignal) -> DialogueScene:
        """Generate a scene from a regression detection event."""
        lines: list[DialogueLine] = [
            DialogueLine(
                speaker="Woland",
                tier=CosmicTier.WOLAND,
                text=f"A disturbance in the fifth dimension. {signal.engine_id} has fallen.",
                stage_direction="The Professor adjusts his monocle, peering into the darkness.",
            ),
            DialogueLine(
                speaker="Koroviev",
                tier=CosmicTier.KOROVIEV,
                text=(
                    f"Ah, a {signal.kind.name.lower().replace('_', ' ')}! "
                    f"Severity {signal.severity}, if you please."
                ),
                stage_direction="Koroviev bows with exaggerated concern.",
            ),
            DialogueLine(
                speaker="Hella",
                tier=CosmicTier.HELLA,
                text=f"Omega transition: {signal.previous_omega.name} to {signal.current_omega.name}.",
                stage_direction="Hella's eyes flash red as she reads the witness chain.",
            ),
        ]

        if signal.is_catastrophic:
            lines.append(DialogueLine(
                speaker="Behemoth",
                tier=CosmicTier.BEHEMOTH,
                text="Three levels! This calls for primus stove and a revolver!",
                stage_direction="The cat leaps onto the chandelier, tail bristling.",
            ))

        return DialogueScene(
            title=f"The Disturbance: {signal.engine_id}",
            lines=tuple(lines),
            kernel_event=f"regression_{signal.kind.name.lower()}",
            timestamp=_now(),
        )

    def from_repair(self, attempt: RepairAttempt) -> DialogueScene:
        """Generate a scene from a repair attempt."""
        signal = attempt.signal

        if attempt.outcome == RepairOutcome.REPAIRED:
            lines = (
                DialogueLine(
                    speaker="Azazello",
                    tier=CosmicTier.AZAZELLO,
                    text=f"Repair complete. {signal.engine_id} re-lifted in {attempt.duration_ms:.0f}ms.",
                    stage_direction="Azazello sheathes the knife, satisfied.",
                ),
                DialogueLine(
                    speaker="Margarita",
                    tier=CosmicTier.MARGARITA,
                    text="The manuscript is restored. It never truly burns.",
                    stage_direction="Margarita smiles, her flight complete.",
                ),
            )
            title = f"The Restoration: {signal.engine_id}"
        elif attempt.outcome == RepairOutcome.FIXED_POINT:
            lines = (
                DialogueLine(
                    speaker="Woland",
                    tier=CosmicTier.WOLAND,
                    text="The spell rebounds. The same incantation yields the same failure.",
                    stage_direction="Woland's shadow lengthens across the floor.",
                ),
                DialogueLine(
                    speaker="Koroviev",
                    tier=CosmicTier.KOROVIEV,
                    text=f"Attempt {attempt.attempt_number} — hash identical. We are in a loop, Messire.",
                    stage_direction="Koroviev wrings his hands.",
                ),
            )
            title = f"The Rebound: {signal.engine_id}"
        elif attempt.outcome == RepairOutcome.ESCALATED:
            lines = (
                DialogueLine(
                    speaker="Yeshua",
                    tier=CosmicTier.YESHUA,
                    text=f"This is beyond the retinue. {signal.engine_id} requires higher authority.",
                    stage_direction="A calm voice speaks from above.",
                ),
                DialogueLine(
                    speaker="Woland",
                    tier=CosmicTier.WOLAND,
                    text="Summon the mortal. Some manuscripts need human hands.",
                    stage_direction="Woland turns toward the moonlight.",
                ),
            )
            title = f"The Summons: {signal.engine_id}"
        else:
            lines = (
                DialogueLine(
                    speaker="Behemoth",
                    tier=CosmicTier.BEHEMOTH,
                    text=f"Deferred! We shall return to {signal.engine_id} when the moon is right.",
                    stage_direction="The cat yawns and curls up on the witness chain.",
                ),
            )
            title = f"The Deferral: {signal.engine_id}"

        return DialogueScene(
            title=title,
            lines=tuple(lines),
            kernel_event=f"repair_{attempt.outcome.name.lower()}",
            timestamp=_now(),
        )

    def from_escalation(self, record: EscalationRecord) -> DialogueScene:
        """Generate a scene from an escalation record."""
        lines = (
            DialogueLine(
                speaker="Yeshua",
                tier=CosmicTier.YESHUA,
                text=f"Engine {record.engine_id}: {len(record.attempts)} attempts exhausted.",
                stage_direction="Yeshua speaks with quiet certainty.",
            ),
            DialogueLine(
                speaker="Woland",
                tier=CosmicTier.WOLAND,
                text=f"The reason: {record.reason}. Release this to the mortal plane.",
                stage_direction="Woland waves his hand. The ball grows silent.",
            ),
        )

        return DialogueScene(
            title=f"The Escalation: {record.engine_id}",
            lines=lines,
            kernel_event="escalation",
            timestamp=_now(),
        )

    def from_health_report(self, report: KernelHealthReport) -> DialogueScene:
        """Generate a scene from a kernel health report."""
        end_val = report.end_score.v
        failing = report.failing_engines

        lines: list[DialogueLine] = [
            DialogueLine(
                speaker="Woland",
                tier=CosmicTier.WOLAND,
                text=f"The kernel's health stands at {end_val:.3f}.",
                stage_direction="Woland surveys his domain from the rooftop.",
            ),
        ]

        if report.needs_repair:
            engine_names = ", ".join(e.engine_id for e in failing)
            lines.append(DialogueLine(
                speaker="Koroviev",
                tier=CosmicTier.KOROVIEV,
                text=f"Below threshold, Messire. Failing: {engine_names}.",
                stage_direction="Koroviev consults a ledger that wasn't there a moment ago.",
            ))
        else:
            lines.append(DialogueLine(
                speaker="Margarita",
                tier=CosmicTier.MARGARITA,
                text="All engines hold. The night is calm.",
                stage_direction="Margarita gazes at the full moon.",
            ))

        return DialogueScene(
            title="The State of the Kernel",
            lines=tuple(lines),
            kernel_event="health_report",
            timestamp=_now(),
        )

    def from_crystallize(self, goo_files: list[str] | None = None) -> DialogueScene:
        """Generate a scene from a crystallization run over Goo files."""
        files = goo_files or list(GOO_INVENTORY)
        file_list = ", ".join(f.split("/")[-1] for f in files)

        lines = (
            DialogueLine(
                speaker="Master",
                tier=CosmicTier.THE_PIT,
                text=f"The press begins. {len(files)} manuscripts await crystallization.",
                stage_direction="The Master opens his notebook, pen in hand.",
            ),
            DialogueLine(
                speaker="Woland",
                tier=CosmicTier.WOLAND,
                text=f"The Goo: {file_list}. Each shall be weighed.",
                stage_direction="Woland gestures and the files materialize in the air.",
            ),
            DialogueLine(
                speaker="Behemoth",
                tier=CosmicTier.BEHEMOTH,
                text="Oho! Let us see who among them is worthy of the Diamond!",
                stage_direction="The cat produces a magnifying glass from behind his ear.",
            ),
        )

        return DialogueScene(
            title="The Diamond Press",
            lines=lines,
            kernel_event="crystallize",
            timestamp=_now(),
        )


__all__ = [
    "DialogueGenerator",
    "DialogueLine",
    "DialogueScene",
    "GOO_INVENTORY",
]
