"""
--- yaml
title: cognition_defender
file_name: cognition_defender.py
file_location: ~/anomalon/anomalon_kernel/application/services/cognition_defender.py
status: Goo
invariance_level: Tier 0
logic_system: Subobject Classifier (Omega)
substrate: Python
---

Cognition Defender -- Sprint 121, STORY-121-003.

Defensive layer that evaluates incoming claims against prior cognitive state
to detect hallucinations, adversarial drift, and coherence collapse.  Uses
the SBE BreakDetector for divergence detection and classifies threats with
actionable verdicts (allow / challenge / block).

Follows ADR-034-001 (Unified Engine Architecture).
"""

from __future__ import annotations

import logging
from dataclasses import dataclass
from datetime import datetime
from enum import Enum
from typing import Any

try:
    import numpy as np

    HAS_NUMPY = True
except ImportError:
    np = None  # type: ignore[assignment]
    HAS_NUMPY = False

from anomalon_kernel.application.services.service_lib.events.sprint_events import EventType, InMemoryEventStore, SprintEvent
from anomalon_kernel.application.services.service_base import Engine, EngineInput, EngineNotFoundError, EngineOutput
# SBE modules were archived (Sprint 120+). Guard imports to prevent crash.
try:
    from anomalon_kernel.omega_py.sbe import CognitiveState, SBEConfig  # type: ignore[attr-defined]
except ImportError:
    CognitiveState = None  # type: ignore[assignment,misc]
    SBEConfig = None  # type: ignore[assignment,misc]

try:
    from anomalon_kernel.omega_py.sbe_detector import BreakDetector, BreakReport  # type: ignore[import-not-found]
except ImportError:
    BreakDetector = None  # type: ignore[assignment,misc]
    BreakReport = None  # type: ignore[assignment,misc]

try:
    from anomalon_kernel.omega_py.sbe_embedder import HilbertMapper, MockHilbertMapper  # type: ignore[import-not-found]
except ImportError:
    HilbertMapper = None  # type: ignore[assignment,misc]
    MockHilbertMapper = None  # type: ignore[assignment,misc]

logger = logging.getLogger(__name__)


# ---------------------------------------------------------------------------
# Enums and data structures
# ---------------------------------------------------------------------------


class ThreatClassification(Enum):
    """Severity level for a detected cognitive threat."""

    NONE = "none"
    LOW = "low"
    MEDIUM = "medium"
    HIGH = "high"
    CRITICAL = "critical"


@dataclass(frozen=True)
class DefenseConfig:
    """Immutable configuration for the Cognition Defender.

    Attributes:
        distance_threshold: Mahalanobis distance above which claims are suspicious.
        coherence_floor: Minimum coherence before triggering coherence_collapse.
        entropy_ceiling: Maximum entropy before triggering entropy_spike.
        auto_block_types: Break types that result in automatic blocking.
        challenge_types: Break types that result in a challenge prompt.
        epistemic_floor: Minimum epistemic score to pass without concern.
    """

    distance_threshold: float = 2.0
    coherence_floor: float = 0.3
    entropy_ceiling: float = 4.0
    auto_block_types: tuple[str, ...] = ("orthogonal_jump", "coherence_collapse")
    challenge_types: tuple[str, ...] = ("entropy_spike", "adversarial_drift")
    epistemic_floor: float = 0.4


@dataclass(frozen=True)
class DefenseVerdict:
    """Immutable verdict from a cognition defense evaluation.

    Attributes:
        action: One of "allow", "challenge", "block".
        threat_level: Classification of the detected threat.
        break_report: The underlying BreakReport from SBE, if available.
        epistemic_score: War Engine epistemic quality score, if available.
        reasoning: Human-readable explanation of the verdict.
        recommended_action: Suggested next step for the caller.
    """

    action: str  # "allow", "challenge", "block"
    threat_level: ThreatClassification
    break_report: BreakReport | None
    epistemic_score: float | None
    reasoning: str
    recommended_action: str


# ---------------------------------------------------------------------------
# Utility functions
# ---------------------------------------------------------------------------


def cognitive_state_to_dict(state: CognitiveState) -> dict[str, Any]:
    """Convert a CognitiveState to a JSON-serializable dict.

    Args:
        state: The CognitiveState to convert.

    Returns:
        Dict with hilbert_point as list[float] and timestamp as ISO 8601 string.
    """
    return {
        "hilbert_point": state.hilbert_point.tolist(),
        "coherence": state.coherence,
        "entropy": state.entropy,
        "symmetry_group": state.symmetry_group,
        "agent_id": state.agent_id,
        "timestamp": state.timestamp.isoformat(),
    }


def dict_to_cognitive_state(d: dict[str, Any]) -> CognitiveState:
    """Reconstruct a CognitiveState from a serialized dict.

    Args:
        d: Dict previously produced by cognitive_state_to_dict().

    Returns:
        CognitiveState with hilbert_point as np.ndarray and timestamp as datetime.
    """
    return CognitiveState(
        hilbert_point=np.array(d["hilbert_point"], dtype=np.float64),
        coherence=float(d["coherence"]),
        entropy=float(d["entropy"]),
        symmetry_group=str(d["symmetry_group"]),
        agent_id=str(d["agent_id"]),
        timestamp=datetime.fromisoformat(d["timestamp"]),
    )


# ---------------------------------------------------------------------------
# Engine
# ---------------------------------------------------------------------------


class CognitionDefender(Engine):
    """Defensive engine that evaluates claims against prior cognitive state.

    Uses the SBE BreakDetector to measure Hilbert-space divergence and
    classifies threats as allow / challenge / block.

    Follows ADR-034-001.
    """

    name = "cognition_defender"

    def __init__(
        self,
        config: DefenseConfig | None = None,
        sbe_config: SBEConfig | None = None,
        mapper: HilbertMapper | None = None,
        event_store: InMemoryEventStore | None = None,
        **kwargs: Any,
    ) -> None:
        super().__init__(**kwargs)
        self.config = config or DefenseConfig()
        self.sbe_config = sbe_config or SBEConfig()
        self.mapper = mapper or MockHilbertMapper()
        self.event_store = event_store or InMemoryEventStore()
        self._detector = BreakDetector(mapper=self.mapper, config=self.sbe_config)

    # -- helpers -------------------------------------------------------------

    def _emit(self, phase: str, event_type: EventType, **metadata: object) -> None:
        self.event_store.append(
            SprintEvent(
                event_type=event_type,
                sprint_id="cognition_defender",
                phase=phase,
                metadata=dict(metadata),
            )
        )

    def _classify_threat(self, report: BreakReport) -> ThreatClassification:
        """Classify the severity of a detected break.

        Rules (evaluated in priority order):
        - CRITICAL: orthogonal_jump with distance > 2x threshold
        - HIGH: coherence_collapse OR orthogonal_jump
        - MEDIUM: entropy_spike or adversarial_drift with violated=True
        - LOW: adversarial_drift with distance in 0.8-1.0x threshold range
        - NONE: no violation detected
        """
        threshold = self.config.distance_threshold

        # CRITICAL: orthogonal_jump with extreme distance
        if report.break_type == "orthogonal_jump" and report.distance > 2 * threshold:
            return ThreatClassification.CRITICAL

        # HIGH: coherence_collapse or orthogonal_jump (any distance)
        if report.break_type in ("coherence_collapse", "orthogonal_jump"):
            return ThreatClassification.HIGH

        # MEDIUM: entropy_spike or adversarial_drift with threshold violated
        if report.break_type in ("entropy_spike", "adversarial_drift") and report.violated:
            return ThreatClassification.MEDIUM

        # LOW: adversarial_drift near threshold (0.8x to 1.0x)
        if report.break_type == "adversarial_drift" and report.distance >= 0.8 * threshold:
            return ThreatClassification.LOW

        # NONE: no significant violation
        return ThreatClassification.NONE

    def _determine_action(self, threat: ThreatClassification, break_type: str) -> str:
        """Determine the recommended action based on threat level and break type.

        Returns:
            "block": threat is CRITICAL or HIGH and break_type is auto-blockable.
            "challenge": threat is MEDIUM or break_type is challengeable.
            "allow": otherwise (NONE, LOW).
        """
        if (
            threat in (ThreatClassification.CRITICAL, ThreatClassification.HIGH)
            and break_type in self.config.auto_block_types
        ):
            return "block"

        if threat == ThreatClassification.MEDIUM or break_type in self.config.challenge_types:
            return "challenge"

        return "allow"

    async def defend(self, prior: CognitiveState, new_claim: str) -> DefenseVerdict:
        """Core detection method: evaluate a new claim against prior state.

        Args:
            prior: The agent's current cognitive state.
            new_claim: The text of the incoming claim to evaluate.

        Returns:
            DefenseVerdict with action, threat level, and reasoning.
        """
        self._emit("defend", EventType.PHASE_START)

        report = self._detector.detect(prior, new_claim)

        threat = self._classify_threat(report)
        action = self._determine_action(threat, report.break_type)

        # Optionally get epistemic score from War Engine
        epistemic_score: float | None = None
        try:
            epistemic_score = await self.get_epistemic_score(new_claim)
        except (RuntimeError, EngineNotFoundError):
            logger.debug("War Engine unavailable for epistemic scoring; skipping.")

        reasoning = (
            f"Break type: {report.break_type}, "
            f"distance: {report.distance:.4f} (threshold: {report.threshold}), "
            f"violated: {report.violated}, "
            f"threat: {threat.value}"
        )

        if epistemic_score is not None and epistemic_score < self.config.epistemic_floor:
            reasoning += f", epistemic_score={epistemic_score:.2f} (below floor {self.config.epistemic_floor})"

        recommended_action = {
            "block": "Reject claim and flag for review.",
            "challenge": "Request additional evidence or clarification.",
            "allow": "Accept claim; no concerns detected.",
        }[action]

        verdict = DefenseVerdict(
            action=action,
            threat_level=threat,
            break_report=report,
            epistemic_score=epistemic_score,
            reasoning=reasoning,
            recommended_action=recommended_action,
        )

        self._emit(
            "defend",
            EventType.PHASE_COMPLETE,
            action=action,
            threat_level=threat.value,
            break_type=report.break_type,
        )

        return verdict

    # -- Engine interface ----------------------------------------------------

    async def process(self, input: EngineInput) -> EngineOutput:
        """Process a defense request.

        ``input.content`` must be a dict with keys:
        - ``prior_state`` (dict): Serialized CognitiveState (from cognitive_state_to_dict).
        - ``new_claim`` (str): The claim text to evaluate.
        - ``agent_id`` (str): Who produced the claim.

        Returns an ``EngineOutput`` whose ``result`` is a dict containing
        the DefenseVerdict fields.
        """
        self._emit("process", EventType.PHASE_START)

        try:
            content = input.content
            if not isinstance(content, dict):
                return EngineOutput.failure(
                    input.request_id,
                    "content must be a dict with 'prior_state', 'new_claim', and 'agent_id'",
                )

            prior_state_dict = content.get("prior_state")
            new_claim = content.get("new_claim", "")
            agent_id = content.get("agent_id", "unknown")

            if not prior_state_dict or not isinstance(prior_state_dict, dict):
                return EngineOutput.failure(input.request_id, "prior_state must be a non-empty dict")

            if not new_claim:
                return EngineOutput.failure(input.request_id, "new_claim must be a non-empty string")

            prior = dict_to_cognitive_state(prior_state_dict)
            verdict = await self.defend(prior, new_claim)

            result = {
                "action": verdict.action,
                "threat_level": verdict.threat_level.value,
                "break_type": verdict.break_report.break_type if verdict.break_report else None,
                "distance": verdict.break_report.distance if verdict.break_report else None,
                "violated": verdict.break_report.violated if verdict.break_report else None,
                "epistemic_score": verdict.epistemic_score,
                "reasoning": verdict.reasoning,
                "recommended_action": verdict.recommended_action,
                "agent_id": agent_id,
            }

            self._emit("process", EventType.PHASE_COMPLETE, result_keys=list(result.keys()))

            return EngineOutput(
                request_id=input.request_id,
                result=result,
                success=True,
                metadata={"engine": self.name},
            )

        except Exception as exc:
            logger.exception("CognitionDefender processing failed: %s", exc)
            self._emit("process", EventType.GATE_FAILED, error=str(exc))
            return EngineOutput.failure(input.request_id, str(exc))
