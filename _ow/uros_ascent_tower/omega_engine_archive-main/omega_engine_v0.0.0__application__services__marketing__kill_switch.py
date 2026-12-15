"""
--- yaml
title: kill_switch
file_name: kill_switch.py
file_location: ~/anomalon/anomalon_kernel/application/services/marketing/kill_switch.py
status: Goo
invariance_level: Tier 0
logic_system: Subobject Classifier (Omega)
substrate: Python
---

Kill Switch Engine -- The Sentinel.

Implements the Autonomous Kill Switch that halts the MarketingLoop when
Epistemic Drift is detected.  Epistemic Drift occurs when the system
begins treating hallucinated or unverified trends as real -- producing
content for phantom audiences.

Detection methods:
1. Symmetry Breaking: Compare SBE coherence scores against baseline.
   A sudden drop in coherence suggests hallucinated trend data.
2. Supply Phantom Detection: If the Crystallizer reports zero verified
   patterns for a topic that the TrendScanner rates highly, it may be
   a hallucinated trend.
3. EFF Collapse: If running EFF drops below the emergency threshold,
   the content is costing more than it earns.
4. Compression Ratio Anomaly: Use SentinelEngine's zlib compression
   ratio as a Kolmogorov complexity proxy.  Repetitive/generated trends
   have abnormally low entropy.

Sprint 133 -- Agent 4: The Sentinel (Kill Switch).
"""

from __future__ import annotations

import logging
import time
import zlib
from dataclasses import dataclass
from datetime import datetime, timezone
from enum import Enum
from typing import Any

from anomalon_kernel.application.ports.engine_port import Engine, EngineInput, EngineOutput

logger = logging.getLogger(__name__)


# ---------------------------------------------------------------------------
# Data structures
# ---------------------------------------------------------------------------


class DriftType(str, Enum):
    """Types of Epistemic Drift."""

    COHERENCE_DROP = "coherence_drop"
    PHANTOM_SUPPLY = "phantom_supply"
    EFF_COLLAPSE = "eff_collapse"
    LOW_ENTROPY = "low_entropy"


@dataclass(frozen=True)
class DriftVerdict:
    """Kill Switch verdict for a scan cycle.

    Attributes:
        kill: True if the kill switch should be engaged.
        drift_detected: True if any drift signal crossed thresholds.
        drift_types: List of detected drift types.
        confidence: Confidence in the drift detection [0.0, 1.0].
        details: Human-readable explanation.
        scanned_at: ISO timestamp of the scan.
    """

    kill: bool
    drift_detected: bool
    drift_types: list[str]
    confidence: float
    details: str
    scanned_at: str


# ---------------------------------------------------------------------------
# Engine configuration
# ---------------------------------------------------------------------------


@dataclass(frozen=True)
class KillSwitchConfig:
    """Immutable configuration for the Kill Switch."""

    # Coherence threshold: SBE coherence below this = drift
    coherence_floor: float = 0.3

    # Phantom supply: if TrendScanner demand > this AND crystallized = 0
    phantom_demand_threshold: float = 0.7

    # EFF emergency floor
    eff_emergency_threshold: float = 1.0

    # Compression ratio: below this = suspiciously low entropy (generated text)
    compression_ratio_floor: float = 0.15

    # Minimum signals required to engage kill switch
    min_drift_signals: int = 1

    # Kill switch requires manual reset (vs auto-reset after cooldown)
    require_manual_reset: bool = False


# ---------------------------------------------------------------------------
# Detection functions
# ---------------------------------------------------------------------------


def check_coherence_drift(
    sbe_scores: list[float],
    floor: float,
) -> tuple[bool, float]:
    """Check if SBE coherence scores have dropped below baseline.

    Returns:
        (drift_detected, average_coherence)
    """
    if not sbe_scores:
        return False, 1.0

    avg = sum(sbe_scores) / len(sbe_scores)
    return avg < floor, avg


def check_phantom_supply(
    signifiers: list[dict[str, Any]],
    crystallized_count: int,
    demand_threshold: float,
) -> tuple[bool, list[str]]:
    """Check for high-demand topics with zero crystallized supply.

    Returns:
        (phantom_detected, list of phantom keywords)
    """
    phantoms: list[str] = []
    for sig in signifiers:
        demand = float(sig.get("demand_score", 0.0))
        if demand >= demand_threshold and crystallized_count == 0:
            phantoms.append(sig.get("keyword", "unknown"))

    return len(phantoms) > 0, phantoms


def check_eff_collapse(
    running_eff: float,
    threshold: float,
) -> bool:
    """Check if running EFF has dropped below emergency threshold."""
    return running_eff < threshold


def check_entropy(
    trend_texts: list[str],
    floor: float,
) -> tuple[bool, float]:
    """Check compression ratio of trend data as entropy proxy.

    Hallucinated/repetitive trends tend to have low entropy
    (high compressibility).

    Returns:
        (low_entropy_detected, compression_ratio)
    """
    if not trend_texts:
        return False, 1.0

    combined = " ".join(trend_texts).encode("utf-8")
    if len(combined) == 0:
        return False, 1.0

    compressed = zlib.compress(combined)
    ratio = len(compressed) / len(combined)

    return ratio < floor, ratio


# ---------------------------------------------------------------------------
# Engine implementation
# ---------------------------------------------------------------------------


class KillSwitchEngine(Engine):
    """Monitors for Epistemic Drift and halts the marketing loop.

    Input content format:
        {
            "signifiers": [<SignifierVector dicts>],
            "sbe_coherence_scores": [float, ...],  # optional
            "crystallized_count": int,              # optional
            "running_eff": float,                   # optional
            "trend_texts": [str, ...],              # optional (raw trend keywords)
        }

    Output result format:
        {
            "kill": bool,
            "drift_detected": bool,
            "drift_types": [str, ...],
            "confidence": float,
            "details": str,
        }
    """

    name = "kill_switch"

    def __init__(
        self,
        config: KillSwitchConfig | None = None,
        **kwargs: Any,
    ) -> None:
        super().__init__(**kwargs)
        self.config = config or KillSwitchConfig()
        self._kill_engaged = False
        self._engaged_at: str | None = None

    @property
    def is_engaged(self) -> bool:
        return self._kill_engaged

    def reset(self) -> None:
        """Manually reset the kill switch."""
        logger.info("Kill switch manually reset.")
        self._kill_engaged = False
        self._engaged_at = None

    async def process(self, input: EngineInput) -> EngineOutput:
        """Scan for Epistemic Drift and decide whether to kill."""
        t0 = time.perf_counter()

        content = input.content
        if not isinstance(content, dict):
            return EngineOutput.failure(input.request_id, "content must be a dict")

        # If already engaged and manual reset required, stay killed
        if self._kill_engaged and self.config.require_manual_reset:
            return EngineOutput(
                request_id=input.request_id,
                result={
                    "kill": True,
                    "drift_detected": True,
                    "drift_types": ["previously_engaged"],
                    "confidence": 1.0,
                    "details": f"Kill switch engaged at {self._engaged_at}. Manual reset required.",
                },
                metadata={"engine": self.name},
                success=True,
            )

        # Extract inputs
        signifiers = content.get("signifiers", [])
        sbe_scores = content.get("sbe_coherence_scores", [])
        crystallized_count = int(content.get("crystallized_count", 0))
        running_eff = float(content.get("running_eff", 999.0))
        trend_texts = content.get("trend_texts", [])

        # If no trend_texts provided, extract from signifiers
        if not trend_texts and signifiers:
            trend_texts = [s.get("keyword", "") for s in signifiers]

        # Run all drift detectors
        drift_signals: list[str] = []
        details_parts: list[str] = []

        # 1. Coherence check
        coherence_drift, avg_coherence = check_coherence_drift(
            sbe_scores,
            self.config.coherence_floor,
        )
        if coherence_drift:
            drift_signals.append(DriftType.COHERENCE_DROP.value)
            details_parts.append(
                f"SBE coherence={avg_coherence:.3f} < floor={self.config.coherence_floor}",
            )

        # 2. Phantom supply check
        phantom_detected, phantoms = check_phantom_supply(
            signifiers,
            crystallized_count,
            self.config.phantom_demand_threshold,
        )
        if phantom_detected:
            drift_signals.append(DriftType.PHANTOM_SUPPLY.value)
            details_parts.append(
                f"Phantom trends (high demand, zero supply): {phantoms[:5]}",
            )

        # 3. EFF collapse check
        if check_eff_collapse(running_eff, self.config.eff_emergency_threshold):
            drift_signals.append(DriftType.EFF_COLLAPSE.value)
            details_parts.append(
                f"Running EFF={running_eff:.2f} < threshold={self.config.eff_emergency_threshold}",
            )

        # 4. Entropy check
        low_entropy, compression_ratio = check_entropy(
            trend_texts,
            self.config.compression_ratio_floor,
        )
        if low_entropy:
            drift_signals.append(DriftType.LOW_ENTROPY.value)
            details_parts.append(
                f"Compression ratio={compression_ratio:.3f} < floor={self.config.compression_ratio_floor} (suspiciously repetitive)",
            )

        # Decision
        drift_detected = len(drift_signals) >= self.config.min_drift_signals
        kill = drift_detected

        # Confidence = fraction of detectors that fired
        total_detectors = 4
        confidence = len(drift_signals) / total_detectors if drift_detected else 0.0

        if kill:
            self._kill_engaged = True
            self._engaged_at = datetime.now(timezone.utc).isoformat()
            details = "KILL SWITCH ENGAGED: " + "; ".join(details_parts)
            logger.warning(details)
        else:
            details = "No drift detected. All systems nominal."
            if not self.config.require_manual_reset:
                self._kill_engaged = False

        latency_ms = (time.perf_counter() - t0) * 1000

        return EngineOutput(
            request_id=input.request_id,
            result={
                "kill": kill,
                "drift_detected": drift_detected,
                "drift_types": drift_signals,
                "confidence": round(confidence, 3),
                "details": details,
            },
            metadata={
                "engine": self.name,
                "latency_ms": round(latency_ms, 2),
                "checks_run": total_detectors,
                "checks_fired": len(drift_signals),
            },
            success=True,
        )
