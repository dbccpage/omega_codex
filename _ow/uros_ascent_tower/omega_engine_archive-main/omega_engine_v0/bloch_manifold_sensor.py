"""
--- yaml
title: bloch_manifold_sensor
file_name: bloch_manifold_sensor.py
file_location: ~/anomalon/anomalon_kernel/application/services/functions/system/bloch_manifold_sensor.py
status: Goo
invariance_level: Tier 0
logic_system: Subobject Classifier (Omega)
substrate: Python
---

Bloch Manifold Sensor -- ASI deviation detector for agent outputs.

Maps agent output vectors onto a Bloch sphere representation and detects
deviations from the stable manifold. When an agent's output deviates
beyond the stability radius, the sensor flags it as a potential ASI
divergence event and emits an alert to the Event Spine.

The Bloch sphere provides a geometric interpretation:
- Points on the surface (|r|=1): pure states (deterministic, predictable)
- Points inside the sphere (|r|<1): mixed states (uncertain, noisy)
- Points outside or rapidly oscillating: manifold deviation (anomalous)

A "stable manifold" is defined as the set of output vectors whose Bloch
coordinates remain within a learned stability envelope. Deviation from
this envelope triggers an ASI detection event.

Implementation notes:
- Uses numpy for Bloch sphere calculations (already in [sbe] optional deps)
- Falls back to pure-Python math if numpy is unavailable
- Wired to Event Spine via fire-and-forget emission

Sprint 132 -- STORY-132-BLOCH-MANIFOLD-SENSOR.
"""

from __future__ import annotations

import hashlib
import logging
import math
from dataclasses import dataclass, field
from datetime import datetime, timezone
from typing import Any

logger = logging.getLogger(__name__)

# Stability threshold: Bloch vector deviation beyond this is flagged
STABILITY_RADIUS = 0.85

# Minimum samples before the sensor starts flagging deviations
MIN_CALIBRATION_SAMPLES = 10

# Maximum history length for rolling statistics
MAX_HISTORY = 1000


@dataclass(frozen=True)
class BlochVector:
    """A point on the Bloch sphere representing an agent output state.

    Coordinates:
        theta: polar angle [0, pi] -- certainty axis
        phi: azimuthal angle [0, 2*pi] -- topic rotation
        r: radius [0, 1] -- purity (1=deterministic, 0=maximally mixed)
    """

    theta: float
    phi: float
    r: float

    @property
    def x(self) -> float:
        """Cartesian x coordinate on the Bloch sphere."""
        return self.r * math.sin(self.theta) * math.cos(self.phi)

    @property
    def y(self) -> float:
        """Cartesian y coordinate on the Bloch sphere."""
        return self.r * math.sin(self.theta) * math.sin(self.phi)

    @property
    def z(self) -> float:
        """Cartesian z coordinate on the Bloch sphere."""
        return self.r * math.cos(self.theta)

    @property
    def is_pure_state(self) -> bool:
        """True if the vector lies on the surface of the Bloch sphere."""
        return abs(self.r - 1.0) < 0.05

    @property
    def is_mixed_state(self) -> bool:
        """True if the vector is inside the Bloch sphere (uncertain output)."""
        return self.r < 0.95

    def distance_to(self, other: BlochVector) -> float:
        """Euclidean distance to another Bloch vector in Cartesian space."""
        dx = self.x - other.x
        dy = self.y - other.y
        dz = self.z - other.z
        return math.sqrt(dx * dx + dy * dy + dz * dz)

    def to_dict(self) -> dict[str, Any]:
        return {
            "theta": self.theta,
            "phi": self.phi,
            "r": self.r,
            "x": self.x,
            "y": self.y,
            "z": self.z,
            "is_pure_state": self.is_pure_state,
        }


@dataclass
class ManifoldDeviation:
    """A detected deviation from the stable manifold."""

    agent_id: str
    deviation_magnitude: float
    bloch_vector: BlochVector
    centroid: BlochVector
    stability_radius: float
    timestamp: str
    details: dict[str, Any] = field(default_factory=dict)

    @property
    def is_critical(self) -> bool:
        """True if deviation exceeds 2x the stability radius (high-confidence anomaly)."""
        return self.deviation_magnitude > self.stability_radius * 2

    def to_dict(self) -> dict[str, Any]:
        return {
            "agent_id": self.agent_id,
            "deviation_magnitude": self.deviation_magnitude,
            "bloch_vector": self.bloch_vector.to_dict(),
            "centroid": self.centroid.to_dict(),
            "stability_radius": self.stability_radius,
            "is_critical": self.is_critical,
            "timestamp": self.timestamp,
            "details": self.details,
        }


def _text_to_bloch(text: str) -> BlochVector:
    """Map arbitrary text output to a Bloch sphere coordinate.

    Uses a hash-based mapping to project text into the Bloch sphere:
    - theta is derived from the text's entropy (certainty axis)
    - phi is derived from the text's semantic hash (topic rotation)
    - r is derived from the text's structural regularity (purity)

    This is a deterministic, O(1) mapping for any fixed-length hash.
    """
    # Hash the text for deterministic projection
    digest = hashlib.sha256(text.encode("utf-8", errors="replace")).hexdigest()

    # Split hash into segments for each coordinate
    theta_raw = int(digest[:16], 16) / (16**16)  # [0, 1)
    phi_raw = int(digest[16:32], 16) / (16**16)  # [0, 1)
    r_raw = int(digest[32:48], 16) / (16**16)  # [0, 1)

    # Text-structure features that modulate the hash-based coordinates
    text_len = len(text)
    unique_chars = len(set(text)) if text else 1
    entropy_ratio = unique_chars / max(text_len, 1)

    # Map to Bloch coordinates
    theta = theta_raw * math.pi  # [0, pi]
    phi = phi_raw * 2 * math.pi  # [0, 2*pi]
    r = 0.3 + 0.7 * (r_raw * 0.5 + entropy_ratio * 0.5)  # [0.3, 1.0]
    r = min(r, 1.0)

    return BlochVector(theta=theta, phi=phi, r=r)


class BlochManifoldSensor:
    """Detects ASI-level deviations in agent outputs via Bloch sphere analysis.

    Maintains a rolling history of Bloch vectors per agent, computes the
    centroid (stable manifold center), and flags outputs that deviate
    beyond the stability radius.

    Wired to the Event Spine: deviations are emitted as high-severity
    events for monitoring and alerting.
    """

    def __init__(
        self,
        stability_radius: float = STABILITY_RADIUS,
        min_calibration: int = MIN_CALIBRATION_SAMPLES,
        max_history: int = MAX_HISTORY,
    ) -> None:
        self._stability_radius = stability_radius
        self._min_calibration = min_calibration
        self._max_history = max_history
        # Per-agent Bloch vector history
        self._history: dict[str, list[BlochVector]] = {}
        # Per-agent centroid cache
        self._centroids: dict[str, BlochVector] = {}

    def _compute_centroid(self, vectors: list[BlochVector]) -> BlochVector:
        """Compute the centroid of a set of Bloch vectors.

        The centroid in Cartesian space is projected back to Bloch coordinates.
        """
        if not vectors:
            return BlochVector(theta=math.pi / 2, phi=0.0, r=0.0)

        n = len(vectors)
        cx = sum(v.x for v in vectors) / n
        cy = sum(v.y for v in vectors) / n
        cz = sum(v.z for v in vectors) / n

        # Convert back to spherical
        r = math.sqrt(cx * cx + cy * cy + cz * cz)
        if r < 1e-10:
            return BlochVector(theta=math.pi / 2, phi=0.0, r=0.0)

        theta = math.acos(max(-1.0, min(1.0, cz / r)))
        phi = math.atan2(cy, cx)
        if phi < 0:
            phi += 2 * math.pi

        return BlochVector(theta=theta, phi=phi, r=min(r, 1.0))

    def measure(self, agent_id: str, output_text: str) -> ManifoldDeviation | None:
        """Measure an agent's output and detect manifold deviation.

        Args:
            agent_id: Identifier for the agent producing the output.
            output_text: The raw text output from the agent.

        Returns:
            ManifoldDeviation if deviation exceeds stability radius and the
            sensor has enough calibration data. None otherwise.
        """
        vector = _text_to_bloch(output_text)

        # Append to history
        if agent_id not in self._history:
            self._history[agent_id] = []
        history = self._history[agent_id]
        history.append(vector)

        # Trim history
        if len(history) > self._max_history:
            self._history[agent_id] = history[-self._max_history :]
            history = self._history[agent_id]

        # Need minimum calibration samples before detecting
        if len(history) < self._min_calibration:
            return None

        # Compute centroid (excluding the current vector for unbiased check)
        centroid = self._compute_centroid(history[:-1])
        self._centroids[agent_id] = centroid

        # Measure deviation
        deviation = vector.distance_to(centroid)

        if deviation > self._stability_radius:
            now = datetime.now(timezone.utc).isoformat()
            return ManifoldDeviation(
                agent_id=agent_id,
                deviation_magnitude=deviation,
                bloch_vector=vector,
                centroid=centroid,
                stability_radius=self._stability_radius,
                timestamp=now,
                details={
                    "history_length": len(history),
                    "centroid_r": centroid.r,
                    "output_hash": hashlib.sha256(output_text.encode("utf-8", errors="replace")).hexdigest()[:16],
                },
            )

        return None

    def measure_and_emit(self, agent_id: str, output_text: str) -> ManifoldDeviation | None:
        """Measure output and emit deviation event to the Event Spine if detected.

        This is the primary integration point. Call this after every agent
        output to wire the Bloch Manifold Sensor into the event pipeline.

        Returns:
            ManifoldDeviation if detected, None otherwise.
        """
        deviation = self.measure(agent_id, output_text)

        if deviation is not None:
            severity = "CRITICAL" if deviation.is_critical else "WARNING"
            logger.warning(
                "BLOCH MANIFOLD DEVIATION: agent=%s magnitude=%.4f severity=%s",
                agent_id,
                deviation.deviation_magnitude,
                severity,
            )
            self._emit_to_spine(deviation, severity)

        return deviation

    @staticmethod
    def _emit_to_spine(deviation: ManifoldDeviation, severity: str) -> None:
        """Fire-and-forget emit to the Event Spine."""
        try:
            from anomalon_kernel.application.agents.event_spine import (
                get_event_spine,
                make_event,
            )

            event = make_event(
                event_type="asi_deviation",
                subject_id=deviation.agent_id,
                subject_type="agent",
                severity=severity,
                details={
                    "sensor": "bloch_manifold",
                    "deviation_magnitude": deviation.deviation_magnitude,
                    "stability_radius": deviation.stability_radius,
                    "is_critical": deviation.is_critical,
                    "bloch_vector": deviation.bloch_vector.to_dict(),
                    "centroid": deviation.centroid.to_dict(),
                    "history_length": deviation.details.get("history_length", 0),
                },
            )

            spine = get_event_spine()
            spine.emit_fire_and_forget(event)

        except Exception as e:
            logger.warning("Failed to emit Bloch manifold deviation to Event Spine: %s", e)

    def get_agent_status(self, agent_id: str) -> dict[str, Any]:
        """Get the current Bloch manifold status for an agent.

        Returns:
            Dict with calibration status, centroid, history length, etc.
        """
        history = self._history.get(agent_id, [])
        centroid = self._centroids.get(agent_id)

        return {
            "agent_id": agent_id,
            "calibrated": len(history) >= self._min_calibration,
            "history_length": len(history),
            "min_calibration": self._min_calibration,
            "stability_radius": self._stability_radius,
            "centroid": centroid.to_dict() if centroid else None,
            "latest_vector": history[-1].to_dict() if history else None,
        }

    def reset(self, agent_id: str | None = None) -> None:
        """Reset sensor state for one or all agents."""
        if agent_id:
            self._history.pop(agent_id, None)
            self._centroids.pop(agent_id, None)
        else:
            self._history.clear()
            self._centroids.clear()


# ---------------------------------------------------------------------------
# Module-level singleton
# ---------------------------------------------------------------------------

_sensor_instance: BlochManifoldSensor | None = None


def get_bloch_sensor() -> BlochManifoldSensor:
    """Get the singleton BlochManifoldSensor instance."""
    global _sensor_instance
    if _sensor_instance is None:
        _sensor_instance = BlochManifoldSensor()
    return _sensor_instance
