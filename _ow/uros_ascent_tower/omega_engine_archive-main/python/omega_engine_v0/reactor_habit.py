"""
--- yaml
title: reactor_habit
file_name: reactor_habit.py
file_location: ~/anomalon/anomalon_kernel/omega_py/reactor_habit.py
status: Goo
invariance_level: Tier 0
logic_system: Subobject Classifier (Ω)
substrate: Python
description: >
  Reactor Habit -- Crystallize (lattice_topology, best_transform) into HardenedLambda.
  Tracks (topology, transform) pairs from ReactorResult. When the same topology
  consistently produces the same optimal transform across N runs, crystallize:
  HardenedLambda { input: topology, output: transform, confidence: 1.0 }.
  The crystallizer then short-circuits the reactor: if a hardened lambda exists
  for the input topology, skip Thompson sampling and use that transform (or return
  a cached Diamond result). Closes the loop: explore -> discover -> harden -> deterministic.
---
"""

from __future__ import annotations

import logging
from dataclasses import dataclass, field
from enum import Enum
from typing import Any

logger = logging.getLogger(__name__)

__all__ = [
    "ReactorHabit",
    "ReactorHardenedLambda",
    "ReactorCrystallizationEvent",
    "topology_from_hamiltonian_label",
]


def topology_from_hamiltonian_label(label: str) -> str:
    """
    Derive a topology key from a Hamiltonian label for habit tracking.

    Examples: "chain_6_t1" → "chain", "ring_8_t1" → "ring", "hubbard_1d_4_t1_U2" → "hubbard_1d".
    Bipartite vs non-bipartite is implied by the transform (Marshall → bipartite).
    """
    if not label:
        return "unknown"
    parts = label.split("_")
    if not parts:
        return "unknown"
    # First segment is topology class (chain, ring, hubbard_1d, etc.)
    return parts[0].lower()


# =============================================================================
# Crystallization events (mirror habit_crystallizer.rs)
# =============================================================================


class ReactorCrystallizationEvent(str, Enum):
    """What happened when we observed a (topology, transform) pair."""

    FIRST_SEEN = "first_seen"
    CONVERGING = "converging"  # (count, remaining)
    DIVERGED = "diverged"      # (old_count,)
    READY_TO_HARDEN = "ready_to_harden"  # (count, total_cost_saved, source)
    ALREADY_HARDENED = "already_hardened"


# =============================================================================
# Hardened lambda record (reactor domain)
# =============================================================================


@dataclass(frozen=True)
class ReactorHardenedLambda:
    """
    Crystallized reactor rule: input topology → output transform.

    When a pattern repeats N times, the habit produces this.
    Pipeline uses it to short-circuit: skip reactor and use output transform.
    """

    input_topology: str
    output_transform: str
    confidence: float = 1.0
    observation_count: int = 0

    def to_dict(self) -> dict[str, Any]:
        return {
            "input": self.input_topology,
            "output": self.output_transform,
            "confidence": self.confidence,
            "observation_count": self.observation_count,
        }


# =============================================================================
# Reactor Habit
# =============================================================================


@dataclass
class _PatternRecord:
    consecutive_hits: int = 0
    stable_transform: str = ""
    total_cost: float = 0.0
    source: str = "reactor"
    hardened: bool = False


@dataclass
class ReactorHabit:
    """
    Tracks (lattice_topology, best_transform) from reactor runs.

    When the same topology consistently produces the same transform across
    convergence_threshold runs, crystallize to a HardenedLambda and short-circuit
    future runs for that topology.
    """

    convergence_threshold: int = 5
    min_cost_to_harden: float = 0.0
    _patterns: dict[str, _PatternRecord] = field(default_factory=dict)
    _hardened: dict[str, ReactorHardenedLambda] = field(default_factory=dict)
    _total_observations: int = 0

    def observe(
        self,
        topology: str,
        best_transform: str,
        cost: float = 1.0,
        source: str = "reactor",
    ) -> tuple[ReactorCrystallizationEvent, dict[str, Any] | None]:
        """
        Record a (topology, transform) pair and return what happened.

        Returns:
            (event, payload). payload is set for CONVERGING (count, remaining),
            READY_TO_HARDEN (count, cost_saved, source), DIVERGED (old_count).
        """
        self._total_observations += 1
        payload: dict[str, Any] | None = None

        if topology in self._hardened:
            return ReactorCrystallizationEvent.ALREADY_HARDENED, None

        if topology in self._patterns:
            rec = self._patterns[topology]
            if rec.stable_transform == best_transform:
                rec.consecutive_hits += 1
                rec.total_cost += cost
                if rec.consecutive_hits >= self.convergence_threshold and rec.total_cost >= self.min_cost_to_harden:
                    avg_cost = rec.total_cost / rec.consecutive_hits
                    payload = {
                        "count": rec.consecutive_hits,
                        "total_cost_saved": avg_cost,
                        "source": rec.source,
                    }
                    return ReactorCrystallizationEvent.READY_TO_HARDEN, payload
                remaining = self.convergence_threshold - rec.consecutive_hits
                payload = {"count": rec.consecutive_hits, "remaining": remaining}
                return ReactorCrystallizationEvent.CONVERGING, payload
            # Diverged: different transform
            old_count = rec.consecutive_hits
            rec.consecutive_hits = 1
            rec.stable_transform = best_transform
            rec.total_cost = cost
            rec.source = source
            payload = {"old_count": old_count}
            return ReactorCrystallizationEvent.DIVERGED, payload

        # First time seeing this topology
        self._patterns[topology] = _PatternRecord(
            consecutive_hits=1,
            stable_transform=best_transform,
            total_cost=cost,
            source=source,
        )
        return ReactorCrystallizationEvent.FIRST_SEEN, None

    def mark_hardened(
        self,
        topology: str,
        output_transform: str,
        observation_count: int = 0,
    ) -> ReactorHardenedLambda:
        """
        Crystallize a pattern into a HardenedLambda after ReadyToHarden.

        Call this when observe() returns READY_TO_HARDEN. Stores the rule
        so is_hardened(topology) and get_hardened_transform(topology) work.
        """
        if topology in self._hardened:
            return self._hardened[topology]
        rec = self._patterns.get(topology)
        if rec is None:
            raise ValueError(f"topology {topology!r} not tracked")
        if rec.consecutive_hits < self.convergence_threshold:
            raise ValueError(
                f"topology {topology!r} not converged: {rec.consecutive_hits}/{self.convergence_threshold}"
            )
        h = ReactorHardenedLambda(
            input_topology=topology,
            output_transform=output_transform,
            confidence=1.0,
            observation_count=observation_count or rec.consecutive_hits,
        )
        self._hardened[topology] = h
        rec.hardened = True
        logger.info(
            "reactor_habit_hardened",
            topology=topology,
            transform=output_transform,
            count=h.observation_count,
        )
        return h

    def is_hardened(self, topology: str) -> bool:
        """True if this topology has been crystallized."""
        return topology in self._hardened

    def get_hardened_transform(self, topology: str) -> str | None:
        """Return the crystallized transform for this topology, or None."""
        h = self._hardened.get(topology)
        return h.output_transform if h else None

    def get_hardened(self, topology: str) -> ReactorHardenedLambda | None:
        """Return the full HardenedLambda for this topology, or None."""
        return self._hardened.get(topology)

    def list_hardened(self) -> list[ReactorHardenedLambda]:
        """Return all crystallized rules."""
        return list(self._hardened.values())
