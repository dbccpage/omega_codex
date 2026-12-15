"""
--- yaml
title: transition_zone
file_name: transition_zone.py
file_location: ~/anomalon/anomalon_kernel/gates/
status: Mature
invariance_level: Tier 1
logic_system: Heyting Algebra (Omega Classifier)
substrate: Python
references:
  - Anomalon Kernel, SAGA-005 Phase 4 (Sprint 153) — TransitionZone
---

TRANSITION ZONE: FALSE POSITIVE PREVENTION
===========================================

During a Goo -> Mature upgrade, a file's OmegaAssigner truth value may
temporarily be FALSE (no tests, no witnesses) even though the upgrade
is intentional and authorized.  Without a TransitionZone, the Sovereign
Inversion scanner would flag this as a regression — a false positive.

The TransitionZone declares that a file is *intentionally transitioning*
between lifecycle states.  While in the zone:

  - The file's effective Omega is INDETERMINATE (not FALSE, not TRUE).
  - Latch violations for the file are suspended (returned as warnings,
    not blocking errors).
  - The zone auto-expires after ``ttl_seconds`` to prevent indefinite
    suppression.

INVARIANTS:
  - A TransitionZone can only be created with a valid sprint_id.
  - Expired zones are inert (``is_active`` returns False).
  - The zone is immutable after creation.
"""

from __future__ import annotations

import time
from dataclasses import dataclass
from typing import Sequence

from anomalon_kernel.domain.invariants.heyting import Omega

# Default TTL: 7 days
DEFAULT_TTL_SECONDS: float = 7 * 24 * 3600.0

@dataclass(frozen=True, slots=True)
class TransitionZone:
    """Declares a file as intentionally transitioning between lifecycle states.

    Attributes:
        file_path:       Relative path of the file under transition.
        sprint_id:       Sprint authorizing the transition (e.g. "153").
        previous_omega:  Omega before the transition began.
        target_omega:    Omega the file is transitioning toward.
        created_at:      Timestamp when the zone was declared.
        ttl_seconds:     Time-to-live; zone expires after this duration.
    """

    file_path: str
    sprint_id: str
    previous_omega: Omega
    target_omega: Omega
    created_at: float
    ttl_seconds: float = DEFAULT_TTL_SECONDS

    def __post_init__(self) -> None:
        if not self.file_path:
            raise ValueError("file_path must be non-empty")
        if not self.sprint_id:
            raise ValueError("sprint_id must be non-empty")
        if self.ttl_seconds <= 0:
            raise ValueError(f"ttl_seconds must be positive, got {self.ttl_seconds}")

    @property
    def expires_at(self) -> float:
        """Timestamp when this zone expires."""
        return self.created_at + self.ttl_seconds

    @property
    def is_active(self) -> bool:
        """True if the zone has not expired."""
        return time.time() < self.expires_at

    @property
    def current_omega(self) -> Omega:
        """Effective Omega while in transition.

        During an active transition: INDETERMINATE (epistemic humility).
        After expiry: falls back to ``previous_omega``.
        """
        if self.is_active:
            return Omega.INDETERMINATE
        return self.previous_omega

class TransitionRegistry:
    """Registry of active TransitionZones.

    Provides O(1) lookup by file path and bulk expiry cleanup.
    """

    __slots__ = ("_zones",)

    def __init__(self) -> None:
        self._zones: dict[str, TransitionZone] = {}

    def declare(
        self,
        file_path: str,
        sprint_id: str,
        previous_omega: Omega = Omega.FALSE,
        target_omega: Omega = Omega.TRUE,
        ttl_seconds: float = DEFAULT_TTL_SECONDS,
    ) -> TransitionZone:
        """Declare a file as transitioning.

        Overwrites any existing zone for the same file_path.
        """
        zone = TransitionZone(
            file_path=file_path,
            sprint_id=sprint_id,
            previous_omega=previous_omega,
            target_omega=target_omega,
            created_at=time.time(),
            ttl_seconds=ttl_seconds,
        )
        self._zones[file_path] = zone
        return zone

    def is_in_transition(self, file_path: str) -> bool:
        """Check if a file is in an active transition zone."""
        zone = self._zones.get(file_path)
        if zone is None:
            return False
        return zone.is_active

    def get_zone(self, file_path: str) -> TransitionZone | None:
        """Return the zone for a file, or None."""
        return self._zones.get(file_path)

    def active_zones(self) -> Sequence[TransitionZone]:
        """Return all currently active zones."""
        return [z for z in self._zones.values() if z.is_active]

    def expired_zones(self) -> Sequence[TransitionZone]:
        """Return all expired zones."""
        return [z for z in self._zones.values() if not z.is_active]

    def cleanup_expired(self) -> int:
        """Remove all expired zones. Returns count removed."""
        expired = [fp for fp, z in self._zones.items() if not z.is_active]
        for fp in expired:
            del self._zones[fp]
        return len(expired)

    @property
    def count(self) -> int:
        """Total zones (active + expired)."""
        return len(self._zones)

    @property
    def active_count(self) -> int:
        """Active zones only."""
        return sum(1 for z in self._zones.values() if z.is_active)

__all__ = [
    "DEFAULT_TTL_SECONDS",
    "TransitionRegistry",
    "TransitionZone",
]
