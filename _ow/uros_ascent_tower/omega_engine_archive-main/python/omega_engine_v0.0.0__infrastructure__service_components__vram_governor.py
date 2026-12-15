"""
--- yaml
title: vram_governor
file_name: vram_governor.py
file_location: ~/anomalon/anomalon_kernel/infrastructure/service_components/vram_governor.py
status: Goo
invariance_level: Tier 0
logic_system: Subobject Classifier (Omega)
substrate: Python
---

VRAM swap governor: enforce 4GB protocol — max 3 local model swaps per minute.

Per kernel_tiered_inference § II.C: if a task requires more than 3 swaps per minute
between Monkey (qwen2.5:0.5b) and Jester (llama3.2:1b), bypass local T2 and call
Tier 3 API (e.g. Gemini Flash) instead.

Call record_model_swap() when switching between T1 and T2 local models.
Call should_use_local_t2() before deciding to load Jester; if False, route to T3 API.
"""

from __future__ import annotations

import threading
import time
from typing import Final

import structlog

logger = structlog.get_logger(__name__)

DEFAULT_MAX_SWAPS_PER_MINUTE: Final[int] = 3
WINDOW_SECONDS: Final[float] = 60.0


class VRAMGovernor:
    """Thread-safe governor that limits local T1/T2 model swaps per minute.

    When swap count in the last 60 seconds reaches max_swaps_per_minute,
    should_use_local_t2() returns False so callers bypass local T2 and use T3 API.
    """

    __slots__ = ("_timestamps", "_lock", "_max_swaps", "_window_secs")

    def __init__(
        self,
        max_swaps_per_minute: int = DEFAULT_MAX_SWAPS_PER_MINUTE,
        window_seconds: float = WINDOW_SECONDS,
    ) -> None:
        self._timestamps = []
        self._lock = threading.Lock()
        self._max_swaps = max_swaps_per_minute
        self._window_secs = window_seconds

    def record_model_swap(self) -> None:
        """Record a local model swap (Monkey <-> Jester). Call after switching T1/T2."""
        now = time.monotonic()
        with self._lock:
            self._timestamps.append(now)
            self._prune_old(now)
            n = len(self._timestamps)
        logger.debug(
            "vram_model_swap_recorded",
            swaps_in_window=n,
            max_allowed=self._max_swaps,
            window_secs=self._window_secs,
        )

    def _prune_old(self, now: float) -> None:
        cutoff = now - self._window_secs
        while self._timestamps and self._timestamps[0] < cutoff:
            self._timestamps.pop(0)

    def should_use_local_t2(self) -> bool:
        """Return True if local T2 (Jester) is allowed; False → use T3 API instead."""
        with self._lock:
            now = time.monotonic()
            self._prune_old(now)
            count = len(self._timestamps)
        ok = count < self._max_swaps
        if not ok:
            logger.info(
                "vram_governor_bypass_local_t2",
                swaps_in_window=count,
                max_allowed=self._max_swaps,
                reason="exceeded swaps per minute; route to Tier 3 API",
            )
        return ok
