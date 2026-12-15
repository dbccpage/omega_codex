"""
--- yaml
title: vectorization_handler
file_name: vectorization_handler.py
file_location: ~/anomalon/anomalon_kernel/application/services/vectorization_handler.py
status: Goo
invariance_level: Tier 0
logic_system: Subobject Classifier (Omega)
substrate: Python
---
"""

from __future__ import annotations

"""
--- yaml
title: Async Vectorization Handler
file_name: vectorization_handler.py
file_location: ~/anomalon/anomalon_kernel/engines/
status: Diamond
invariance_level: Tier 6 (Synthesis)
logic_system: Event-Driven / Post-Commit Hook
substrate: Python / Threading
---

The AsyncVectorizationHandler.

Called after the Diamond Press successfully crystallizes a Lambda.
It embeds the intent + code and upserts it into the Vector Index
in a background thread so the main loop is not blocked.

This is the "Write Head" that was described as "severed" in 
anomalon_evolution_systems.md. Wiring this connects the output
of the Diamond Press to the input of the Recognition Gate.

Architecture:
    Diamond Press -> on_crystallize(intent, path, code)
                        |
                        v
                  [Background Thread]
                        |
                        v
                  Memory Bridge.commit_lambda()
                        |
                        v
                  Vector Index (FSM: .intelligence/vector_index.json)
"""

import logging
import threading

logger = logging.getLogger(__name__)


class AsyncVectorizationHandler:
    """
    Background vectorization handler for the Diamond Press.

    On each crystallization event:
    1. Spawns a background thread.
    2. Embeds the intent via Ollama.
    3. Upserts into the Sovereign Vector Index.
    4. Logs the result.

    The main thread is never blocked. If vectorization fails,
    the UMI hash-based index still provides O(1) lookup.
    Vectorization is best-effort, additive-only.
    """

    def __init__(self):
        self._pending = 0
        self._completed = 0
        self._failed = 0
        self._lock = threading.Lock()

    def on_crystallize(
        self,
        intent_text: str,
        lambda_path: str,
        code: str = "",
    ):
        """
        Called after a successful Diamond Press crystallization.
        Schedules background vectorization.
        """
        with self._lock:
            self._pending += 1

        thread = threading.Thread(
            target=self._vectorize,
            args=(intent_text, lambda_path, code),
            daemon=True,
            name=f"vectorize-{self._pending}",
        )
        thread.start()

    def _vectorize(self, intent: str, path: str, code: str):
        """Background vectorization worker."""
        try:
            from anomalon_kernel.application.services.memory_bridge import MEMORY_BRIDGE

            result = MEMORY_BRIDGE.commit_lambda(
                intent_text=intent,
                lambda_path=path,
                code=code,
            )

            with self._lock:
                self._pending -= 1
                if result.is_ok:
                    self._completed += 1
                    logger.info(
                        f"AsyncVectorize: Committed {path} "
                        f"(total={self._completed})"
                    )
                else:
                    self._failed += 1
                    logger.warning(
                        f"AsyncVectorize: Failed for {path}: "
                        f"{result.unwrap_err()}"
                    )

        except Exception as e:
            with self._lock:
                self._pending -= 1
                self._failed += 1
            logger.error(f"AsyncVectorize: Exception for {path}: {e}")

    @property
    def stats(self) -> dict:
        """Return handler statistics."""
        with self._lock:
            return {
                "pending": self._pending,
                "completed": self._completed,
                "failed": self._failed,
            }


# ---------------------------------------------------------------------------
# Singleton
# ---------------------------------------------------------------------------

VECTORIZATION_HANDLER = AsyncVectorizationHandler()
