"""
--- yaml
title: pipeline
file_name: pipeline.py
file_location: ~/anomalon/anomalon_kernel/application/services/pipeline.py
status: Goo
invariance_level: Tier 0
logic_system: Subobject Classifier (Omega)
substrate: Python
---
"""

from __future__ import annotations

"""
--- yaml
title: sovereign_pipeline
file_name: pipeline.py
file_location: ~/anomalon/anomalon_kernel/engines/
status: Diamond
invariance_level: Tier 15 (Integration)
logic_system: Kleisli(Result) / O(1) Interceptor
substrate: Python
---
"""

"""
The Sovereign Pipeline (GodPipeline).

Entry point for all intent processing.  Queries the UMI and Memory Bridge
before spawning any agents, achieving O(1) retrieval for previously
crystallized solutions.

Flow:
    1.  Hash-based UMI lookup (O(1), 0 tokens).
    2.  Semantic vector recognition (O(N), 0 tokens).
    3.  Full Diamond Press pipeline (expensive, multi-agent).

All morphisms in Kleisli(Result).
"""

import logging
from pathlib import Path
from typing import Any

from anomalon_kernel.omega_py.omega_engine import OmegaEngine, OmegaVerdict
from anomalon_kernel.domain.primitives.result import Err, Ok, Result
from anomalon_kernel.application.services.crystallizer import (
    INTERCEPTOR,
    SovereignInterceptor,
)
from anomalon_kernel.application.services.memory_bridge import MEMORY_BRIDGE, MemoryBridge

logger = logging.getLogger(__name__)

# The Omega Engine - The Singular Truth Function
_OMEGA_ENGINE: OmegaEngine | None = None


def _get_omega_engine() -> OmegaEngine:
    """Lazy-load the Omega Engine singleton."""
    global _OMEGA_ENGINE
    if _OMEGA_ENGINE is None:
        _OMEGA_ENGINE = OmegaEngine(Path("."))
    return _OMEGA_ENGINE


class SovereignPipeline:
    """
    The GodPipeline -- fast-path lookup before spawning any agents.

    Implements the three-tier intent resolution:
        Tier 0: Hash-exact UMI match   -> execute lambda, 0 tokens
        Tier R: Semantic vector match   -> execute lambda, 0 tokens
        Tier N: Diamond Press fallback  -> full multi-agent cost
    """

    def __init__(
        self,
        interceptor: SovereignInterceptor | None = None,
        memory_bridge: MemoryBridge | None = None,
    ) -> None:
        self.interceptor = interceptor or INTERCEPTOR
        self.memory_bridge = memory_bridge or MEMORY_BRIDGE

    def run_intent(
        self,
        user_intent: str,
        *args: Any,
        **kwargs: Any,
    ) -> Result[Any, str]:
        """
        Process a user intent through the three-tier resolution stack.

        Returns Ok(result) if a hardened lambda was found and executed,
        or Err(reason) if the intent must be handled by the Diamond Press.

        The Omega Engine is invoked FIRST. If it returns Coal (False),
        the pipeline stops and the Jester is summoned.
        """
        # ---- Tier Ω: OmegaEngine Truth Audit ----
        omega = _get_omega_engine()
        omega_result = omega.classify(file_filter="*.py", max_files=50)
        if omega_result.verdict == OmegaVerdict.COAL:
            logger.error(
                "OmegaEngine returned COAL. %d critical violations. Pipeline halted.",
                omega_result.error_count,
            )
            return Err(
                f"OmegaEngine: COAL verdict. {omega_result.error_count} critical violations. "
                "Jester must be summoned before proceeding."
            )
        logger.debug(
            "OmegaEngine: %s verdict. %d violations.",
            omega_result.verdict.value,
            len(omega_result.violations),
        )

        # ---- Tier 0: Hash-exact UMI lookup (O(1)) ----
        intercept_result = self.interceptor.intercept(user_intent)
        if intercept_result.is_ok:
            logger.info("SovereignPipeline: Tier-0 HIT (hash-exact). 0 tokens.")
            entry_data = intercept_result.unwrap()

            # If caller passed args, try to invoke the lambda with them
            if args or kwargs:
                return self._invoke_from_path(
                    Path(entry_data["path"]), *args, **kwargs
                )
            return intercept_result

        # ---- Tier R: Semantic vector recognition ----
        recognition = self.memory_bridge.is_recognized(user_intent)
        if recognition.is_ok:
            entry, similarity = recognition.unwrap()
            logger.info(
                f"SovereignPipeline: Tier-R HIT (sim={similarity:.4f}). 0 tokens."
            )

            if args or kwargs:
                return self._invoke_from_path(
                    Path(entry.lambda_path), *args, **kwargs
                )
            return Ok({
                "source": "vector_memory",
                "path": entry.lambda_path,
                "similarity": similarity,
                "tokens_spent": 0,
            })

        # ---- Tier N: No cached solution -- fall back to Diamond Press ----
        return Err(
            "No cached solution for intent. "
            "Diamond Press must be spawned (full cost)."
        )

    def _invoke_from_path(
        self,
        path: Path,
        *args: Any,
        **kwargs: Any,
    ) -> Result[Any, str]:
        """Load and execute a hardened lambda from its file path."""
        try:
            from backend.hardened_lambdas import load_lambda_by_path

            fn = load_lambda_by_path(path)
            result = fn(*args, **kwargs)
            return Ok(result)
        except Exception as exc:
            return Err(f"Failed to execute hardened lambda {path}: {exc}")


# ---------------------------------------------------------------------------
# Singleton
# ---------------------------------------------------------------------------

PIPELINE = SovereignPipeline()
