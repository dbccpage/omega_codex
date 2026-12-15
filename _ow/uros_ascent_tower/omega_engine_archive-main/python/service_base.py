"""
--- yaml
title: service_base
file_name: service_base.py
file_location: ~/anomalon/anomalon_kernel/application/services/service_base.py
status: Mature
invariance_level: Tier 0
logic_system: Subobject Classifier (Omega)
substrate: Python
---

Engine base classes following ADR-034-001.

This module defines the abstract Engine base class that all Anomalon engines
implement, along with the EngineRegistry for engine discovery and inter-engine
communication.

RULES FRONT-GATE: Every Engine receives a RulesContext at construction time.
This is mandatory. Engines can query rules via self.rules.

Kernel contract (EngineInput, EngineOutput, process) lives in
anomalon_kernel.application.ports.engine_port; this module extends it with
registry, call_engine(), get_epistemic_score(), and rules access.
"""

from __future__ import annotations

import logging
import uuid
from abc import ABC, abstractmethod
from typing import TYPE_CHECKING, Any, Optional

from anomalon_kernel.application.ports.engine_port import (
    Engine as KernelEngine,
    EngineInput,
    EngineOutput,
)

if TYPE_CHECKING:
    from anomalon_kernel.domain.rules.rules_context import RulesContext
    from typing import Self

logger = logging.getLogger(__name__)


class EngineNotFoundError(Exception):
    """Raised when an engine is not found in the registry."""

    def __init__(self, engine_name: str, available_engines: list[str]) -> None:
        self.engine_name = engine_name
        self.available_engines = available_engines
        super().__init__(
            f"Engine '{engine_name}' not found. Available engines: {available_engines or ['(none registered)']}"
        )


class Engine(KernelEngine):
    """Backend engine: kernel process() + registry, call_engine(), get_epistemic_score().

    RULES FRONT-GATE: Every engine receives a RulesContext at construction.
    Access via self.rules. This is the mandatory contract for rule compliance.
    """

    def __init__(
        self,
        registry: EngineRegistry | None = None,
        rules_context: Optional[RulesContext] = None,
        worker_id: int = 0,
        poll_interval: float = 1.0,
        **kwargs: Any,
    ) -> None:
        """Initialize engine.

        Args:
            registry: The engine registry for inter-engine communication.
            rules_context: The loaded RulesContext from the front-gate.
                          If None, a warning is logged (for backward compat).
            worker_id: Unique identifier for this worker instance (for scaling).
            poll_interval: Seconds between poll attempts when in background mode.
        """
        super().__init__(**kwargs)
        self._registry = registry
        self._rules_context = rules_context
        self.worker_id = worker_id
        self.poll_interval = poll_interval
        self._running = False
        self._blob_state: dict[str, dict[str, Any]] = {}

        # Metrics
        self._jobs_processed = 0
        self._jobs_succeeded = 0
        self._jobs_failed = 0

        # Warn if rules not provided (backward compatibility)
        if rules_context is None:
            logger.warning(
                f"Engine {getattr(self, 'name', self.__class__.__name__)} initialized without RulesContext. "
                "This is deprecated. Use load_evolved_engines() or pass rules_context explicitly."
            )

    @property
    def rules(self) -> Optional[RulesContext]:
        """Access the loaded RulesContext.

        Returns:
            The RulesContext if provided at construction, None otherwise.
            Engines should check for None and handle gracefully.
        """
        return self._rules_context

    def get_rule(self, rule_id: str) -> Any:
        """Get a specific rule by ID.

        Convenience method that delegates to self.rules.get_rule().

        Args:
            rule_id: The rule identifier (e.g., "082", "ANOMALON 05")

        Returns:
            The Rule if found and rules loaded, None otherwise.
        """
        if self._rules_context is None:
            return None
        return self._rules_context.get_rule(rule_id)

    def __init_subclass__(cls, **kwargs: Any) -> None:
        """Validate that subclasses define required attributes."""
        super().__init_subclass__(**kwargs)
        if not getattr(cls, "name", None) and not getattr(cls, "__abstractmethods__", None):
            raise TypeError(f"Engine subclass {cls.__name__} must define 'name' class attribute")

    @abstractmethod
    async def process(self, input: EngineInput) -> EngineOutput:
        """Main processing method. Implemented by each engine.

        Args:
            input: The engine input containing content and context.

        Returns:
            EngineOutput with processing results.
        """

    async def call_engine(self, engine_name: str, input: EngineInput) -> EngineOutput:
        """Call another engine for inter-engine collaboration.

        Args:
            engine_name: Name of the engine to call.
            input: Input to pass to the target engine.

        Returns:
            EngineOutput from the target engine.

        Raises:
            RuntimeError: If no registry is configured.
            EngineNotFoundError: If the target engine is not found.
        """
        if self._registry is None:
            raise RuntimeError(f"Engine {self.name} has no registry configured. Cannot call other engines.")

        engine = self._registry.get(engine_name)
        if engine is None:
            raise EngineNotFoundError(engine_name, self._registry.list_engines())

        return await engine.process(input)

    async def get_epistemic_score(self, content: str) -> float:
        """Get epistemic quality score from War Engine.

        All content-producing engines should call this before output.
        The War Engine evaluates content for:
        - Hedging language (honest uncertainty)
        - Source citations
        - Falsifiable claims
        - Absence of manipulation patterns

        Args:
            content: Text content to evaluate.

        Returns:
            Score from 0.0 (low quality/bullshit) to 1.0 (high quality).
            Returns 0.5 if WE is not available.
        """
        try:
            result = await self.call_engine(
                "war",
                EngineInput(
                    request_id=str(uuid.uuid4()),
                    content={"text": content, "task": "epistemic_score"},
                ),
            )
            if result.success and isinstance(result.result, dict):
                score = result.result.get("score")
                if score is None:
                    logger.warning("War Engine returned success but no 'score' field. Returning fallback score 0.5.")
                    return 0.5
                return float(score)
            logger.warning(
                "War Engine returned unsuccessful response: %s. Returning fallback score 0.5.",
                result.error,
            )
            return 0.5
        except (RuntimeError, EngineNotFoundError) as e:
            # WE not available, return neutral score with warning
            logger.warning(
                "War Engine unavailable (%s). Returning fallback score 0.5.",
                type(e).__name__,
            )
            return 0.5

    async def submit_blob1(self, task_code: str, predictions: dict[str, Any]) -> str:
        """Submit BLOB1 (start evaluation) for calibration tracking.

        Args:
            task_code: Identifier for this task/operation.
            predictions: Dictionary containing at minimum 'p_success' (0.0-1.0).

        Returns:
            Evaluation ID to use when submitting BLOB2.
        """
        eval_id = str(uuid.uuid4())
        self._blob_state[eval_id] = {
            "task_code": task_code,
            "predictions": predictions,
        }
        # TODO: Integration point for MCP submit_evaluation_start
        return eval_id

    async def submit_blob2(self, eval_id: str, actuals: dict[str, Any]) -> float:
        """Submit BLOB2 (end evaluation) and compute Brier score.

        Args:
            eval_id: The evaluation ID from submit_blob1.
            actuals: Dictionary containing at minimum 'actual' (0 or 1).

        Returns:
            Brier score: (prediction - actual)^2. Lower is better.

        Raises:
            ValueError: If no BLOB1 found for the given eval_id.
        """
        blob1 = self._blob_state.get(eval_id)
        if blob1 is None:
            raise ValueError(f"No BLOB1 found for evaluation ID: {eval_id}")

        # Compute Brier score
        p_success = blob1["predictions"].get("p_success", 0.5)
        actual = actuals.get("actual", 0)
        brier_score = (p_success - actual) ** 2

        logger.info(
            "Calibration Check: Engine=%s Task=%s BrierScore=%.4f (P=%.2f, A=%d)",
            self.name,
            blob1["task_code"],
            brier_score,
            p_success,
            actual,
        )

        # Clean up state
        del self._blob_state[eval_id]

        # TODO: Integration point for MCP submit_evaluation_end
        return brier_score

    # === Background Worker Pattern (Unified from service_lib) ===

    async def run_once(self) -> bool:
        """Process a single job if available.

        Subclasses should override this or implement acquire_job/process_job triad.
        Returns: True if a job was processed, False if queue was empty.
        """
        return False

    async def run_forever(self) -> None:
        """Run the engine in a continuous background loop."""
        self._running = True
        logger.info(f"Engine {self.name} starting worker loop (WorkerID={self.worker_id})")

        import asyncio

        while self._running:
            try:
                had_job = await self.run_once()
                if not had_job:
                    await asyncio.sleep(self.poll_interval)
            except asyncio.CancelledError:
                break
            except Exception as e:
                logger.exception(f"Engine {self.name} worker loop error: {e}")
                await asyncio.sleep(self.poll_interval)

    def stop(self) -> None:
        """Signal the worker loop to stop gracefully."""
        self._running = False

    def sign_result(self, result: Any) -> tuple[str, str]:
        """Sign the result using the instance's cryptographic key.

        Note: Currently uses a deterministic mock signature for internal swarm consistency.
        In production (US Regulatory Mode), this would use a HSM-backed Ed25519 key.
        """
        import hashlib

        result_str = str(result)
        # Identity-based signature
        sig_base = f"{self.name}:{result_str}"
        signature = hashlib.sha256(sig_base.encode()).hexdigest()
        # Mock public key
        public_key = hashlib.sha256(self.name.encode()).hexdigest()[:16]
        return signature, public_key


class EngineRegistry:
    """Registry for engine lookup and discovery.

    The registry provides:
    - Engine registration and lookup by name
    - Singleton pattern via get_global_registry()
    - Circular dependency prevention

    Example:
        registry = EngineRegistry()
        registry.register(MyEngine(registry))
        registry.register(AnotherEngine(registry))

        engine = registry.get("my_engine")
        result = await engine.process(input)
    """

    _global_instance: EngineRegistry | None = None

    def __init__(self) -> None:
        """Initialize empty registry."""
        self._engines: dict[str, Engine] = {}

    @classmethod
    def get_global_registry(cls) -> EngineRegistry:
        """Get the global singleton registry instance.

        Returns:
            The global EngineRegistry instance.
        """
        if cls._global_instance is None:
            cls._global_instance = cls()
        return cls._global_instance

    @classmethod
    def reset_global_registry(cls) -> None:
        """Reset the global registry (mainly for testing)."""
        cls._global_instance = None

    def register(self, engine: Engine) -> None:
        """Register an engine.

        Args:
            engine: The engine instance to register.

        Raises:
            ValueError: If an engine with the same name is already registered.
        """
        if engine.name in self._engines:
            raise ValueError(
                f"Engine '{engine.name}' is already registered. Use unregister() first if you want to replace it."
            )
        self._engines[engine.name] = engine

    def unregister(self, name: str) -> Engine | None:
        """Unregister an engine by name.

        Args:
            name: Name of the engine to unregister.

        Returns:
            The unregistered engine, or None if not found.
        """
        return self._engines.pop(name, None)

    def get(self, name: str) -> Engine | None:
        """Get engine by name.

        Args:
            name: Name of the engine to retrieve.

        Returns:
            The engine instance, or None if not found.
        """
        return self._engines.get(name)

    def list_engines(self) -> list[str]:
        """List all registered engine names.

        Returns:
            List of engine names in registration order.
        """
        return list(self._engines.keys())

    def __contains__(self, name: str) -> bool:
        """Check if an engine is registered."""
        return name in self._engines

    def __len__(self) -> int:
        """Return the number of registered engines."""
        return len(self._engines)
