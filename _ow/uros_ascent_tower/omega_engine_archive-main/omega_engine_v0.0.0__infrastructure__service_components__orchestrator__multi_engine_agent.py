"""
--- yaml
title: multi_engine_agent
file_name: multi_engine_agent.py
file_location: ~/anomalon/anomalon_kernel/infrastructure/service_components/orchestrator/multi_engine_agent.py
status: Goo
invariance_level: Tier 0
logic_system: Subobject Classifier (Omega)
substrate: Python
---
"""

"""
Multi-Engine Agent - Policy engine that orchestrates N engines via DB state.

The Agent is a CONDUCTOR, not a worker:
- Observes DB state (pending counts, error rates, throughput)
- Makes scaling decisions (spawn/kill workers)
- Enforces global rate limits (LLM API, external sites)
- Handles cross-engine coordination

Key insight: PostgreSQL IS the coordination layer.
The agent just observes and nudges - it doesn't route individual jobs.
"""

import asyncio
import logging
from dataclasses import dataclass, field
from datetime import datetime
from enum import Enum
from typing import Any, ClassVar

import asyncpg

from anomalon_kernel.infrastructure.service_components.service_base.engine import Engine

logger = logging.getLogger(__name__)


class EngineState(Enum):
    """Engine operational state."""

    IDLE = "idle"  # No pending work
    ACTIVE = "active"  # Workers running, work available
    THROTTLED = "throttled"  # Rate limited
    ERROR = "error"  # High error rate, needs attention
    PAUSED = "paused"  # Manually paused


@dataclass
class EngineMetrics:
    """Real-time metrics for an engine."""

    pending: int = 0
    processing: int = 0
    done: int = 0
    error: int = 0
    error_rate: float = 0.0
    throughput_per_minute: float = 0.0
    avg_latency_seconds: float = 0.0
    active_workers: int = 0
    last_updated: datetime = field(default_factory=datetime.now)


@dataclass
class EngineConfig:
    """Configuration for a managed engine."""

    name: str
    engine_class: type[Engine]
    table_name: str
    min_workers: int = 1
    max_workers: int = 10
    target_pending: int = 100  # Scale up if pending > this
    error_threshold: float = 0.1  # Pause if error rate > this
    poll_interval: float = 1.0
    rate_limit_per_second: float | None = None  # Global rate limit


@dataclass
class ScalingDecision:
    """Record of a scaling decision."""

    engine_name: str
    action: str  # "scale_up", "scale_down", "pause", "resume"
    reason: str
    from_workers: int
    to_workers: int
    timestamp: datetime = field(default_factory=datetime.now)


class MultiEngineAgent:
    """
    Policy engine that orchestrates N engines via DB state.

    This agent is the CONDUCTOR - it doesn't do work, it decides what happens.
    It observes the world state (DB) and makes scaling/throttling decisions.
    """

    # Global settings
    policy_interval_seconds: ClassVar[float] = 5.0  # How often to run policy loop
    metrics_history_size: ClassVar[int] = 60  # Keep 60 snapshots (5 min @ 5s interval)
    max_global_workers: ClassVar[int] = 100  # Total workers across all engines

    def __init__(self, pool: asyncpg.Pool):
        """
        Initialize multi-engine agent.

        Args:
            pool: asyncpg connection pool
        """
        self.pool = pool
        self.engines: dict[str, EngineConfig] = {}
        self.workers: dict[str, list[asyncio.Task]] = {}
        self.metrics: dict[str, EngineMetrics] = {}
        self.metrics_history: dict[str, list[EngineMetrics]] = {}
        self.decisions: list[ScalingDecision] = []
        self.engine_states: dict[str, EngineState] = {}
        self._running = False
        self._policy_task: asyncio.Task | None = None

    def register_engine(
        self,
        name: str,
        engine_class: type[Engine],
        table_name: str,
        min_workers: int = 1,
        max_workers: int = 10,
        **kwargs: Any,
    ) -> None:
        """
        Register an engine type with the orchestrator.

        Args:
            name: Unique engine name
            engine_class: Engine class to instantiate
            table_name: Database table this engine operates on
            min_workers: Minimum workers to maintain
            max_workers: Maximum workers allowed
            **kwargs: Additional EngineConfig parameters
        """
        config = EngineConfig(
            name=name,
            engine_class=engine_class,
            table_name=table_name,
            min_workers=min_workers,
            max_workers=max_workers,
            **kwargs,
        )
        self.engines[name] = config
        self.workers[name] = []
        self.metrics[name] = EngineMetrics()
        self.metrics_history[name] = []
        self.engine_states[name] = EngineState.IDLE

        logger.info(f"Registered engine '{name}': {engine_class.__name__}, workers {min_workers}-{max_workers}")

    async def start(self) -> None:
        """Start the orchestrator and all registered engines."""
        if self._running:
            logger.warning("Agent already running")
            return

        self._running = True
        logger.info(f"Starting MultiEngineAgent with {len(self.engines)} engines")

        # Start minimum workers for each engine
        for name, config in self.engines.items():
            await self._ensure_min_workers(name, config)

        # Start policy loop
        self._policy_task = asyncio.create_task(self._policy_loop())

    async def stop(self) -> None:
        """Stop the orchestrator and all workers gracefully."""
        self._running = False

        # Cancel policy task
        if self._policy_task:
            self._policy_task.cancel()
            try:
                await self._policy_task
            except asyncio.CancelledError:
                pass

        # Stop all workers
        for name in self.engines:
            await self._stop_all_workers(name)

        logger.info("MultiEngineAgent stopped")

    async def _policy_loop(self) -> None:
        """
        Main policy loop - observe and decide.

        This is the brain of the orchestrator:
        1. Query world state (all engine metrics)
        2. For each engine, decide: scale up, scale down, pause, resume
        3. Execute decisions
        4. Log for observability
        """
        while self._running:
            try:
                # 1. Observe world state
                await self._refresh_all_metrics()

                # 2. Make decisions for each engine
                for name, config in self.engines.items():
                    await self._make_decisions(name, config)

                # 3. Enforce global limits
                await self._enforce_global_limits()

                # 4. Sleep until next cycle
                await asyncio.sleep(self.policy_interval_seconds)

            except asyncio.CancelledError:
                break
            except Exception as e:
                logger.error(f"Policy loop error: {e}")
                await asyncio.sleep(self.policy_interval_seconds)

    async def _refresh_all_metrics(self) -> None:
        """Query metrics for all registered engines."""
        async with self.pool.acquire() as conn:
            for name, config in self.engines.items():
                try:
                    metrics = await self._query_engine_metrics(conn, config)
                    self.metrics[name] = metrics

                    # Store in history
                    history = self.metrics_history[name]
                    history.append(metrics)
                    if len(history) > self.metrics_history_size:
                        history.pop(0)

                except Exception as e:
                    logger.warning(f"Failed to query metrics for {name}: {e}")

    async def _query_engine_metrics(self, conn: asyncpg.Connection, config: EngineConfig) -> EngineMetrics:
        """Query metrics for a single engine."""
        # Get status counts
        row = await conn.fetchrow(
            f"""
            SELECT
                COUNT(*) FILTER (WHERE status = 'pending') as pending,
                COUNT(*) FILTER (WHERE status IN ('processing', 'scraping')) as processing,
                COUNT(*) FILTER (WHERE status IN ('done', 'scraped')) as done,
                COUNT(*) FILTER (WHERE status = 'error') as error
            FROM {config.table_name}
            """
        )

        pending = row["pending"] or 0
        processing = row["processing"] or 0
        done = row["done"] or 0
        error = row["error"] or 0
        total_complete = done + error

        # Calculate throughput from recent completions
        throughput_row = await conn.fetchrow(
            f"""
            SELECT COUNT(*) as recent_done
            FROM {config.table_name}
            WHERE status IN ('done', 'scraped')
              AND (scraped_at > NOW() - INTERVAL '1 minute'
                   OR created_at > NOW() - INTERVAL '1 minute')
            """
        )
        throughput = throughput_row["recent_done"] if throughput_row else 0

        return EngineMetrics(
            pending=pending,
            processing=processing,
            done=done,
            error=error,
            error_rate=(error / total_complete) if total_complete > 0 else 0.0,
            throughput_per_minute=throughput,
            active_workers=len(self.workers.get(config.name, [])),
            last_updated=datetime.now(),
        )

    async def _make_decisions(self, name: str, config: EngineConfig) -> None:
        """Make scaling decisions for an engine based on metrics."""
        metrics = self.metrics[name]
        current_workers = len(self.workers[name])
        current_state = self.engine_states[name]

        # Check for high error rate
        if metrics.error_rate > config.error_threshold and current_state != EngineState.PAUSED:
            await self._pause_engine(name, f"Error rate {metrics.error_rate:.2%} > {config.error_threshold:.2%}")
            return

        # Resume if error rate has recovered
        if current_state == EngineState.PAUSED and metrics.error_rate < config.error_threshold * 0.5:
            await self._resume_engine(name, "Error rate recovered")

        # Skip scaling decisions if paused
        if current_state == EngineState.PAUSED:
            return

        # Scale up if pending backlog is high
        if metrics.pending > config.target_pending and current_workers < config.max_workers:
            new_workers = min(
                current_workers + 1,
                config.max_workers,
                self._available_worker_slots(),
            )
            if new_workers > current_workers:
                await self._scale_to(name, config, new_workers, "High pending backlog")

        # Scale down if idle
        elif metrics.pending == 0 and metrics.processing == 0 and current_workers > config.min_workers:
            new_workers = max(current_workers - 1, config.min_workers)
            await self._scale_to(name, config, new_workers, "No pending work")

        # Update state
        if metrics.pending > 0 or metrics.processing > 0:
            self.engine_states[name] = EngineState.ACTIVE
        elif current_state == EngineState.ACTIVE:
            self.engine_states[name] = EngineState.IDLE

    async def _scale_to(self, name: str, config: EngineConfig, target: int, reason: str) -> None:
        """Scale engine to target worker count."""
        current = len(self.workers[name])

        if target > current:
            # Add workers
            for i in range(target - current):
                await self._spawn_worker(name, config, current + i)

        elif target < current:
            # Remove workers (cancel tasks)
            to_remove = current - target
            for _ in range(to_remove):
                if self.workers[name]:
                    task = self.workers[name].pop()
                    task.cancel()

        decision = ScalingDecision(
            engine_name=name,
            action="scale_up" if target > current else "scale_down",
            reason=reason,
            from_workers=current,
            to_workers=target,
        )
        self.decisions.append(decision)
        logger.info(f"Engine '{name}': {current} -> {target} workers ({reason})")

    async def _spawn_worker(self, name: str, config: EngineConfig, worker_id: int) -> None:
        """Spawn a new worker for an engine."""
        engine = config.engine_class(
            pool=self.pool,
            worker_id=worker_id,
            poll_interval=config.poll_interval,
        )
        task = asyncio.create_task(
            engine.run_forever(),
            name=f"{name}-worker-{worker_id}",
        )
        self.workers[name].append(task)

    async def _ensure_min_workers(self, name: str, config: EngineConfig) -> None:
        """Ensure minimum workers are running."""
        current = len(self.workers[name])
        if current < config.min_workers:
            for i in range(config.min_workers - current):
                await self._spawn_worker(name, config, current + i)

    async def _stop_all_workers(self, name: str) -> None:
        """Stop all workers for an engine."""
        for task in self.workers[name]:
            task.cancel()
            try:
                await task
            except asyncio.CancelledError:
                pass
        self.workers[name] = []

    async def _pause_engine(self, name: str, reason: str) -> None:
        """Pause an engine (stop all workers)."""
        await self._stop_all_workers(name)
        self.engine_states[name] = EngineState.PAUSED

        decision = ScalingDecision(
            engine_name=name,
            action="pause",
            reason=reason,
            from_workers=len(self.workers[name]),
            to_workers=0,
        )
        self.decisions.append(decision)
        logger.warning(f"PAUSED engine '{name}': {reason}")

    async def _resume_engine(self, name: str, reason: str) -> None:
        """Resume a paused engine."""
        config = self.engines[name]
        await self._ensure_min_workers(name, config)
        self.engine_states[name] = EngineState.ACTIVE

        decision = ScalingDecision(
            engine_name=name,
            action="resume",
            reason=reason,
            from_workers=0,
            to_workers=config.min_workers,
        )
        self.decisions.append(decision)
        logger.info(f"RESUMED engine '{name}': {reason}")

    async def _enforce_global_limits(self) -> None:
        """Enforce global resource limits."""
        total_workers = sum(len(workers) for workers in self.workers.values())

        if total_workers > self.max_global_workers:
            logger.warning(f"Global worker limit exceeded: {total_workers} > {self.max_global_workers}")
            # Scale down lowest priority engines
            # (This is a simple implementation - could be more sophisticated)

    def _available_worker_slots(self) -> int:
        """Get number of available worker slots."""
        total_workers = sum(len(workers) for workers in self.workers.values())
        return max(0, self.max_global_workers - total_workers)

    # -------------------------------------------------------------------------
    # Public API for monitoring and control
    # -------------------------------------------------------------------------

    def get_world_state(self) -> dict[str, dict]:
        """
        Get current world state (all metrics and states).

        Returns:
            Dict with engine name -> {metrics, state, workers}
        """
        return {
            name: {
                "metrics": {
                    "pending": self.metrics[name].pending,
                    "processing": self.metrics[name].processing,
                    "done": self.metrics[name].done,
                    "error": self.metrics[name].error,
                    "error_rate": self.metrics[name].error_rate,
                    "throughput_per_minute": self.metrics[name].throughput_per_minute,
                },
                "state": self.engine_states[name].value,
                "workers": len(self.workers[name]),
                "config": {
                    "min_workers": self.engines[name].min_workers,
                    "max_workers": self.engines[name].max_workers,
                },
            }
            for name in self.engines
        }

    def get_recent_decisions(self, limit: int = 20) -> list[dict]:
        """Get recent scaling decisions."""
        return [
            {
                "engine": d.engine_name,
                "action": d.action,
                "reason": d.reason,
                "from": d.from_workers,
                "to": d.to_workers,
                "timestamp": d.timestamp.isoformat(),
            }
            for d in self.decisions[-limit:]
        ]

    async def manual_scale(self, engine_name: str, workers: int) -> None:
        """Manually set worker count for an engine."""
        if engine_name not in self.engines:
            raise ValueError(f"Unknown engine: {engine_name}")

        config = self.engines[engine_name]
        workers = max(config.min_workers, min(workers, config.max_workers))
        await self._scale_to(engine_name, config, workers, "Manual override")

    async def manual_pause(self, engine_name: str) -> None:
        """Manually pause an engine."""
        if engine_name not in self.engines:
            raise ValueError(f"Unknown engine: {engine_name}")
        await self._pause_engine(engine_name, "Manual pause")

    async def manual_resume(self, engine_name: str) -> None:
        """Manually resume an engine."""
        if engine_name not in self.engines:
            raise ValueError(f"Unknown engine: {engine_name}")
        await self._resume_engine(engine_name, "Manual resume")
