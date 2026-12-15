"""
--- yaml
title: backpressure
file_name: backpressure.py
file_location: ~/anomalon/anomalon_kernel/agents/workflow/
status: Goo
invariance_level: Tier 5
logic_system: Subobject Classifier (Omega)
substrate: Python
---
"""

"""Backpressure Handling for Workflow Command Queue.

Implements bounded queues with configurable overflow strategies to prevent
memory exhaustion under high load.

Sprint 024-0 - STORY-024-0-003: Backpressure Handling
"""

import asyncio
from dataclasses import dataclass, field
from datetime import datetime, timezone
from enum import Enum
from typing import Any, Generic, TypeVar

import structlog

logger = structlog.get_logger()

T = TypeVar("T")


class OverflowStrategy(Enum):
    """Strategy for handling queue overflow."""

    REJECT = "reject"  # Reject new items when full
    DROP_OLDEST = "drop_oldest"  # Drop oldest item to make room
    DROP_NEWEST = "drop_newest"  # Drop the incoming item (same as reject but silent)
    BLOCK = "block"  # Block until space available (with timeout)


class QueueOverflowError(Exception):
    """Raised when queue is full and strategy is REJECT."""

    def __init__(self, queue_name: str, max_size: int, strategy: OverflowStrategy):
        self.queue_name = queue_name
        self.max_size = max_size
        self.strategy = strategy
        super().__init__(f"Queue '{queue_name}' is full (max_size={max_size}, strategy={strategy.value})")


@dataclass
class BackpressureConfig:
    """Configuration for backpressure handling."""

    max_size: int = 1000  # Maximum queue size
    strategy: OverflowStrategy = OverflowStrategy.REJECT
    block_timeout_seconds: float = 30.0  # Timeout for BLOCK strategy
    high_water_mark: float = 0.8  # Warn when queue reaches 80%
    low_water_mark: float = 0.5  # Resume normal after dropping to 50%


@dataclass
class QueueMetrics:
    """Metrics for queue monitoring."""

    total_enqueued: int = 0
    total_dequeued: int = 0
    total_dropped: int = 0
    total_rejected: int = 0
    high_water_mark_events: int = 0
    peak_size: int = 0
    last_enqueue_time: datetime | None = None
    last_dequeue_time: datetime | None = None


@dataclass
class BoundedQueue(Generic[T]):
    """Bounded async queue with backpressure handling.

    Example:
        queue = BoundedQueue[WorkItem](
            name="commands",
            config=BackpressureConfig(max_size=100, strategy=OverflowStrategy.DROP_OLDEST)
        )

        # Enqueue with backpressure
        try:
            await queue.put(item)
        except QueueOverflowError:
            logger.warning("Queue full, try again later")

        # Dequeue
        item = await queue.get()
    """

    name: str
    config: BackpressureConfig = field(default_factory=BackpressureConfig)
    _queue: asyncio.Queue[T] = field(init=False)
    _metrics: QueueMetrics = field(default_factory=QueueMetrics, init=False)
    _lock: asyncio.Lock = field(default_factory=asyncio.Lock, init=False)
    _at_high_water: bool = field(default=False, init=False)

    def __post_init__(self) -> None:
        """Initialize the underlying asyncio queue."""
        self._queue = asyncio.Queue(maxsize=self.config.max_size)

    @property
    def size(self) -> int:
        """Current number of items in queue."""
        return self._queue.qsize()

    @property
    def is_full(self) -> bool:
        """Check if queue is at capacity."""
        return self._queue.full()

    @property
    def is_empty(self) -> bool:
        """Check if queue is empty."""
        return self._queue.empty()

    @property
    def metrics(self) -> QueueMetrics:
        """Get queue metrics."""
        return self._metrics

    @property
    def utilization(self) -> float:
        """Current utilization as fraction of max_size."""
        return self.size / self.config.max_size if self.config.max_size > 0 else 0.0

    def _check_water_marks(self) -> None:
        """Check and log water mark transitions."""
        utilization = self.utilization

        if not self._at_high_water and utilization >= self.config.high_water_mark:
            self._at_high_water = True
            self._metrics.high_water_mark_events += 1
            logger.warning(
                "queue_high_water_mark",
                name=self.name,
                size=self.size,
                max_size=self.config.max_size,
                utilization=f"{utilization:.1%}",
            )
        elif self._at_high_water and utilization <= self.config.low_water_mark:
            self._at_high_water = False
            logger.info(
                "queue_below_low_water_mark",
                name=self.name,
                size=self.size,
                utilization=f"{utilization:.1%}",
            )

    async def put(self, item: T) -> bool:
        """Add an item to the queue with backpressure handling.

        Args:
            item: Item to add

        Returns:
            True if item was added, False if dropped (DROP_NEWEST strategy)

        Raises:
            QueueOverflowError: If queue is full and strategy is REJECT
            asyncio.TimeoutError: If BLOCK strategy times out
        """
        async with self._lock:
            self._metrics.last_enqueue_time = datetime.now(timezone.utc)

            # Fast path: queue has space
            if not self.is_full:
                await self._queue.put(item)
                self._metrics.total_enqueued += 1
                self._metrics.peak_size = max(self._metrics.peak_size, self.size)
                self._check_water_marks()
                return True

            # Queue is full, apply strategy
            strategy = self.config.strategy

            if strategy == OverflowStrategy.REJECT:
                self._metrics.total_rejected += 1
                logger.warning(
                    "queue_overflow_rejected",
                    name=self.name,
                    size=self.size,
                )
                raise QueueOverflowError(self.name, self.config.max_size, strategy)

            elif strategy == OverflowStrategy.DROP_OLDEST:
                # Remove oldest item
                try:
                    dropped = self._queue.get_nowait()
                    self._metrics.total_dropped += 1
                    logger.debug(
                        "queue_dropped_oldest",
                        name=self.name,
                        dropped_item=str(dropped)[:100],
                    )
                except asyncio.QueueEmpty:
                    pass

                await self._queue.put(item)
                self._metrics.total_enqueued += 1
                return True

            elif strategy == OverflowStrategy.DROP_NEWEST:
                self._metrics.total_dropped += 1
                logger.debug(
                    "queue_dropped_newest",
                    name=self.name,
                    dropped_item=str(item)[:100],
                )
                return False

            elif strategy == OverflowStrategy.BLOCK:
                # Release lock for blocking wait
                pass

        # BLOCK strategy: wait with timeout (outside lock)
        if self.config.strategy == OverflowStrategy.BLOCK:
            try:
                await asyncio.wait_for(
                    self._queue.put(item),
                    timeout=self.config.block_timeout_seconds,
                )
                async with self._lock:
                    self._metrics.total_enqueued += 1
                    self._metrics.peak_size = max(self._metrics.peak_size, self.size)
                    self._check_water_marks()
                return True
            except asyncio.TimeoutError:
                async with self._lock:
                    self._metrics.total_rejected += 1
                logger.warning(
                    "queue_overflow_timeout",
                    name=self.name,
                    timeout=self.config.block_timeout_seconds,
                )
                raise

        return False

    async def get(self, timeout: float | None = None) -> T:
        """Get an item from the queue.

        Args:
            timeout: Optional timeout in seconds

        Returns:
            Next item from queue

        Raises:
            asyncio.TimeoutError: If timeout expires before item available
        """
        if timeout is not None:
            item = await asyncio.wait_for(self._queue.get(), timeout=timeout)
        else:
            item = await self._queue.get()

        async with self._lock:
            self._metrics.total_dequeued += 1
            self._metrics.last_dequeue_time = datetime.now(timezone.utc)
            self._check_water_marks()

        return item

    def get_nowait(self) -> T:
        """Get an item without waiting.

        Returns:
            Next item from queue

        Raises:
            asyncio.QueueEmpty: If queue is empty
        """
        item = self._queue.get_nowait()
        self._metrics.total_dequeued += 1
        self._metrics.last_dequeue_time = datetime.now(timezone.utc)
        return item

    async def put_batch(self, items: list[T]) -> tuple[int, int]:
        """Add multiple items to the queue.

        Args:
            items: Items to add

        Returns:
            Tuple of (added_count, dropped_count)
        """
        added = 0
        dropped = 0

        for item in items:
            try:
                result = await self.put(item)
                if result:
                    added += 1
                else:
                    dropped += 1
            except (QueueOverflowError, asyncio.TimeoutError):
                dropped += 1

        return added, dropped

    def clear(self) -> int:
        """Clear all items from the queue.

        Returns:
            Number of items cleared
        """
        count = 0
        while True:
            try:
                self._queue.get_nowait()
                count += 1
            except asyncio.QueueEmpty:
                break

        logger.info("queue_cleared", name=self.name, items_cleared=count)
        return count

    def status(self) -> dict[str, Any]:
        """Get queue status for monitoring.

        Returns:
            Status dict with metrics and state
        """
        return {
            "name": self.name,
            "size": self.size,
            "max_size": self.config.max_size,
            "utilization": f"{self.utilization:.1%}",
            "is_full": self.is_full,
            "is_empty": self.is_empty,
            "at_high_water": self._at_high_water,
            "strategy": self.config.strategy.value,
            "metrics": {
                "total_enqueued": self._metrics.total_enqueued,
                "total_dequeued": self._metrics.total_dequeued,
                "total_dropped": self._metrics.total_dropped,
                "total_rejected": self._metrics.total_rejected,
                "peak_size": self._metrics.peak_size,
                "high_water_events": self._metrics.high_water_mark_events,
            },
        }


# Pre-configured queues for common use cases
_queues: dict[str, BoundedQueue[Any]] = {}


def get_bounded_queue(name: str, config: BackpressureConfig | None = None) -> BoundedQueue[Any]:
    """Get or create a named bounded queue.

    Args:
        name: Queue name
        config: Optional configuration (only used on creation)

    Returns:
        Bounded queue instance
    """
    if name not in _queues:
        _queues[name] = BoundedQueue(
            name=name,
            config=config or BackpressureConfig(),
        )
    return _queues[name]


def get_all_queue_statuses() -> dict[str, dict[str, Any]]:
    """Get status of all registered queues for monitoring."""
    return {name: queue.status() for name, queue in _queues.items()}


def reset_all_queues() -> None:
    """Reset all registered queues. Useful for testing."""
    for queue in _queues.values():
        queue.clear()
    _queues.clear()


# Standard queue names
WORKFLOW_COMMAND_QUEUE = "workflow_commands"
AGENT_TASK_QUEUE = "agent_tasks"
METRICS_QUEUE = "metrics"
