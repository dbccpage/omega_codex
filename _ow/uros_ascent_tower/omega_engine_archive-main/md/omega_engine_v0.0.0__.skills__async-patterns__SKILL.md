---
name: async-patterns
description: Implement Python asyncio patterns with TaskGroups, semaphores, timeouts, and cancellation handling. Use when parallelizing operations, adding retry logic, or handling async workflows.
---

<!-- sovereign-header -->
```yaml
anomalon:
  category: core-dev
  uros_mapping: UROS-4
  families: [code-generation]
  status: Goo
  invariance_level: Tier 7
  codex_ref: tiers/t07_computational
```

# Async Patterns Generator

Generate production-ready asyncio patterns for concurrent operations, resource management, and error handling.

## When to Activate

Trigger phrases:
- "Parallelize"
- "Add retry/timeout"
- "Make async"
- "Add concurrency"
- "Implement async pattern"

## Core Patterns

### Pattern 1: TaskGroup (Python 3.11+)

```python
import asyncio
from typing import List, Any


async def fetch_all_data(urls: List[str]) -> List[dict]:
    """Fetch multiple URLs concurrently with TaskGroup."""
    results = []

    async with asyncio.TaskGroup() as tg:
        tasks = [tg.create_task(fetch_url(url)) for url in urls]

    # All tasks completed successfully if we reach here
    results = [task.result() for task in tasks]
    return results


async def process_items_parallel(items: List[Any]) -> List[Any]:
    """Process items in parallel with error handling."""
    async with asyncio.TaskGroup() as tg:
        tasks = [
            tg.create_task(process_item(item), name=f"process_{i}")
            for i, item in enumerate(items)
        ]

    return [task.result() for task in tasks]


# For Python < 3.11, use gather with return_exceptions
async def fetch_all_data_compat(urls: List[str]) -> List[dict]:
    """Fetch with gather (pre-3.11 compatible)."""
    results = await asyncio.gather(
        *[fetch_url(url) for url in urls],
        return_exceptions=True
    )

    # Filter out exceptions
    return [r for r in results if not isinstance(r, Exception)]
```

### Pattern 2: Semaphore for Rate Limiting

```python
import asyncio
from typing import List


class RateLimitedClient:
    """HTTP client with concurrency limits."""

    def __init__(self, max_concurrent: int = 10):
        self._semaphore = asyncio.Semaphore(max_concurrent)

    async def fetch(self, url: str) -> dict:
        """Fetch URL with rate limiting."""
        async with self._semaphore:
            async with httpx.AsyncClient() as client:
                response = await client.get(url)
                return response.json()

    async def fetch_many(self, urls: List[str]) -> List[dict]:
        """Fetch multiple URLs with rate limiting."""
        tasks = [self.fetch(url) for url in urls]
        return await asyncio.gather(*tasks)


# Bounded semaphore for resource pools
class ConnectionPool:
    """Database connection pool with bounded semaphore."""

    def __init__(self, max_connections: int = 5):
        self._semaphore = asyncio.BoundedSemaphore(max_connections)
        self._connections: List[Connection] = []

    async def acquire(self) -> Connection:
        """Acquire a connection from the pool."""
        await self._semaphore.acquire()
        return await self._get_or_create_connection()

    async def release(self, conn: Connection) -> None:
        """Release connection back to pool."""
        self._connections.append(conn)
        self._semaphore.release()

    async def __aenter__(self) -> Connection:
        return await self.acquire()

    async def __aexit__(self, *args) -> None:
        # Connection returned automatically
        pass
```

### Pattern 3: Timeout Handling

```python
import asyncio
from typing import TypeVar, Callable, Awaitable

T = TypeVar("T")


async def with_timeout(
    coro: Awaitable[T],
    timeout: float,
    default: T | None = None
) -> T | None:
    """Execute coroutine with timeout, return default on timeout."""
    try:
        return await asyncio.wait_for(coro, timeout=timeout)
    except asyncio.TimeoutError:
        return default


async def with_timeout_raise(
    coro: Awaitable[T],
    timeout: float,
    error_message: str = "Operation timed out"
) -> T:
    """Execute coroutine with timeout, raise custom error."""
    try:
        return await asyncio.wait_for(coro, timeout=timeout)
    except asyncio.TimeoutError:
        raise TimeoutError(error_message)


class TimeoutContext:
    """Context manager for operation timeout."""

    def __init__(self, timeout: float):
        self.timeout = timeout
        self._task: asyncio.Task | None = None

    async def __aenter__(self):
        self._task = asyncio.current_task()
        asyncio.get_event_loop().call_later(
            self.timeout,
            self._cancel_task
        )
        return self

    async def __aexit__(self, *args):
        pass

    def _cancel_task(self):
        if self._task and not self._task.done():
            self._task.cancel()


# Using asyncio.timeout (Python 3.11+)
async def fetch_with_timeout(url: str) -> dict:
    """Fetch with built-in timeout context."""
    async with asyncio.timeout(30):
        async with httpx.AsyncClient() as client:
            response = await client.get(url)
            return response.json()
```

### Pattern 4: Retry with Exponential Backoff

```python
import asyncio
import random
from typing import TypeVar, Callable, Awaitable, Type
from functools import wraps

T = TypeVar("T")


async def retry_async(
    coro_func: Callable[..., Awaitable[T]],
    *args,
    max_retries: int = 3,
    base_delay: float = 1.0,
    max_delay: float = 60.0,
    exponential_base: float = 2.0,
    jitter: bool = True,
    exceptions: tuple[Type[Exception], ...] = (Exception,),
    **kwargs
) -> T:
    """Retry async function with exponential backoff."""
    last_exception = None

    for attempt in range(max_retries + 1):
        try:
            return await coro_func(*args, **kwargs)
        except exceptions as e:
            last_exception = e

            if attempt == max_retries:
                break

            # Calculate delay with exponential backoff
            delay = min(
                base_delay * (exponential_base ** attempt),
                max_delay
            )

            # Add jitter to prevent thundering herd
            if jitter:
                delay *= (0.5 + random.random())

            await asyncio.sleep(delay)

    raise last_exception


def with_retry(
    max_retries: int = 3,
    exceptions: tuple[Type[Exception], ...] = (Exception,)
):
    """Decorator for retry logic."""
    def decorator(func: Callable[..., Awaitable[T]]) -> Callable[..., Awaitable[T]]:
        @wraps(func)
        async def wrapper(*args, **kwargs) -> T:
            return await retry_async(
                func, *args,
                max_retries=max_retries,
                exceptions=exceptions,
                **kwargs
            )
        return wrapper
    return decorator


# Usage
@with_retry(max_retries=3, exceptions=(httpx.HTTPError,))
async def fetch_with_retry(url: str) -> dict:
    async with httpx.AsyncClient() as client:
        response = await client.get(url)
        response.raise_for_status()
        return response.json()
```

### Pattern 5: Cancellation Handling

```python
import asyncio
from contextlib import asynccontextmanager


async def cancellable_operation() -> str:
    """Operation that handles cancellation gracefully."""
    try:
        # Long running operation
        await asyncio.sleep(10)
        return "completed"
    except asyncio.CancelledError:
        # Cleanup on cancellation
        await cleanup_resources()
        raise  # Re-raise to propagate cancellation


async def shield_critical_operation():
    """Protect critical code from cancellation."""
    # This will complete even if parent is cancelled
    await asyncio.shield(save_to_database())


@asynccontextmanager
async def cancellation_scope():
    """Context manager for cancellation handling."""
    task = asyncio.current_task()
    try:
        yield
    except asyncio.CancelledError:
        # Handle cancellation
        print(f"Task {task.get_name()} was cancelled")
        raise


async def graceful_shutdown(tasks: List[asyncio.Task]) -> None:
    """Gracefully cancel and wait for tasks."""
    for task in tasks:
        task.cancel()

    # Wait for all tasks to complete cancellation
    results = await asyncio.gather(*tasks, return_exceptions=True)

    for task, result in zip(tasks, results):
        if isinstance(result, asyncio.CancelledError):
            print(f"Task {task.get_name()} cancelled")
        elif isinstance(result, Exception):
            print(f"Task {task.get_name()} failed: {result}")
```

### Pattern 6: Producer-Consumer Queue

```python
import asyncio
from typing import TypeVar, Generic, AsyncIterator

T = TypeVar("T")


class AsyncQueue(Generic[T]):
    """Async queue with producer-consumer pattern."""

    def __init__(self, maxsize: int = 0):
        self._queue: asyncio.Queue[T | None] = asyncio.Queue(maxsize)
        self._closed = False

    async def put(self, item: T) -> None:
        """Add item to queue."""
        if self._closed:
            raise RuntimeError("Queue is closed")
        await self._queue.put(item)

    async def get(self) -> T | None:
        """Get item from queue, None if closed."""
        item = await self._queue.get()
        self._queue.task_done()
        return item

    async def close(self) -> None:
        """Close the queue."""
        self._closed = True
        await self._queue.put(None)  # Sentinel

    async def __aiter__(self) -> AsyncIterator[T]:
        """Iterate over queue items."""
        while True:
            item = await self.get()
            if item is None:
                break
            yield item


async def producer(queue: AsyncQueue[int], items: range) -> None:
    """Produce items to queue."""
    for item in items:
        await queue.put(item)
        await asyncio.sleep(0.1)
    await queue.close()


async def consumer(queue: AsyncQueue[int], name: str) -> List[int]:
    """Consume items from queue."""
    processed = []
    async for item in queue:
        result = await process_item(item)
        processed.append(result)
        print(f"{name} processed {item}")
    return processed


async def run_pipeline():
    """Run producer-consumer pipeline."""
    queue: AsyncQueue[int] = AsyncQueue(maxsize=10)

    # Start producer and consumers
    async with asyncio.TaskGroup() as tg:
        tg.create_task(producer(queue, range(100)))
        consumers = [
            tg.create_task(consumer(queue, f"consumer_{i}"))
            for i in range(3)
        ]
```

### Pattern 7: Async Context Managers

```python
import asyncio
from contextlib import asynccontextmanager
from typing import AsyncIterator


class AsyncResource:
    """Resource with async lifecycle."""

    async def __aenter__(self) -> "AsyncResource":
        await self.connect()
        return self

    async def __aexit__(self, exc_type, exc_val, exc_tb) -> None:
        await self.disconnect()

    async def connect(self) -> None:
        """Establish connection."""
        pass

    async def disconnect(self) -> None:
        """Close connection."""
        pass


@asynccontextmanager
async def managed_connection(url: str) -> AsyncIterator[Connection]:
    """Context manager for database connection."""
    conn = await create_connection(url)
    try:
        yield conn
    finally:
        await conn.close()


@asynccontextmanager
async def transaction(conn: Connection) -> AsyncIterator[None]:
    """Context manager for database transaction."""
    await conn.begin()
    try:
        yield
        await conn.commit()
    except Exception:
        await conn.rollback()
        raise
```

## Best Practices

1. **Use TaskGroup**: Prefer TaskGroup over gather for structured concurrency
2. **Handle cancellation**: Always handle CancelledError appropriately
3. **Limit concurrency**: Use semaphores to prevent resource exhaustion
4. **Add timeouts**: All external operations should have timeouts
5. **Retry intelligently**: Use exponential backoff with jitter
6. **Graceful shutdown**: Cancel tasks and wait for cleanup
7. **Shield critical ops**: Use shield() for operations that must complete

## Related Skills

| Skill | Relationship |
|-------|--------------|
| fastapi | Async endpoint patterns |
| sqlalchemy-orm | Async database operations |
| postgresql | Async connection pooling |

**Family:** code-generation (see [family_registry.md](../_shared/family_registry.md))

## Constraints

See: [constraints.md](../_shared/constraints.md)

Required: APPROVAL_REQUIRED

Summary:
- Async pattern implementation requires review for correctness (APPROVAL_REQUIRED)
