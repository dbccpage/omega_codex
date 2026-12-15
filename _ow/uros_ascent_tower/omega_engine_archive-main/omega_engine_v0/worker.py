"""
--- yaml
title: worker
file_name: worker.py
file_location: ~/anomalon/anomalon_kernel/agents/
status: Goo
invariance_level: Tier 5
logic_system: Subobject Classifier (Omega)
substrate: Python
---
"""

"""
Command Worker

Background worker that processes commands from the workflow queue.
Implements the "worker" pattern for distributed command execution.

Logging:
  - Always: console (structlog ConsoleRenderer).
  - When SEQ_SERVER_URL is set in .env: events are also sent to Seq (CLEF ingest).
  - When -l/--log-file is passed: also write to .anomalon/logs (or given path).
"""

import argparse
import asyncio
import logging
import signal
import sys
from pathlib import Path

try:
    from dotenv import load_dotenv

    load_dotenv()
except ImportError:
    pass

from datetime import datetime, timezone
from functools import partial
from typing import Dict, List, Optional

import asyncpg
import structlog

from .config import DB_HOST, DB_PASSWORD, DB_PORT, DB_USER, ORCHESTRATION_DB
from .workflow.commands.definitions import deserialize_command
from .workflow.commands.dispatcher import CommandDispatcher
from .workflow.handlers import CommandHandler, CommandResult, get_default_handlers
from .workflow.infrastructure.postgres import (
    PostgresCommandRepository,
    PostgresEventStore,
    PostgresWorkflowRepository,
)

logger = structlog.get_logger()

# Repo root for default log dir (worker.py -> mcp_servers/agents -> mcp_servers -> repo root)
_WORKER_REPO_ROOT = Path(__file__).resolve().parent.parent.parent
_DEFAULT_LOG_DIR = _WORKER_REPO_ROOT / "anomalon_kernel" / ".logs"





class CommandWorker:
    """
    Worker that polls for and executes pending commands.

    Features:
    - Graceful shutdown on SIGTERM/SIGINT
    - Concurrent command execution (configurable)
    - Automatic retry on transient failures
    - Dead letter handling for permanently failed commands
    """

    def __init__(
        self,
        pool: asyncpg.Pool,
        dispatcher: CommandDispatcher,
        poll_interval: float = 1.0,  # HEURISTIC: 1s poll balances latency vs DB load
        max_concurrent: int = 10,  # HEURISTIC: 10 concurrent tasks fits typical API rate limits
    ):
        self.pool = pool
        self.dispatcher = dispatcher
        self.poll_interval = poll_interval
        self.max_concurrent = max_concurrent

        self._running = False
        self._semaphore = asyncio.Semaphore(max_concurrent)
        self._active_tasks: Dict[str, asyncio.Task] = {}

        # Repositories
        self.command_repo = PostgresCommandRepository(pool)

        # Stats
        self.commands_processed = 0
        self.commands_failed = 0
        self.started_at: Optional[datetime] = None

    async def start(self) -> None:
        """Start the worker."""
        self._running = True
        self.started_at = datetime.now(timezone.utc)

        logger.info(
            "worker_starting",
            poll_interval=self.poll_interval,
            max_concurrent=self.max_concurrent,
        )

        # Set up signal handlers (Unix only)
        try:
            loop = asyncio.get_event_loop()
            for sig in (signal.SIGTERM, signal.SIGINT):
                loop.add_signal_handler(sig, self._signal_handler)
        except NotImplementedError:
            # Windows doesn't support add_signal_handler
            pass

        try:
            await self._run_loop()
        finally:
            await self._shutdown()

    def _signal_handler(self) -> None:
        """Handle shutdown signals."""
        logger.info("shutdown_signal_received")
        self._running = False

    async def _run_loop(self) -> None:
        """Main worker loop."""
        while self._running:
            try:
                # Get pending commands
                commands = await self.command_repo.get_pending(limit=self.max_concurrent - len(self._active_tasks))

                if commands:
                    logger.debug("commands_found", count=len(commands))

                    for cmd_data in commands:
                        # Skip if already processing
                        cmd_id = str(cmd_data["command_id"])
                        if cmd_id in self._active_tasks:
                            continue

                        # Acquire semaphore and start task
                        await self._semaphore.acquire()
                        task = asyncio.create_task(self._process_command(cmd_data))
                        self._active_tasks[cmd_id] = task

                        # STORY-021-006: Use functools.partial for type-safe callback
                        # instead of lambda with default arg capture
                        task.add_done_callback(partial(self._task_done, cmd_id))

                # Wait before next poll
                await asyncio.sleep(self.poll_interval)

            except asyncio.CancelledError:
                logger.info("worker_cancelled")
                break
            except Exception:
                logger.exception("worker_loop_error")
                await asyncio.sleep(self.poll_interval * 2)  # Back off on error

    async def _process_command(self, cmd_data: dict) -> CommandResult:
        """Process a single command."""
        log = logger.bind(
            command_id=str(cmd_data["command_id"]),
            command_type=cmd_data["command_type"],
        )

        try:
            # Deserialize command
            command = deserialize_command(
                command_type=cmd_data["command_type"],
                command_id=cmd_data["command_id"],
                instance_id=cmd_data["instance_id"],
                payload=cmd_data.get("payload", {}),
                created_at=cmd_data.get("scheduled_at", datetime.now(timezone.utc)),
            )

            log.info("processing_command")

            # Dispatch to handler
            result = await self.dispatcher.dispatch(command)

            if result.success:
                self.commands_processed += 1
                log.info(
                    "command_completed",
                    duration_ms=result.duration_ms,
                )
            else:
                self.commands_failed += 1
                log.warning(
                    "command_failed",
                    error_code=result.error_code,
                    will_retry=result.should_retry,
                )

            return result

        except Exception as e:
            self.commands_failed += 1
            log.exception("command_processing_error")

            # Mark as failed
            await self.command_repo.mark_failed(
                cmd_data["command_id"],
                "PROCESSING_ERROR",
                str(e),
                should_retry=True,
            )

            # Create a minimal failed result
            from uuid import uuid4

            return CommandResult(
                success=False,
                command_id=cmd_data.get("command_id", uuid4()),
                command_type=cmd_data.get("command_type", "unknown"),
                started_at=datetime.now(timezone.utc),
                completed_at=datetime.now(timezone.utc),
                duration_ms=0,
                error_code="PROCESSING_ERROR",
                error_message=str(e),
                should_retry=True,
            )

    def _task_done(self, command_id: str, task: asyncio.Task) -> None:
        """Callback when a command task completes."""
        self._active_tasks.pop(command_id, None)
        self._semaphore.release()

        # Check for unexpected exceptions
        if not task.cancelled():
            try:
                exc = task.exception()
                if exc:
                    logger.error(
                        "task_exception",
                        command_id=command_id,
                        error=str(exc),
                    )
            except asyncio.InvalidStateError:
                pass  # Task not done yet

    async def _shutdown(self) -> None:
        """Graceful shutdown."""
        logger.info(
            "worker_shutting_down",
            active_tasks=len(self._active_tasks),
        )

        # Wait for active tasks to complete using TaskGroup
        # STORY-024-005: Use TaskGroup with exception isolation for structured shutdown
        if self._active_tasks:
            logger.info("waiting_for_active_tasks", count=len(self._active_tasks))

            async def safe_wait(task_id: str, task: asyncio.Task) -> None:
                """Wait for task to complete, logging any exceptions."""
                try:
                    await task
                except Exception as e:
                    logger.warning("task_failed_during_shutdown", task_id=task_id, error=str(e))

            async with asyncio.TaskGroup() as tg:
                for task_id, task in self._active_tasks.items():
                    tg.create_task(safe_wait(task_id, task))

        # Log stats
        uptime = (datetime.now(timezone.utc) - self.started_at).total_seconds() if self.started_at else 0
        logger.info(
            "worker_stopped",
            uptime_seconds=uptime,
            commands_processed=self.commands_processed,
            commands_failed=self.commands_failed,
        )


async def create_worker(
    handlers: Optional[List[CommandHandler]] = None,
    poll_interval: float = 1.0,
    max_concurrent: int = 10,
) -> CommandWorker:
    """
    Factory function to create a configured worker.

    Args:
        handlers: List of command handlers to register
        poll_interval: Seconds between queue polls
        max_concurrent: Maximum concurrent command executions

    Returns:
        Configured CommandWorker instance
    """
    # Create connection pool for orchestration DB (workflows schema)
    pool = await asyncpg.create_pool(
        host=DB_HOST,
        port=int(DB_PORT),
        database=ORCHESTRATION_DB,
        user=DB_USER,
        password=DB_PASSWORD,
        min_size=2,
        max_size=10,
    )

    # Create repositories (workflow/command/event in orchestration)
    workflow_repo = PostgresWorkflowRepository(pool)
    command_repo = PostgresCommandRepository(pool)
    event_store = PostgresEventStore(pool)

    # Create dispatcher
    dispatcher = CommandDispatcher(workflow_repo, command_repo, event_store)

    # Register handlers
    if handlers:
        for handler in handlers:
            dispatcher.register(handler)
    else:
        # Register default handlers from registry
        default_handlers = get_default_handlers()
        for handler in default_handlers:
            dispatcher.register(handler)
        logger.info("default_handlers_registered", count=len(default_handlers))

    # Create worker
    return CommandWorker(
        pool=pool,
        dispatcher=dispatcher,
        poll_interval=poll_interval,
        max_concurrent=max_concurrent,
    )


def _parse_worker_args() -> tuple[bool, Optional[Path]]:
    """Parse -l/--log-file for optional file logging. Returns (use_log_file, path or None)."""
    parser = argparse.ArgumentParser(description="Command worker for sprint workflow queue")
    parser.add_argument(
        "-l",
        "--log-file",
        action="store_true",
        help="Write logs to .anomalon/logs/worker_YYYY-MM-DD.log",
    )
    parser.add_argument(
        "--log-file-path",
        default=None,
        metavar="PATH",
        help="Use this path instead of default (implies -l if set)",
    )
    args, _ = parser.parse_known_args()
    use_file = args.log_file or args.log_file_path is not None
    if not use_file:
        return False, None
    path = Path(args.log_file_path) if args.log_file_path else None
    return True, path


async def main() -> None:
    """Entry point for running the worker."""
    use_log_file, log_path = _parse_worker_args()
    # _enable_worker_log_file removed, handled by configure_logging

    # Configure logging via unified config
    from anomalon_kernel.infrastructure.logging.logging_config import configure_logging
    
    # default to INFO, but could be configurable
    configure_logging(
        level="INFO",
        json_output=False, # Worker usually prefers console/Seq, but we can toggle this if needed
        log_file=str(log_path) if use_log_file and log_path else None
    )

    worker = None
    try:
        worker = await create_worker()
        await worker.start()
    except KeyboardInterrupt:
        pass
    except Exception:
        logger.exception("worker_fatal_error")
        sys.exit(1)
    finally:
        if worker is not None and getattr(worker, "pool", None) is not None:
            await worker.pool.close()
            logger.info("worker_pool_closed")


if __name__ == "__main__":
    # Usage: python -m anomalon_kernel.application.agents.worker   or   ... worker -l   or   ... worker -l /path/to/file.log
    asyncio.run(main())
