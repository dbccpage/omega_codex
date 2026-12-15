"""
--- yaml
title: registry
file_name: registry.py
file_location: ~/anomalon/anomalon_kernel/agents/workflow/learning/
status: Goo
invariance_level: Tier 5
logic_system: Subobject Classifier (Omega)
substrate: Python
---
"""

"""Registry Hot-Reload Mechanism.

Enables hot-reloading of graduated handlers without server restart.

Sprint 029 - STORY-029-004: Registry update mechanism
"""

import importlib
import importlib.util
import sys
import threading
from pathlib import Path
from typing import Any, Callable

import structlog

logger = structlog.get_logger()


class HandlerRegistry:
    """Registry for dynamically loading and managing graduated handlers.

    Supports hot-reload of handlers without restarting the server.

    Example:
        registry = HandlerRegistry()

        # Load all handlers from directory
        registry.load_handlers_from_directory("path/to/handlers")

        # Hot-reload a specific handler
        registry.reload_handler("graduated_file_read_abc12345")

        # Check if handler exists
        if registry.has_handler("file_read", "abc12345"):
            handler = registry.get_handler("file_read", "abc12345")
    """

    def __init__(self) -> None:
        """Initialize the handler registry."""
        self._handlers: dict[str, dict[str, Callable]] = {}
        self._module_paths: dict[str, str] = {}
        self._loaded_modules: dict[str, Any] = {}

    def register(
        self,
        task_type: str,
        pattern: str,
        handler: Callable,
        module_path: str | None = None,
    ) -> None:
        """Register a handler for a task type and pattern.

        Args:
            task_type: Type of task (e.g., "file_read")
            pattern: Pattern signature
            handler: Handler function
            module_path: Path to module file (for hot-reload)
        """
        if task_type not in self._handlers:
            self._handlers[task_type] = {}

        self._handlers[task_type][pattern] = handler

        if module_path:
            key = f"{task_type}:{pattern}"
            self._module_paths[key] = module_path

        logger.info(
            "handler_registered",
            task_type=task_type,
            pattern=pattern,
            has_module_path=module_path is not None,
        )

    def unregister(self, task_type: str, pattern: str) -> bool:
        """Unregister a handler.

        Args:
            task_type: Type of task
            pattern: Pattern signature

        Returns:
            True if handler was removed, False if not found
        """
        if task_type in self._handlers and pattern in self._handlers[task_type]:
            del self._handlers[task_type][pattern]

            key = f"{task_type}:{pattern}"
            self._module_paths.pop(key, None)

            logger.info(
                "handler_unregistered",
                task_type=task_type,
                pattern=pattern,
            )
            return True

        return False

    def has_handler(self, task_type: str, pattern: str | None = None) -> bool:
        """Check if a handler exists.

        Args:
            task_type: Type of task
            pattern: Optional pattern signature. If None, checks for any handler.

        Returns:
            True if handler exists
        """
        if task_type not in self._handlers:
            return False

        if pattern is None:
            return len(self._handlers[task_type]) > 0

        return pattern in self._handlers[task_type]

    def get_handler(
        self,
        task_type: str,
        pattern: str | None = None,
    ) -> Callable | None:
        """Get a handler for a task type and pattern.

        Args:
            task_type: Type of task
            pattern: Pattern signature. If None, returns first available handler.

        Returns:
            Handler function or None if not found
        """
        if task_type not in self._handlers:
            return None

        handlers = self._handlers[task_type]

        if pattern is not None:
            return handlers.get(pattern)

        # Return first available handler for task type
        if handlers:
            return next(iter(handlers.values()))

        return None

    def list_handlers(self, task_type: str | None = None) -> list[dict[str, str | None]]:
        """List registered handlers.

        Args:
            task_type: Optional filter by task type

        Returns:
            List of handler info dicts
        """
        results = []

        task_types = [task_type] if task_type else list(self._handlers.keys())

        for tt in task_types:
            if tt not in self._handlers:
                continue

            for pattern in self._handlers[tt]:
                key = f"{tt}:{pattern}"
                results.append(
                    {
                        "task_type": tt,
                        "pattern": pattern,
                        "module_path": self._module_paths.get(key),
                    }
                )

        return results

    def load_handler_from_file(self, file_path: str | Path) -> int:
        """Load handlers from a Python file.

        The file should define handlers and call register() on the executor.

        Args:
            file_path: Path to handler file

        Returns:
            Number of handlers loaded
        """
        path = Path(file_path)
        if not path.exists():
            raise FileNotFoundError(f"Handler file not found: {file_path}")

        module_name = f"graduated_handler_{path.stem}"

        # Load module
        spec = importlib.util.spec_from_file_location(module_name, path)
        if spec is None or spec.loader is None:
            raise ImportError(f"Cannot load module from: {file_path}")

        module = importlib.util.module_from_spec(spec)
        sys.modules[module_name] = module

        # Track handlers before/after
        handler_count_before = sum(len(h) for h in self._handlers.values())

        spec.loader.exec_module(module)
        self._loaded_modules[str(path)] = module

        handler_count_after = sum(len(h) for h in self._handlers.values())
        loaded = handler_count_after - handler_count_before

        logger.info(
            "handlers_loaded_from_file",
            file_path=str(path),
            handlers_loaded=loaded,
        )

        return loaded

    def load_handlers_from_directory(
        self,
        directory: str | Path,
        pattern: str = "graduated_*.py",
    ) -> int:
        """Load all handlers from a directory.

        Args:
            directory: Directory containing handler files
            pattern: Glob pattern for handler files

        Returns:
            Total number of handlers loaded
        """
        dir_path = Path(directory)
        if not dir_path.exists():
            logger.warning(
                "handler_directory_not_found",
                directory=str(dir_path),
            )
            return 0

        total_loaded = 0
        for file_path in dir_path.glob(pattern):
            try:
                loaded = self.load_handler_from_file(file_path)
                total_loaded += loaded
            except Exception as e:
                logger.error(
                    "handler_load_failed",
                    file_path=str(file_path),
                    error=str(e),
                )

        logger.info(
            "handlers_loaded_from_directory",
            directory=str(dir_path),
            total_handlers=total_loaded,
        )

        return total_loaded

    def reload_handler(self, task_type: str, pattern: str) -> bool:
        """Hot-reload a specific handler.

        Args:
            task_type: Type of task
            pattern: Pattern signature

        Returns:
            True if reload successful
        """
        key = f"{task_type}:{pattern}"
        module_path = self._module_paths.get(key)

        if not module_path:
            logger.warning(
                "handler_reload_no_module_path",
                task_type=task_type,
                pattern=pattern,
            )
            return False

        # Unregister old handler
        self.unregister(task_type, pattern)

        # Reload module
        try:
            if module_path in self._loaded_modules:
                # Clear from sys.modules to force fresh load
                module = self._loaded_modules[module_path]
                module_name = module.__name__
                if module_name in sys.modules:
                    del sys.modules[module_name]

            self.load_handler_from_file(module_path)

            logger.info(
                "handler_reloaded",
                task_type=task_type,
                pattern=pattern,
                module_path=module_path,
            )
            return True

        except Exception as e:
            logger.error(
                "handler_reload_failed",
                task_type=task_type,
                pattern=pattern,
                error=str(e),
            )
            return False

    def reload_all(self) -> tuple[int, int]:
        """Reload all registered handlers.

        Returns:
            Tuple of (successful_reloads, failed_reloads)
        """
        handlers_info = self.list_handlers()
        successful = 0
        failed = 0

        for info in handlers_info:
            task_type = info["task_type"]
            pattern = info["pattern"]
            if info["module_path"] and task_type and pattern:
                if self.reload_handler(task_type, pattern):
                    successful += 1
                else:
                    failed += 1

        return successful, failed

    def clear(self) -> None:
        """Clear all registered handlers."""
        self._handlers.clear()
        self._module_paths.clear()
        self._loaded_modules.clear()
        logger.info("handler_registry_cleared")


# Global registry instance
_registry: HandlerRegistry | None = None
_registry_lock = threading.Lock()


def get_registry() -> HandlerRegistry:
    """Get the global handler registry."""
    global _registry
    if _registry is None:  # Fast path (no lock)
        with _registry_lock:
            if _registry is None:  # Double-check under lock
                _registry = HandlerRegistry()
    return _registry


def register_graduated_handler(
    task_type: str,
    pattern: str,
    handler: Callable,
    module_path: str | None = None,
) -> None:
    """Register a graduated handler with the global registry.

    This is the function called by generated handler modules.

    Args:
        task_type: Type of task
        pattern: Pattern signature
        handler: Handler function
        module_path: Path to module file
    """
    get_registry().register(task_type, pattern, handler, module_path)


async def initialize_registry(handlers_dir: str | Path | None = None) -> int:
    """Initialize the handler registry with graduated handlers.

    Called at server startup to load all existing graduated handlers.

    Args:
        handlers_dir: Directory containing graduated handlers

    Returns:
        Number of handlers loaded
    """
    from anomalon_kernel.application.agents.workflow.learning.config import get_config

    config = get_config()
    handlers_path = handlers_dir or config.code_generation.output_dir

    registry = get_registry()
    return registry.load_handlers_from_directory(handlers_path)
