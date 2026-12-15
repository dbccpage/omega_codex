"""
--- yaml
title: registry
file_name: registry.py
file_location: ~/anomalon/anomalon_kernel/agents/workflow/handlers/
status: Goo
invariance_level: Tier 5
logic_system: Subobject Classifier (Omega)
substrate: Python
---
"""

"""
Handler Registry

Provides centralized handler registration and lookup.
The registry is used by the CommandDispatcher to find
the appropriate handler for each command type.

Usage:
    registry = HandlerRegistry()
    registry.register(InitializeWorkflowHandler())
    registry.register(TransitionStateHandler())

    # Lookup by command type name
    handler = registry.get("InitializeWorkflow")

    # Or use factory for default handlers
    handlers = get_default_handlers()
"""

from typing import Dict, List, Optional

import structlog

from .primitives import CommandHandler

logger = structlog.get_logger()


class HandlerRegistry:
    """
    Registry for command handlers.

    Ensures each command type has exactly one handler
    and provides efficient lookup by command type name.
    """

    def __init__(self) -> None:
        self._handlers: Dict[str, CommandHandler] = {}

    def register(self, handler: CommandHandler) -> None:
        """
        Register a handler for its command type.

        Args:
            handler: The handler instance to register

        Raises:
            ValueError: If a handler is already registered for this command type
        """
        cmd_type = handler.command_type.__name__
        if cmd_type in self._handlers:
            raise ValueError(f"Handler already registered for {cmd_type}")
        self._handlers[cmd_type] = handler
        logger.info("handler_registered", command_type=cmd_type)

    def unregister(self, command_type: str) -> None:
        """
        Remove a handler from the registry.

        Args:
            command_type: The command type name to unregister
        """
        if command_type in self._handlers:
            del self._handlers[command_type]
            logger.info("handler_unregistered", command_type=command_type)

    def get(self, command_type: str) -> Optional[CommandHandler]:
        """
        Get the handler for a command type.

        Args:
            command_type: The command type name (e.g., "InitializeWorkflow")

        Returns:
            The handler instance, or None if not registered
        """
        return self._handlers.get(command_type)

    def list_registered(self) -> List[str]:
        """
        List all registered command types.

        Returns:
            List of command type names
        """
        return list(self._handlers.keys())

    def __len__(self) -> int:
        """Return the number of registered handlers."""
        return len(self._handlers)

    def __contains__(self, command_type: str) -> bool:
        """Check if a handler is registered for a command type."""
        return command_type in self._handlers


def get_default_handlers() -> List[CommandHandler]:
    """
    Factory function that returns the default set of handlers.

    This function creates fresh instances of all standard handlers.
    Use this when initializing the worker or dispatcher.

    Returns:
        List of CommandHandler instances for all standard commands

    Note:
        Handlers are imported here to avoid circular imports
        and to allow lazy loading.
    """
    handlers: List[CommandHandler] = []

    # Import and instantiate handlers lazily
    # This will be populated as handlers are implemented in STORY-013-02/03
    try:
        from .lifecycle import (
            FinalizeWorkflowHandler,
            InitializeWorkflowHandler,
            TransitionStateHandler,
        )

        handlers.extend(
            [
                InitializeWorkflowHandler(),
                TransitionStateHandler(),
                FinalizeWorkflowHandler(),
            ]
        )
    except ImportError:
        logger.debug("lifecycle_handlers_not_available")

    try:
        from .spawn import (
            SpawnManagerHandler,
            SpawnOrchestratorHandler,
            SpawnSubagentHandler,
        )

        handlers.extend(
            [
                SpawnOrchestratorHandler(),
                SpawnManagerHandler(),
                SpawnSubagentHandler(),
            ]
        )
    except ImportError:
        logger.debug("spawn_handlers_not_available")

    try:
        from .uow import (
            AssignWorkHandler,
            CreateUOWHandler,
            ExecuteWorkItemHandler,
        )

        handlers.extend(
            [
                CreateUOWHandler(),
                AssignWorkHandler(),
                ExecuteWorkItemHandler(),
            ]
        )
    except ImportError:
        logger.debug("uow_handlers_not_available")

    try:
        from .evaluation import (
            CollectActivationEvalHandler,
            CollectDeactivationEvalHandler,
            ValidateEvalHandler,
            WriteEvalHandler,
        )

        handlers.extend(
            [
                CollectActivationEvalHandler(),
                CollectDeactivationEvalHandler(),
                ValidateEvalHandler(),
                WriteEvalHandler(),
            ]
        )
    except ImportError:
        logger.debug("evaluation_handlers_not_available")

    logger.info("default_handlers_loaded", count=len(handlers))
    return handlers
