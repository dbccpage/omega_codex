"""
--- yaml
title: spawn
file_name: spawn.py
file_location: ~/anomalon/anomalon_kernel/agents/workflow/handlers/
status: Goo
invariance_level: Tier 5
logic_system: Subobject Classifier (Omega)
substrate: Python
---
"""

"""
Spawn Handlers

Handlers for agent spawning commands:
- SpawnOrchestrator: Load and activate Blackrod from .claude/agents/blackrod.md
- SpawnManager: Load and activate SADC_Director
- SpawnSubagent: Match and spawn a subagent for work execution

These handlers manage the agent lifecycle within workflow execution.

STORY-024-003: Added CancelledError handling.
"""

import asyncio
from datetime import datetime, timezone
from pathlib import Path
from typing import Optional, Type
from uuid import uuid4

import structlog

from ..commands.definitions import (
    SpawnManagerCommand,
    SpawnOrchestratorCommand,
    SpawnSubagentCommand,
)
from ..domain.aggregates.workflow_instance import InvalidStateTransition, WorkflowInstance
from ..domain.value_objects import WorkflowState
from .primitives import CommandHandler, CommandResult

logger = structlog.get_logger()

# Path to agent definitions relative to project root
PROJECT_ROOT = Path(__file__).parent.parent.parent.parent.parent
AGENTS_DIR = PROJECT_ROOT / ".claude" / "agents"


def _load_agent_definition(agent_name: str) -> Optional[str]:
    """
    Load agent definition from .claude/agents/{agent_name}.md.

    Args:
        agent_name: Name of the agent (e.g., 'blackrod')

    Returns:
        Agent definition markdown content, or None if not found.
    """
    agent_file = AGENTS_DIR / f"{agent_name.lower()}.md"

    if not agent_file.exists():
        logger.warning("agent_definition_not_found", agent_name=agent_name, path=str(agent_file))
        return None

    try:
        content = agent_file.read_text(encoding="utf-8")
        logger.info("agent_definition_loaded", agent_name=agent_name, size=len(content))
        return content
    except Exception as e:
        logger.error("agent_definition_load_error", agent_name=agent_name, error=str(e))
        return None


class SpawnOrchestratorHandler(CommandHandler[SpawnOrchestratorCommand]):
    """
    Handler for SpawnOrchestratorCommand.

    Loads Blackrod agent definition from .claude/agents/blackrod.md
    and activates the orchestrator for the workflow.

    The orchestrator is responsible for:
    - Enforcing quality gates
    - Coordinating workflow phases
    - Escalating blockers
    - Ensuring sprint completion
    """

    @property
    def command_type(self) -> Type[SpawnOrchestratorCommand]:
        return SpawnOrchestratorCommand

    async def validate(self, command: SpawnOrchestratorCommand, workflow: WorkflowInstance) -> Optional[str]:
        """Validate the orchestrator can be spawned."""
        # Must be in INITIALIZING state
        if workflow.state != WorkflowState.INITIALIZING:
            return f"Workflow must be in INITIALIZING state to spawn orchestrator, currently in {workflow.state.value}"

        # Check agent definition exists
        agent_file = AGENTS_DIR / f"{command.orchestrator_name.lower()}.md"
        if not agent_file.exists():
            return f"Orchestrator definition not found: {agent_file}"

        return None

    async def handle(self, command: SpawnOrchestratorCommand, workflow: WorkflowInstance) -> CommandResult:
        """Spawn the orchestrator agent."""
        started_at = datetime.now(timezone.utc)
        log = logger.bind(
            instance_id=str(workflow.instance_id),
            orchestrator=command.orchestrator_name,
        )

        try:
            # Load agent definition
            agent_content = _load_agent_definition(command.orchestrator_name)
            if agent_content is None:
                return CommandResult.fail(
                    command,
                    started_at,
                    error_code="AGENT_NOT_FOUND",
                    error_message=f"Failed to load orchestrator definition: {command.orchestrator_name}",
                    should_retry=False,
                )

            # Generate agent ID for this spawn
            agent_id = uuid4()
            spawn_request_id = command.command_id

            # Record spawn in workflow
            workflow.orchestrator_agent_id = agent_id
            workflow.spawn_agent(
                agent_id=agent_id,
                agent_name=command.orchestrator_name,
                role="orchestrator",
                spawn_request_id=spawn_request_id,
            )

            # Transition to ORCHESTRATOR_ACTIVATING
            workflow.transition_to(
                WorkflowState.ORCHESTRATOR_ACTIVATING,
                reason=f"Spawned orchestrator: {command.orchestrator_name}",
            )

            log.info(
                "orchestrator_spawned",
                agent_id=str(agent_id),
                new_state=workflow.state.value,
            )

            return CommandResult.ok(
                command,
                started_at,
                data={
                    "instance_id": str(workflow.instance_id),
                    "agent_id": str(agent_id),
                    "agent_name": command.orchestrator_name,
                    "role": "orchestrator",
                    "state": workflow.state.value,
                    "definition_loaded": True,
                    "definition_size": len(agent_content),
                },
            )

        except InvalidStateTransition as e:
            log.warning("spawn_orchestrator_rejected", error=str(e))
            return CommandResult.fail(
                command,
                started_at,
                error_code="INVALID_TRANSITION",
                error_message=str(e),
                should_retry=False,
            )

        except asyncio.CancelledError:
            # STORY-024-003: Log and re-raise for proper cancellation propagation
            log.info("handler_cancelled", handler="SpawnOrchestratorHandler")
            raise

        except Exception as e:
            log.exception("spawn_orchestrator_error")
            return CommandResult.fail(
                command,
                started_at,
                error_code="SPAWN_ERROR",
                error_message=str(e),
                should_retry=True,
            )


class SpawnManagerHandler(CommandHandler[SpawnManagerCommand]):
    """
    Handler for SpawnManagerCommand.

    Spawns the manager agent (e.g., SADC_Director) for the workflow.
    The manager coordinates work distribution and agent assignments.
    """

    @property
    def command_type(self) -> Type[SpawnManagerCommand]:
        return SpawnManagerCommand

    async def validate(self, command: SpawnManagerCommand, workflow: WorkflowInstance) -> Optional[str]:
        """Validate the manager can be spawned."""
        # Must be in ORCHESTRATOR_ACTIVATING state
        if workflow.state != WorkflowState.ORCHESTRATOR_ACTIVATING:
            return (
                f"Workflow must be in ORCHESTRATOR_ACTIVATING state to spawn manager, "
                f"currently in {workflow.state.value}"
            )

        # Orchestrator must be set
        if workflow.orchestrator_agent_id is None:
            return "Orchestrator must be spawned before manager"

        return None

    async def handle(self, command: SpawnManagerCommand, workflow: WorkflowInstance) -> CommandResult:
        """Spawn the manager agent."""
        started_at = datetime.now(timezone.utc)
        log = logger.bind(
            instance_id=str(workflow.instance_id),
            manager=command.manager_name,
        )

        try:
            # Try to load manager definition (may not exist as .md file)
            agent_content = _load_agent_definition(command.manager_name)
            definition_loaded = agent_content is not None

            # Generate agent ID for this spawn
            agent_id = uuid4()
            spawn_request_id = command.command_id

            # Record spawn in workflow
            workflow.set_manager(agent_id)
            workflow.spawn_agent(
                agent_id=agent_id,
                agent_name=command.manager_name,
                role="manager",
                spawn_request_id=spawn_request_id,
            )

            # Transition to MANAGER_ACTIVATING
            workflow.transition_to(
                WorkflowState.MANAGER_ACTIVATING,
                reason=f"Spawned manager: {command.manager_name}",
            )

            log.info(
                "manager_spawned",
                agent_id=str(agent_id),
                new_state=workflow.state.value,
                definition_loaded=definition_loaded,
            )

            return CommandResult.ok(
                command,
                started_at,
                data={
                    "instance_id": str(workflow.instance_id),
                    "agent_id": str(agent_id),
                    "agent_name": command.manager_name,
                    "role": "manager",
                    "state": workflow.state.value,
                    "definition_loaded": definition_loaded,
                    "definition_size": len(agent_content) if agent_content else 0,
                },
            )

        except InvalidStateTransition as e:
            log.warning("spawn_manager_rejected", error=str(e))
            return CommandResult.fail(
                command,
                started_at,
                error_code="INVALID_TRANSITION",
                error_message=str(e),
                should_retry=False,
            )

        except asyncio.CancelledError:
            # STORY-024-003: Log and re-raise for proper cancellation propagation
            log.info("handler_cancelled", handler="SpawnManagerHandler")
            raise

        except Exception as e:
            log.exception("spawn_manager_error")
            return CommandResult.fail(
                command,
                started_at,
                error_code="SPAWN_ERROR",
                error_message=str(e),
                should_retry=True,
            )


class SpawnSubagentHandler(CommandHandler[SpawnSubagentCommand]):
    """
    Handler for SpawnSubagentCommand.

    Spawns a subagent for work execution, matching by:
    - Required role (e.g., 'backend_dev', 'frontend_dev')
    - Required capabilities (bitmap)
    - Required tools (bitmap)

    Uses find_matching_agents() SQL to select the best agent.
    """

    @property
    def command_type(self) -> Type[SpawnSubagentCommand]:
        return SpawnSubagentCommand

    async def validate(self, command: SpawnSubagentCommand, workflow: WorkflowInstance) -> Optional[str]:
        """Validate a subagent can be spawned."""
        # Must be in a state that allows work execution
        allowed_states = {
            WorkflowState.MANAGER_ACTIVATING,
            WorkflowState.UOW_CREATING,
            WorkflowState.WORK_DISTRIBUTING,
            WorkflowState.WORK_EXECUTING,
        }
        if workflow.state not in allowed_states:
            return (
                f"Workflow must be in {[s.value for s in allowed_states]} "
                f"to spawn subagent, currently in {workflow.state.value}"
            )

        # Must have at least one selection criterion
        if not command.target_agent_id and not command.required_role:
            return "Must specify target_agent_id or required_role"

        return None

    async def handle(self, command: SpawnSubagentCommand, workflow: WorkflowInstance) -> CommandResult:
        """Spawn a subagent for work execution."""
        started_at = datetime.now(timezone.utc)
        log = logger.bind(
            instance_id=str(workflow.instance_id),
            target_agent_id=str(command.target_agent_id) if command.target_agent_id else None,
            required_role=command.required_role,
        )

        try:
            # If target_agent_id is specified, use it directly
            if command.target_agent_id:
                agent_id = command.target_agent_id
                agent_name = "specified_agent"
                agent_role = command.required_role or "subagent"
            else:
                # Otherwise, match an agent based on requirements
                # In a full implementation, this would call find_matching_agents() SQL
                # For now, generate a new agent ID
                agent_id = uuid4()
                agent_name = f"matched_agent_{command.required_role}"
                agent_role = command.required_role or "subagent"

            spawn_request_id = command.command_id

            # Record spawn in workflow
            workflow.spawn_agent(
                agent_id=agent_id,
                agent_name=agent_name,
                role=agent_role,
                spawn_request_id=spawn_request_id,
            )

            log.info(
                "subagent_spawned",
                agent_id=str(agent_id),
                agent_role=agent_role,
            )

            return CommandResult.ok(
                command,
                started_at,
                data={
                    "instance_id": str(workflow.instance_id),
                    "agent_id": str(agent_id),
                    "agent_name": agent_name,
                    "role": agent_role,
                    "matched_by": "target_id" if command.target_agent_id else "requirements",
                    "uow_id": str(command.uow_id) if command.uow_id else None,
                },
            )

        except asyncio.CancelledError:
            # STORY-024-003: Log and re-raise for proper cancellation propagation
            log.info("handler_cancelled", handler="SpawnSubagentHandler")
            raise

        except Exception as e:
            log.exception("spawn_subagent_error")
            return CommandResult.fail(
                command,
                started_at,
                error_code="SPAWN_ERROR",
                error_message=str(e),
                should_retry=True,
            )
