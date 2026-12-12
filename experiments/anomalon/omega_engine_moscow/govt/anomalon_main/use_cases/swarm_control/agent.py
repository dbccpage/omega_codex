"""Invariant-preserving base class for Omega Engine agents."""

from __future__ import annotations

from abc import ABC, abstractmethod
from dataclasses import replace

from ...domain.swarm_control import (
    AgentAction,
    AgentContext,
    AgentOutcome,
    AgentSpec,
    ContextMismatch,
    Delegate,
    Finish,
    MemoryRecord,
    Message,
    OutcomeStatus,
    RuntimeEvent,
    StepLimitExceeded,
    Task,
    ToolCall,
)
from .ports import AgentRuntime


class BaseAgent(ABC):
    """Template-method agent with bounded steps and explicit side-effect ports."""

    def __init__(self, spec: AgentSpec, runtime: AgentRuntime) -> None:
        super().__init__()
        self.spec = spec
        self.runtime = runtime

    @property
    def agent_id(self) -> str:
        return self.spec.agent_id

    @property
    def capabilities(self) -> tuple[str, ...]:
        return self.spec.capabilities

    async def run(self, task: Task, context: AgentContext) -> AgentOutcome:
        if context.task_id != task.task_id:
            raise ContextMismatch(
                f"CONTEXT_TASK_MISMATCH:{context.task_id}:{task.task_id}"
            )

        await self.runtime.policy.authorize("agent.run", self.agent_id, context)
        recalled = tuple(await self.runtime.memory.recall(self.agent_id, task))
        working = replace(
            context,
            messages=(*context.messages, *recalled),
            remaining_steps=self.spec.max_steps,
        )
        await self._publish(
            "agent.started",
            context,
            {"task_id": task.task_id, "max_steps": self.spec.max_steps},
        )

        try:
            for step_index in range(self.spec.max_steps):
                working = working.with_remaining_steps(self.spec.max_steps - step_index)
                action = await self.decide(task, working)

                if isinstance(action, Finish):
                    outcome = AgentOutcome(
                        agent_id=self.agent_id,
                        task_id=task.task_id,
                        status=OutcomeStatus.COMPLETED,
                        output=action.output,
                    )
                    await self._remember(task, working, outcome)
                    await self._publish(
                        "agent.completed",
                        context,
                        {"task_id": task.task_id},
                    )
                    return outcome

                if isinstance(action, Delegate):
                    outcome = AgentOutcome(
                        agent_id=self.agent_id,
                        task_id=task.task_id,
                        status=OutcomeStatus.DELEGATED,
                        handoffs=(action.task,),
                    )
                    await self._remember(task, working, outcome)
                    await self._publish(
                        "agent.delegated",
                        context,
                        {
                            "task_id": task.task_id,
                            "handoff_task_id": action.task.task_id,
                        },
                    )
                    return outcome

                if not isinstance(action, ToolCall):
                    raise TypeError(
                        f"unsupported agent action: {type(action).__name__}"
                    )

                await self.runtime.policy.authorize(
                    f"tool.invoke:{action.tool_name}",
                    self.agent_id,
                    working,
                )
                result = await self.runtime.tools.invoke(action, working)
                working = working.with_message(
                    Message(
                        role="tool",
                        name=result.tool_name,
                        content=str(result.content),
                        metadata={
                            "call_id": result.call_id,
                            "is_error": result.is_error,
                        },
                    )
                )

            raise StepLimitExceeded(
                f"STEP_LIMIT:{self.agent_id}:{task.task_id}:{self.spec.max_steps}"
            )
        except Exception as error:  # noqa: BLE001 - agent supervisor publishes failure and re-raises
            await self._publish(
                "agent.failed",
                context,
                {
                    "task_id": task.task_id,
                    "error_type": type(error).__name__,
                },
            )
            raise

    async def _remember(
        self,
        task: Task,
        context: AgentContext,
        outcome: AgentOutcome,
    ) -> None:
        await self.runtime.memory.remember(
            MemoryRecord(
                agent_id=self.agent_id,
                task_id=task.task_id,
                messages=context.messages,
                outcome=outcome,
            )
        )

    async def _publish(
        self,
        event_type: str,
        context: AgentContext,
        payload: dict[str, object],
    ) -> None:
        await self.runtime.events.publish(
            RuntimeEvent(
                event_type=event_type,
                run_id=context.run_id,
                subject_id=self.agent_id,
                payload=payload,
            )
        )

    @abstractmethod
    async def decide(
        self,
        task: Task,
        context: AgentContext,
    ) -> AgentAction:
        """Return one typed action for the current bounded step."""
