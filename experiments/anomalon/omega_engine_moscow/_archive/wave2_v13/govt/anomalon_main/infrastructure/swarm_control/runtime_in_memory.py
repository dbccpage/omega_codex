"""Standard-library adapters for local execution and deterministic tests."""

from __future__ import annotations

from collections import deque
from collections.abc import Awaitable, Callable, Mapping, Sequence
from dataclasses import dataclass, field
from typing import Any

from ...use_cases.swarm_control.agent import BaseAgent
from ...use_cases.swarm_control.ports import Agent, AgentRuntime, Tool
from ...domain.swarm_control import (
    AgentContext,
    AgentSpec,
    ConfigurationError,
    MemoryRecord,
    Message,
    PolicyDenied,
    RuntimeEvent,
    Task,
    ToolCall,
    ToolNotFound,
    ToolResult,
)


@dataclass(slots=True)
class InMemoryEventPublisher:
    events: list[RuntimeEvent] = field(default_factory=list)

    async def publish(self, event: RuntimeEvent) -> None:
        self.events.append(event)


@dataclass(slots=True)
class InMemoryMemory:
    records: list[MemoryRecord] = field(default_factory=list)

    async def recall(
        self,
        agent_id: str,
        task: Task,
        limit: int = 10,
    ) -> Sequence[Message]:
        if limit <= 0:
            return ()
        messages = [
            message
            for record in self.records
            if record.agent_id == agent_id and record.task_id == task.task_id
            for message in record.messages
        ]
        return tuple(messages[-limit:])

    async def remember(self, record: MemoryRecord) -> None:
        self.records.append(record)


@dataclass(slots=True)
class AllowAllPolicy:
    authorizations: list[tuple[str, str]] = field(default_factory=list)

    async def authorize(
        self,
        operation: str,
        subject: str,
        context: AgentContext,
    ) -> None:
        del context
        self.authorizations.append((operation, subject))


@dataclass(slots=True)
class DenyOperationsPolicy:
    denied_operations: frozenset[str]

    async def authorize(
        self,
        operation: str,
        subject: str,
        context: AgentContext,
    ) -> None:
        del context
        if operation in self.denied_operations:
            raise PolicyDenied(f"POLICY_DENIED:{operation}:{subject}")


ToolHandler = Callable[
    [Mapping[str, Any], AgentContext],
    Awaitable[Any],
]


@dataclass(frozen=True, slots=True)
class CallableTool:
    name: str
    handler: ToolHandler

    async def invoke(
        self,
        call: ToolCall,
        context: AgentContext,
    ) -> ToolResult:
        return ToolResult(
            call_id=call.call_id,
            tool_name=self.name,
            content=await self.handler(call.arguments, context),
        )


class InMemoryToolBroker:
    def __init__(self, tools: Sequence[Tool]) -> None:
        names = [tool.name for tool in tools]
        if len(names) != len(set(names)):
            raise ConfigurationError("tool names must be unique within a broker")
        self._tools = {tool.name: tool for tool in tools}

    async def invoke(
        self,
        call: ToolCall,
        context: AgentContext,
    ) -> ToolResult:
        try:
            tool = self._tools[call.tool_name]
        except KeyError as error:
            raise ToolNotFound(f"TOOL_NOT_ADMITTED:{call.tool_name}") from error
        result = await tool.invoke(call, context)
        if result.call_id != call.call_id or result.tool_name != call.tool_name:
            raise RuntimeError(f"TOOL_RESULT_MISMATCH:{call.call_id}:{call.tool_name}")
        return result


class InMemoryToolBrokerBuilder:
    def build(self, tools: Sequence[Tool]) -> InMemoryToolBroker:
        return InMemoryToolBroker(tools)


class StaticModel:
    """Return a finite sequence of responses without external I/O."""

    def __init__(self, responses: Sequence[Message]) -> None:
        self._responses = deque(responses)

    async def complete(
        self,
        messages: Sequence[Message],
        context: AgentContext,
    ) -> Message:
        del messages, context
        if not self._responses:
            raise RuntimeError("STATIC_MODEL_EXHAUSTED")
        return self._responses.popleft()


@dataclass(frozen=True, slots=True)
class AgentClassBuilder:
    agent_type: type[BaseAgent]

    def build(self, spec: AgentSpec, runtime: AgentRuntime) -> Agent:
        return self.agent_type(spec, runtime)
