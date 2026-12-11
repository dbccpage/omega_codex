"""Composition-root factories for agents and primitive swarms."""

from __future__ import annotations

from collections.abc import Mapping
from typing import TypeVar

from omega_engine_woland.use_cases.base_swarm.woland_swarm import OmegaEngineWolandSwarm

from ...domain.swarm_control import AgentSpec, ConfigurationError
from .ports import (
    Agent,
    AgentBuilder,
    AgentRuntime,
    AgentSelector,
    EventPublisher,
    MemoryPort,
    ModelPort,
    PolicyPort,
    Tool,
    ToolBrokerBuilder,
)
from .swarm import SequentialSwarm

T = TypeVar("T")


def _resolve(registry_name: str, registry: Mapping[str, T], ref: str) -> T:
    try:
        return registry[ref]
    except KeyError as error:
        raise ConfigurationError(
            f"UNKNOWN_{registry_name.upper()}_REF:{ref}"
        ) from error


class AgentFactory:
    """Resolve configuration once, then inject concrete ports into an agent."""

    def __init__(
        self,
        *,
        builders: Mapping[str, AgentBuilder],
        models: Mapping[str, ModelPort],
        memories: Mapping[str, MemoryPort],
        policies: Mapping[str, PolicyPort],
        tools: Mapping[str, Tool],
        broker_builder: ToolBrokerBuilder,
        events: EventPublisher,
    ) -> None:
        self._builders = dict(builders)
        self._models = dict(models)
        self._memories = dict(memories)
        self._policies = dict(policies)
        self._tools = dict(tools)
        self._broker_builder = broker_builder
        self._events = events

    def create(self, spec: AgentSpec) -> Agent:
        builder = _resolve("builder", self._builders, spec.kind)
        selected_tools = tuple(
            _resolve("tool", self._tools, ref) for ref in spec.tool_refs
        )
        runtime = AgentRuntime(
            model=_resolve("model", self._models, spec.model_ref),
            tools=self._broker_builder.build(selected_tools),
            memory=_resolve("memory", self._memories, spec.memory_ref),
            policy=_resolve("policy", self._policies, spec.policy_ref),
            events=self._events,
        )
        agent = builder.build(spec, runtime)
        if agent.agent_id != spec.agent_id:
            raise ConfigurationError(
                f"AGENT_ID_MISMATCH:{spec.agent_id}:{agent.agent_id}"
            )
        return agent


class SwarmFactory:
    def __init__(
        self,
        agent_factory: AgentFactory,
        selector: AgentSelector,
        events: EventPublisher,
        *,
        woland: OmegaEngineWolandSwarm,
    ) -> None:
        self._agent_factory = agent_factory
        self._selector = selector
        self._events = events
        self._woland = woland

    def create(
        self,
        specs: tuple[AgentSpec, ...],
        *,
        max_tasks: int = 64,
    ) -> SequentialSwarm:
        return SequentialSwarm(
            agents=tuple(self._agent_factory.create(spec) for spec in specs),
            selector=self._selector,
            events=self._events,
            max_tasks=max_tasks,
            woland=self._woland,
        )
