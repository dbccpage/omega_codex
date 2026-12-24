"""omega_agent_registry package root — agent registry and specification system."""

from typing import Dict as Dict, List as List, Optional as Optional


class AgentSpec:
    """Specification of an Omega Engine agent."""

    def __init__(
        self, name: str, role: str, skills: Optional[List[str]] = None
    ) -> None:
        self.name = name
        self.role = role
        self.skills = skills or []


class AgentRegistry:
    """Registry managing active engine agents."""

    def __init__(self) -> None:
        self._agents: Dict[str, AgentSpec] = {}

    def register(self, spec: AgentSpec) -> None:
        self._agents[spec.name] = spec

    def get(self, name: str) -> Optional[AgentSpec]:
        return self._agents.get(name)

    def list_agents(self) -> List[str]:
        return list(self._agents.keys())


from .swarm import (
    CategoricalSwarm as CategoricalSwarm,
    CategoricalSwarmReport as CategoricalSwarmReport,
    SwarmAgentFunctor as SwarmAgentFunctor,
)  # noqa: E402

__all__ = [
    "AgentSpec",
    "AgentRegistry",
    "SwarmAgentFunctor",
    "CategoricalSwarmReport",
    "CategoricalSwarm",
]
