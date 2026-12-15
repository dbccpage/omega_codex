"""
--- yaml
title: base
file_name: base.py
file_location: ~/anomalon/anomalon_kernel/domain/agents/base.py
status: Goo
invariance_level: Tier 0
logic_system: Subobject Classifier (Omega)
substrate: Python
---
"""

"""
LEVEL 0: THE AGENT MONAD (Interface).

Defines the Agent as a Stateful Functor $M(S)$.
An Agent encapsulates State (Context) and provides a runtime for Skills.

Mathematical Structure:
    Agent :: State -> (State, Event)

Invariant:
    Conservation of Information (Inputs must account for outputs).
"""

from typing import Protocol, TypeVar, Generic, Any, runtime_checkable
from dataclasses import dataclass, field
from datetime import datetime
import uuid

# T = TypeVar("T")  # The type of the value inside the monad (usually the Result)
S = TypeVar("S", bound="AgentState")  # The State type

@dataclass
class AgentState:
    """
    The immutable State Monad context.
    Represents the agent's memory, context, and current focus.
    """
    session_id: str
    step_count: int
    memory: dict[str, Any] = field(default_factory=dict)
    context: dict[str, Any] = field(default_factory=dict)
    history: list[dict[str, Any]] = field(default_factory=list)
    
    def evolve(self, **changes) -> "AgentState":
        """
        Functional update: returns a new state with changes applied.
        Preserves immutability.
        """
        # Create a shallow copy of the dataclass
        new_state = AgentState(
            session_id=self.session_id,
            step_count=self.step_count,
            memory=self.memory.copy(),
            context=self.context.copy(),
            history=self.history.copy()
        )
        
        # Apply changes
        for key, value in changes.items():
            if hasattr(new_state, key):
                setattr(new_state, key, value)
            else:
                # If key is not a field, assume it goes into context or memory based on some logic?
                # For simplicity, strict field updates only for now, or define specific behavior.
                # Actually, let's keep it simple: specific fields only.
                pass
                
        return new_state

    def add_history(self, action: str, result: Any) -> "AgentState":
        """
        Append an event to history (monadic bind side-effect).
        """
        new_state = self.evolve()
        new_state.history.append({
            "step": self.step_count,
            "timestamp": datetime.now().isoformat(),
            "action": action,
            "result": str(result)
        })
        new_state.step_count += 1
        return new_state


@dataclass
class AgentEvent:
    """A discrete event emitted by the Agent Monad."""
    type: str
    payload: dict[str, Any]
    timestamp: str = field(default_factory=lambda: datetime.now().isoformat())
    id: str = field(default_factory=lambda: str(uuid.uuid4()))


@runtime_checkable
class IAgent(Protocol[S]):
    """
    The Agent Protocol (Level 0).
    Maps State -> (State, Event).
    """
    
    @property
    def id(self) -> str:
        """Unique identifier for this agent instance."""
        ...

    @property
    def name(self) -> str:
        """Human-readable name (Persona)."""
        ...
        
    def run(self, state: S) -> tuple[S, AgentEvent]:
        """
        Execute one step of the agent's policy.
        
        Args:
            state: The current immutable state.
            
        Returns:
            A tuple of (New State, Emitted Event).
        """
        ...
        
    def bind(self, func: Any) -> "IAgent[S]":
        """
        Monadic Bind (>>=).
        Compose this agent with another function or agent.
        """
        ...
