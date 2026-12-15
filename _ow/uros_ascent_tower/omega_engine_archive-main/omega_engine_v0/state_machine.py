"""
--- yaml
title: state_machine
file_name: state_machine.py
file_location: ~/anomalon/anomalon_kernel/application/services/sdlc/shared/state_machine.py
status: Goo
invariance_level: Tier 0
logic_system: Subobject Classifier (Omega)
substrate: Python
---

Generic State Machine for Orchestration

Provides a reusable state machine that can be used by both
Sprint Construction and Research Construction orchestrators.
"""

from __future__ import annotations

from dataclasses import dataclass, field
from datetime import datetime
from enum import Enum
from typing import Any, Callable, Generic, Optional, TypeVar

from anomalon_kernel.infrastructure.logging.structlog_adapter import get_logger

log = get_logger(__name__)

# Type variable for state enum
S = TypeVar("S", bound=Enum)


class InvalidStateError(Exception):
    """Raised when attempting an operation on an invalid state."""


class InvalidTransitionError(Exception):
    """Raised when attempting an invalid state transition."""


@dataclass
class StateTransition:
    """Records a state transition."""

    from_state: str
    event: str
    to_state: str
    timestamp: datetime = field(default_factory=datetime.utcnow)
    metadata: dict[str, Any] = field(default_factory=dict)


class StateMachine(Generic[S]):
    """
    Generic state machine for orchestration workflows.

    Supports:
    - Enum-based states
    - Event-driven transitions
    - Transition history tracking
    - Callbacks on state changes
    - State persistence

    Example:
        class Phase(Enum):
            PLANNING = "planning"
            REVIEW = "review"
            COMPLETE = "complete"

        transitions = {
            Phase.PLANNING: {"complete_planning": Phase.REVIEW},
            Phase.REVIEW: {"approve": Phase.COMPLETE, "reject": Phase.PLANNING},
        }

        sm = StateMachine(
            states=list(Phase),
            transitions=transitions,
            initial_state=Phase.PLANNING
        )

        sm.transition("complete_planning")  # -> Phase.REVIEW
        sm.transition("approve")            # -> Phase.COMPLETE
    """

    def __init__(
        self,
        states: list[S],
        transitions: dict[S, dict[str, S]],
        initial_state: Optional[S] = None,
    ):
        self.states = states
        self.transitions = transitions
        self.current_state: Optional[S] = initial_state or (states[0] if states else None)
        self.history: list[StateTransition] = []

        # Callbacks
        self._on_enter: dict[S, list[Callable[[S, S], None]]] = {}
        self._on_exit: dict[S, list[Callable[[S, S], None]]] = {}
        self._on_transition: list[Callable[[StateTransition], None]] = []

    @property
    def state(self) -> Optional[S]:
        """Get current state."""
        return self.current_state

    @property
    def state_value(self) -> Optional[str]:
        """Get current state as string value."""
        return self.current_state.value if self.current_state else None

    def can_transition(self, event: str) -> bool:
        """Check if a transition is valid from current state."""
        if self.current_state is None:
            return False
        if self.current_state not in self.transitions:
            return False
        return event in self.transitions[self.current_state]

    def get_valid_events(self) -> list[str]:
        """Get list of valid events from current state."""
        if self.current_state is None or self.current_state not in self.transitions:
            return []
        return list(self.transitions[self.current_state].keys())

    def transition(self, event: str, metadata: Optional[dict[str, Any]] = None) -> S:
        """
        Execute a state transition.

        Args:
            event: The event triggering the transition
            metadata: Optional metadata to store with the transition

        Returns:
            The new state after transition

        Raises:
            InvalidStateError: If current state is invalid
            InvalidTransitionError: If the transition is not allowed
        """
        if self.current_state is None:
            raise InvalidStateError("State machine has no current state")

        if self.current_state not in self.transitions:
            raise InvalidStateError(f"No transitions defined from state '{self.current_state.value}'")

        valid_transitions = self.transitions[self.current_state]
        if event not in valid_transitions:
            raise InvalidTransitionError(
                f"Cannot trigger event '{event}' from state '{self.current_state.value}'. "
                f"Valid events: {list(valid_transitions.keys())}"
            )

        old_state = self.current_state
        new_state = valid_transitions[event]

        # Execute exit callbacks
        self._fire_exit_callbacks(old_state, new_state)

        # Record transition
        transition_record = StateTransition(
            from_state=old_state.value,
            event=event,
            to_state=new_state.value,
            metadata=metadata or {},
        )
        self.history.append(transition_record)

        # Update state
        self.current_state = new_state

        # Execute enter callbacks
        self._fire_enter_callbacks(old_state, new_state)

        # Execute general transition callbacks
        for callback in self._on_transition:
            callback(transition_record)

        log.debug(
            "State transition",
            from_state=old_state.value,
            trigger=event,
            to_state=new_state.value,
        )

        return new_state

    def set_state(self, state: S) -> None:
        """
        Directly set the current state (for restoration/resumption).

        This bypasses transition validation and callbacks.
        """
        if state not in self.states:
            raise InvalidStateError(f"Invalid state: {state}")
        self.current_state = state

    def reset(self, initial_state: Optional[S] = None) -> None:
        """Reset the state machine."""
        self.current_state = initial_state or (self.states[0] if self.states else None)
        self.history.clear()

    def on_enter(self, state: S, callback: Callable[[S, S], None]) -> "StateMachine":
        """Register a callback for entering a state."""
        if state not in self._on_enter:
            self._on_enter[state] = []
        self._on_enter[state].append(callback)
        return self

    def on_exit(self, state: S, callback: Callable[[S, S], None]) -> "StateMachine":
        """Register a callback for exiting a state."""
        if state not in self._on_exit:
            self._on_exit[state] = []
        self._on_exit[state].append(callback)
        return self

    def on_any_transition(self, callback: Callable[[StateTransition], None]) -> "StateMachine":
        """Register a callback for any transition."""
        self._on_transition.append(callback)
        return self

    def _fire_enter_callbacks(self, from_state: S, to_state: S) -> None:
        """Fire callbacks registered for entering a state."""
        if to_state in self._on_enter:
            for callback in self._on_enter[to_state]:
                callback(from_state, to_state)

    def _fire_exit_callbacks(self, from_state: S, to_state: S) -> None:
        """Fire callbacks registered for exiting a state."""
        if from_state in self._on_exit:
            for callback in self._on_exit[from_state]:
                callback(from_state, to_state)

    def to_dict(self) -> dict[str, Any]:
        """Serialize state machine to dict."""
        return {
            "current_state": self.current_state.value if self.current_state else None,
            "history": [
                {
                    "from_state": t.from_state,
                    "event": t.event,
                    "to_state": t.to_state,
                    "timestamp": t.timestamp.isoformat(),
                    "metadata": t.metadata,
                }
                for t in self.history
            ],
        }

    def load_history(self, history_data: list[dict[str, Any]]) -> None:
        """Load transition history from serialized data."""
        self.history = [
            StateTransition(
                from_state=h["from_state"],
                event=h["event"],
                to_state=h["to_state"],
                timestamp=datetime.fromisoformat(h["timestamp"]),
                metadata=h.get("metadata", {}),
            )
            for h in history_data
        ]


class LinearStateMachine(StateMachine[S]):
    """
    A state machine with linear progression through phases.

    Simplifies creation for sequential workflows like:
    PHASE_1 -> PHASE_2 -> PHASE_3 -> COMPLETE
    """

    def __init__(
        self,
        phases: list[S],
        advance_event: str = "complete",
        complete_state: Optional[S] = None,
    ):
        """
        Create a linear state machine.

        Args:
            phases: Ordered list of phases (states)
            advance_event: Event name to advance to next phase
            complete_state: Optional terminal state (defaults to last phase)
        """
        # Build transitions for linear progression
        transitions: dict[S, dict[str, S]] = {}

        for i, phase in enumerate(phases[:-1]):
            transitions[phase] = {advance_event: phases[i + 1]}

        # Last phase has no transitions (terminal)
        if phases:
            transitions[phases[-1]] = {}

        super().__init__(
            states=phases,
            transitions=transitions,
            initial_state=phases[0] if phases else None,
        )

        self.advance_event = advance_event

    def advance(self, metadata: Optional[dict[str, Any]] = None) -> Optional[S]:
        """
        Advance to the next phase.

        Returns:
            The new phase, or None if already at terminal state
        """
        if not self.can_transition(self.advance_event):
            return None
        return self.transition(self.advance_event, metadata)

    def is_complete(self) -> bool:
        """Check if at terminal state."""
        return not self.can_transition(self.advance_event)
