"""
--- yaml
title: monads
file_name: monads.py
file_location: ~/anomalon/anomalon_kernel/domain/primitives/monads.py
status: Goo
invariance_level: Tier 0
logic_system: Subobject Classifier (Omega)
substrate: Python
---

THE KLEISLI CATEGORY (Agency as Composition).

This module implements the specific Monads required for the Anomalon Kernel.
It treats 'Agency' not as a class, but as a composite Monadic Context.

The 3 Monads of Agency:
1. EscalationMonad (Metabolism): Stop-on-Success / Continue-on-Failure.
2. WriterMonad (Audit): Handles logging/auditing.
3. DistributionMonad (Probabilistic): Handles branching.
4. RouterMonad (Mind): State + Fuel + Trace.
"""

from __future__ import annotations
from typing import TypeVar, Generic, Callable, Any, Tuple, List, Union
from dataclasses import dataclass, field
from .primitives.result import Result, Ok, Err

T = TypeVar("T")
U = TypeVar("U")
E = TypeVar("E")
Log = TypeVar("Log")
S = TypeVar("S")

# 1. The "Fish" Operator (Kleisli Composition)
def fish(
    f: Callable[[T], Result[U, E]], 
    g: Callable[[U], Result[Any, E]]
) -> Callable[[T], Result[Any, E]]:
    """
    The Kleisli Composition Operator (>=>).
    Composes two effectful functions f and g.
    
    Signature: (A -> M(B)) -> (B -> M(C)) -> (A -> M(C))
    """
    def composed(x: T) -> Result[Any, E]:
        res_u = f(x)
        if res_u.is_err:
            return Err(res_u.unwrap_err())
        return g(res_u.unwrap())
    return composed

# 2. The Writer Monad (for Audit Logs)
@dataclass(frozen=True)
class Writer(Generic[T, Log]):
    """
    The Writer Monad.
    Wraps a value and a log, allowing computation while accumulating side-effect logs.
    """
    value: T
    log: List[Log] = field(default_factory=list)
    
    def bind(self, f: Callable[[T], "Writer[U, Log]"]) -> "Writer[U, Log]":
        """
        Monadic Bind.
        Applies f to value, and appends the new logs to the existing logs.
        """
        result = f(self.value)
        return Writer(result.value, self.log + result.log)
        
    @classmethod
    def pure(cls, value: T) -> "Writer[T, Log]":
        return cls(value, [])
        
    def tell(self, new_log: Log) -> "Writer[T, Log]":
        """Append a log entry without changing the value."""
        return Writer(self.value, self.log + [new_log])

# 3. The Distribution Monad (for Probabilistic Logic)
@dataclass(frozen=True)
class Distribution(Generic[T]):
    """
    The Distribution Monad (List Monad).
    Represents a value that can take multiple states with associated probabilities (implicit weights for now).
    """
    outcomes: List[T]
    
    def bind(self, f: Callable[[T], "Distribution[U]"]) -> "Distribution[U]":
        """
        Monadic Bind.
        Applies f to each outcome, flattening the results into a single list of possibilities.
        """
        new_outcomes = []
        for outcome in self.outcomes:
            result = f(outcome)
            new_outcomes.extend(result.outcomes)
        return Distribution(new_outcomes)
        
    @classmethod
    def pure(cls, value: T) -> "Distribution[T]":
        return cls([value])

# 4. The Router Monad (The Agent's Mind)
@dataclass(frozen=True)
class RouterState(Generic[S]):
    """Immutable state wrapper containing domain state + fuel."""
    domain_state: S
    fuel: int
    trace: List[str] = field(default_factory=list)

    def decrement(self) -> "RouterState[S]":
        return RouterState(self.domain_state, self.fuel - 1, self.trace)
    
    def add_trace(self, step_name: str) -> "RouterState[S]":
        return RouterState(self.domain_state, self.fuel, self.trace + [step_name])

class RouterMonad(Generic[S, T]):
    """
    The Agent's Mind. 
    Signature: State -> (Result[A, Error], State)
    """
    def __init__(self, run: Callable[[RouterState[S]], Tuple[Result[T, str], RouterState[S]]]):
        self._run = run

    def run(self, state: RouterState[S]) -> Tuple[Result[T, str], RouterState[S]]:
        # Enforce the Fuel Invariant (Halting Problem approximation)
        if state.fuel <= 0:
            return Err("FUEL_EXHAUSTED"), state
        return self._run(state.decrement())

    def bind(self, f: Callable[[T], "RouterMonad[S, U]"]) -> "RouterMonad[S, U]":
        """
        Monadic Bind (>>=). 
        Chains computations *only* if the previous step Succeeded AND Fuel remains.
        """
        def _next(state: RouterState[S]) -> Tuple[Result[U, str], RouterState[S]]:
            # 1. Run current step
            result_a, state_prime = self.run(state)
            
            # 2. Short-circuit on Error (Coal)
            if result_a.is_err:
                # Type gymnastics to convert Err[T] to Result[U]
                return Err(result_a.unwrap_err()), state_prime
            
            # 3. Apply next function f to value (Diamond)
            next_monad = f(result_a.unwrap())
            return next_monad.run(state_prime)
            
        return RouterMonad(_next)

    @classmethod
    def pure(cls, value: T) -> "RouterMonad[S, T]":
        return cls(lambda s: (Ok(value), s))

# 5. The Escalation Monad (The Agent's Metabolism)
@dataclass(frozen=True)
class Handled(Generic[T]):
    """Terminating State: The anomaly was resolved (Left)."""
    value: T

@dataclass(frozen=True)
class Escalate(Generic[T]):
    """Propagating State: The anomaly persists to the next tier (Right)."""
    value: T

class EscalationMonad(Generic[T]):
    """
    The Agent's Body.
    Models the workflow: Filter -> Distill -> Vector -> Triage -> Forge.
    Stop-on-Success, Continue-on-Failure.
    """
    def __init__(self, state: Union[Handled[T], Escalate[T]]):
        self.state = state

    def bind(self, func: Callable[[T], "EscalationMonad[T]"]) -> "EscalationMonad[T]":
        """
        The 'Fish' Operator (>=>) logic.
        If current state is Escalate -> Run next tier (func).
        If current state is Handled  -> Skip next tier, propagate success.
        """
        if isinstance(self.state, Handled):
             return self # Short-circuit: Logic stops here.
        elif isinstance(self.state, Escalate):
             return func(self.state.value) # Continue: Pass anomaly to next tier.
        else:
             raise ValueError("Invalid Escalation State")

    @classmethod
    def lift(cls, value: T) -> "EscalationMonad[T]":
        """Start the chain with an unhandled issue."""
        return cls(Escalate(value))

    def resolve(self) -> T:
        """Extract the final state (either handled or fully escalated)."""
        return self.state.value
