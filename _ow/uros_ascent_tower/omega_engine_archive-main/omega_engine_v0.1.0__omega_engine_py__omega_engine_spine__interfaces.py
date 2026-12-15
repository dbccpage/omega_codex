"""OOP interface spine (how the operator thinks).

Python today: ABCs with I* names.
Rust later: traits with the same jobs (no inheritance).

Prime Algo 000–002 sit *on top of* these interfaces:
  000 declaration order → packets of IRepresentation + TransitionRecord
  001 adapter descent soundness → IOperator / level adapters
  002 continue-until-unauthorized → IPipeline loop with effect None default

AuthorityEffect: None by default on all host roles.
"""

from __future__ import annotations

from abc import ABC, abstractmethod
from typing import Any, Generic, Sequence, TypeVar

from .kinds import AuthorityKind, Grade, TransitionEffect
from .transition import TransitionRecord

T = TypeVar("T")
R = TypeVar("R")


# --- Math / obstruction shape (your natural vocabulary) ---


class IRepresentation(ABC):
    """Everything in the model world is a representation (doctrine R1)."""

    @abstractmethod
    def representation_id(self) -> str: ...

    @abstractmethod
    def level_id(self) -> str:
        """Registry level this representation is evaluated under."""
        ...


class IPrimitiveDifference(ABC):
    """Non-sameness that is admitted before repair (PrimDiff face)."""

    @abstractmethod
    def carrier_id(self) -> str: ...

    @abstractmethod
    def as_digest(self) -> str: ...


class IChain(ABC, Generic[T]):
    """Directed chain of cells (0-skeleton style)."""

    @abstractmethod
    def cells(self) -> Sequence[T]: ...


class ICochain(ABC, Generic[T]):
    """Cochain data at declared degree."""

    @abstractmethod
    def degree(self) -> int: ...

    @abstractmethod
    def values(self) -> Sequence[T]: ...


class IDZero(ABC):
    """d0: C0 → C1 face."""

    @abstractmethod
    def apply(self, c0: Any) -> Any: ...


class IDOne(ABC):
    """d1: C1 → C2 face (when admitted)."""

    @abstractmethod
    def apply(self, c1: Any) -> Any: ...


class IResidual(ABC):
    """What survives licensed repair (diagnostic — not AuthStanding)."""

    @abstractmethod
    def digest(self) -> str: ...

    @abstractmethod
    def is_zero(self) -> bool: ...


class IObstruction(ABC):
    """System-relative obstruction object (GTOC face) — not Promote."""

    @abstractmethod
    def obstruction_id(self) -> str: ...

    @abstractmethod
    def as_digest(self) -> str: ...


# --- Host roles (existing Omega shape, made explicit) ---


class IOperator(ABC):
    """Named morphism u on representations; always emits TransitionRecord."""

    @abstractmethod
    def name(self) -> str: ...

    @abstractmethod
    def kind(self) -> AuthorityKind: ...

    @abstractmethod
    def apply(
        self,
        source: IRepresentation,
        *,
        system_id: str,
        scope: str,
    ) -> tuple[IRepresentation, TransitionRecord]: ...


class IEvaluator(ABC):
    """Observer-side comparison / residual / status. Accept ≠ Promoted."""

    @abstractmethod
    def evaluate(
        self,
        subject: IRepresentation,
        *,
        system_id: str,
        scope: str,
    ) -> TransitionRecord: ...


class ITerminalizer(ABC):
    """Maps run outcome to typed terminal (routing/status ≠ Act grade)."""

    @abstractmethod
    def terminalize(self, record: TransitionRecord) -> TransitionRecord: ...


class ITrace(ABC):
    """Append-only attempt/evidence log."""

    @abstractmethod
    def append(self, record: TransitionRecord) -> None: ...

    @abstractmethod
    def records(self) -> Sequence[TransitionRecord]: ...


class IReplayer(ABC):
    """Re-check witnesses; seal is metadata only (seal ⇏ Promote)."""

    @abstractmethod
    def replay(self, record: TransitionRecord) -> TransitionRecord: ...


class INarrative(ABC):
    """Human-readable reading — never grade."""

    @abstractmethod
    def render(self, record: TransitionRecord) -> str: ...


class IProposal(ABC):
    """Candidate claim / use. Proposer cannot self-authorizer under high assurance."""

    @abstractmethod
    def claim(self) -> str: ...

    @abstractmethod
    def as_representation(self) -> IRepresentation: ...

    def default_effect(self) -> TransitionEffect:
        return TransitionEffect.NONE


class IEngine(ABC):
    """Executes a declared operator family under S_L."""

    @abstractmethod
    def system_id(self) -> str: ...

    @abstractmethod
    def run(
        self,
        operator: IOperator,
        source: IRepresentation,
        *,
        scope: str,
    ) -> tuple[IRepresentation, TransitionRecord]: ...


class IPipeline(ABC):
    """Ordered composition of steps; compose effect-None → None."""

    @abstractmethod
    def steps(self) -> Sequence[IOperator]: ...

    @abstractmethod
    def run(
        self,
        source: IRepresentation,
        *,
        system_id: str,
        scope: str,
    ) -> tuple[IRepresentation, Sequence[TransitionRecord]]: ...


class IRuntime(ABC):
    """Host that owns engine + trace + default effect None."""

    @abstractmethod
    def engine(self) -> IEngine: ...

    @abstractmethod
    def trace(self) -> ITrace: ...

    def default_grade(self) -> Grade:
        return Grade.NONE
