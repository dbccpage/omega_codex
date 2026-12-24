"""Omega Engine spine (Python prototype): GTLA-shaped transitions + OOP interfaces.

Doctrine: 007_coda_gtla/docs/gtla_representation_level_enforcement.md
AuthorityEffect: None by default. Not a promotion certificate.

Thinking shape (operator preference):
  IPrimitiveDifference, ICochain, IResidual, IObstruction, ...
  → Algorithm Prime 000–002
  → host roles: IPipeline, IEngine, IEvaluator, ITrace, IReplayer, ...

Rust later: traits mirror these ABCs; no OOP inheritance required.
"""

from .kinds import AuthorityKind, Grade, TransitionEffect
from .levels import RepresentationLevel, LevelSpec, load_level_registry, get_level
from .transition import TransitionRecord, RoleIds, compose_none
from .interfaces import (
    IPrimitiveDifference,
    IChain,
    ICochain,
    IDZero,
    IDOne,
    IResidual,
    IObstruction,
    IRepresentation,
    IOperator,
    IPipeline,
    IEngine,
    IEvaluator,
    ITerminalizer,
    ITrace,
    IReplayer,
    INarrative,
    IProposal,
    IRuntime,
)

__all__ = [
    "AuthorityKind",
    "Grade",
    "TransitionEffect",
    "RepresentationLevel",
    "LevelSpec",
    "load_level_registry",
    "get_level",
    "TransitionRecord",
    "RoleIds",
    "compose_none",
    "IPrimitiveDifference",
    "IChain",
    "ICochain",
    "IDZero",
    "IDOne",
    "IResidual",
    "IObstruction",
    "IRepresentation",
    "IOperator",
    "IPipeline",
    "IEngine",
    "IEvaluator",
    "ITerminalizer",
    "ITrace",
    "IReplayer",
    "INarrative",
    "IProposal",
    "IRuntime",
]

AUTHORITY_EFFECT_DEFAULT = "None"
SCHEMA_VERSION = "omega_engine_spine.v0"
