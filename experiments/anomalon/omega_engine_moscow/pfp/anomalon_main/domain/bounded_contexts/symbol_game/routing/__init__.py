"""Domain package for routing policies, scores, solvers, projectors, and outcome receipts.

AuthorityEffect: None.
"""

from __future__ import annotations

from importlib import import_module
from typing import TYPE_CHECKING, Any

if TYPE_CHECKING:
    from .corpus import FrozenCorpus
    from .hypothesis import LearningPolicyV1, RoutingHypothesis
    from .projection import TERMINALIZER_ID, RoutingPolicyProjector
    from .receipt import SelfImprovementReceipt
    from .score import PolicyScore, evaluate_policy, paired_promotion_rescore
    from .search import PolicySearchSolver, propose_routing_update

_EXPORTS: dict[str, tuple[str, str | None]] = {
    "FrozenCorpus": (".corpus", "FrozenCorpus"),
    "LearningPolicyV1": (".hypothesis", "LearningPolicyV1"),
    "PolicyScore": (".score", "PolicyScore"),
    "PolicySearchSolver": (".search", "PolicySearchSolver"),
    "RoutingHypothesis": (".hypothesis", "RoutingHypothesis"),
    "RoutingPolicyProjector": (".projection", "RoutingPolicyProjector"),
    "SelfImprovementReceipt": (".receipt", "SelfImprovementReceipt"),
    "TERMINALIZER_ID": (".projection", "TERMINALIZER_ID"),
    "evaluate_policy": (".score", "evaluate_policy"),
    "paired_promotion_rescore": (".score", "paired_promotion_rescore"),
    "propose_routing_update": (".search", "propose_routing_update"),
}

__all__ = [
    "FrozenCorpus",
    "LearningPolicyV1",
    "PolicyScore",
    "PolicySearchSolver",
    "RoutingHypothesis",
    "RoutingPolicyProjector",
    "SelfImprovementReceipt",
    "TERMINALIZER_ID",
    "evaluate_policy",
    "paired_promotion_rescore",
    "propose_routing_update",
]


def __getattr__(name: str) -> Any:
    if name not in _EXPORTS:
        raise AttributeError(f"module {__name__!r} has no attribute {name!r}")
    module_name, attribute = _EXPORTS[name]
    module = import_module(module_name, __name__)
    value = getattr(module, attribute) if attribute is not None else module
    globals()[name] = value
    return value


def __dir__() -> list[str]:
    return sorted(set(globals()) | set(__all__))
