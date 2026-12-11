"""Mathematics Bounded Context.

AuthorityEffect: None.

Encapsulates the MSS-N tower grammar, cohomology, homology, normal forms,
AST cochains, rewriting systems, exact solvers and finite gauge spaces.
"""

from __future__ import annotations

from importlib import import_module
from typing import TYPE_CHECKING, Any

if TYPE_CHECKING:
    from . import (
        ast_cochain,
        cochain,
        cohomology,
        exact,
        finite_gauge,
        homology,
        normal_forms,
        quantum,
        rewriting,
        solvers,
        tower,
    )
    from .cochain import (
        ClosedNonExactClass,
        CochainRefusal,
        ExactCoboundary,
        NonClosedEdgeData,
        PrimeTriadContext,
        PromptCellComplex,
    )
    from .finite_gauge import (
        CandidateCheck,
        CheckerIdentity,
        GaugeFrontier,
        GaugeRefusal,
        GaugeRefusalCode,
        GraphSpec,
        RunConfig,
        SearchReceipt,
        SignedEdge,
        Witness,
        fixture_catalog,
    )

_EXPORTS: dict[str, tuple[str, str | None]] = {
    "CandidateCheck": (".finite_gauge", "CandidateCheck"),
    "CheckerIdentity": (".finite_gauge", "CheckerIdentity"),
    "ClosedNonExactClass": (".cochain", "ClosedNonExactClass"),
    "CochainRefusal": (".cochain", "CochainRefusal"),
    "ExactCoboundary": (".cochain", "ExactCoboundary"),
    "GaugeFrontier": (".finite_gauge", "GaugeFrontier"),
    "GaugeRefusal": (".finite_gauge", "GaugeRefusal"),
    "GaugeRefusalCode": (".finite_gauge", "GaugeRefusalCode"),
    "GraphSpec": (".finite_gauge", "GraphSpec"),
    "NonClosedEdgeData": (".cochain", "NonClosedEdgeData"),
    "PrimeTriadContext": (".cochain", "PrimeTriadContext"),
    "PromptCellComplex": (".cochain", "PromptCellComplex"),
    "RunConfig": (".finite_gauge", "RunConfig"),
    "SearchReceipt": (".finite_gauge", "SearchReceipt"),
    "SignedEdge": (".finite_gauge", "SignedEdge"),
    "Witness": (".finite_gauge", "Witness"),
    "ast_cochain": (".ast_cochain", None),
    "cochain": (".cochain", None),
    "cohomology": (".cohomology", None),
    "exact": (".exact", None),
    "finite_gauge": (".finite_gauge", None),
    "fixture_catalog": (".finite_gauge", "fixture_catalog"),
    "homology": (".homology", None),
    "normal_forms": (".normal_forms", None),
    "quantum": (".quantum", None),
    "rewriting": (".rewriting", None),
    "solvers": (".solvers", None),
    "tower": (".tower", None),
}

__all__ = [
    "CandidateCheck",
    "CheckerIdentity",
    "ClosedNonExactClass",
    "CochainRefusal",
    "ExactCoboundary",
    "GaugeFrontier",
    "GaugeRefusal",
    "GaugeRefusalCode",
    "GraphSpec",
    "NonClosedEdgeData",
    "PrimeTriadContext",
    "PromptCellComplex",
    "RunConfig",
    "SearchReceipt",
    "SignedEdge",
    "Witness",
    "ast_cochain",
    "cochain",
    "cohomology",
    "exact",
    "finite_gauge",
    "fixture_catalog",
    "homology",
    "normal_forms",
    "quantum",
    "rewriting",
    "solvers",
    "tower",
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
