"""Normal forms domain layer: relational dependency algebra, contract predicates, and Pydantic models.

AuthorityEffect: None.
"""

from __future__ import annotations

import importlib
from typing import TYPE_CHECKING, Any

if TYPE_CHECKING:
    from .bqnf_validator import BqnfBoundary, BqnfCdcEvent, BqnfEvaluationResult, BqnfValidator
    from .contracts import NFClassification, NFIdentity, NFPurpose, NormalFormContract, NormalFormVerificationReceipt, ProofObligation

__all__ = ['BqnfBoundary', 'BqnfCdcEvent', 'BqnfEvaluationResult', 'BqnfValidator', 'NFIdentity', 'NFPurpose', 'NFClassification', 'ProofObligation', 'NormalFormContract', 'NormalFormVerificationReceipt']

_LAZY_IMPORTS: dict[str, tuple[str, str]] = {
    'BqnfBoundary': ('.bqnf_validator', 'BqnfBoundary'),
    'BqnfCdcEvent': ('.bqnf_validator', 'BqnfCdcEvent'),
    'BqnfEvaluationResult': ('.bqnf_validator', 'BqnfEvaluationResult'),
    'BqnfValidator': ('.bqnf_validator', 'BqnfValidator'),
    'NFClassification': ('.contracts', 'NFClassification'),
    'NFIdentity': ('.contracts', 'NFIdentity'),
    'NFPurpose': ('.contracts', 'NFPurpose'),
    'NormalFormContract': ('.contracts', 'NormalFormContract'),
    'NormalFormVerificationReceipt': ('.contracts', 'NormalFormVerificationReceipt'),
    'ProofObligation': ('.contracts', 'ProofObligation'),
}


def __getattr__(name: str) -> Any:
    target = _LAZY_IMPORTS.get(name)
    if target is not None:
        mod_name, attr_name = target
        mod = importlib.import_module(mod_name, __name__)
        val = getattr(mod, attr_name)
        globals()[name] = val
        return val
    raise AttributeError(f"module {__name__!r} has no attribute {name!r}")


def __dir__() -> list[str]:
    return sorted(set(globals()) | set(__all__))
