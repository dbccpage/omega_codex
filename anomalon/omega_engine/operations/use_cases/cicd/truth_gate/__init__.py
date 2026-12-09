"""Receipt truth gate compatibility package barrel.

AuthorityEffect: None.
Origin: anomalon/omega_engine/operations/use_cases/cicd/truth_gate (EPIC-OE-OECICD)
Claim: urn:omega:operations:use_cases:cicd:truth_gate:package:v1
Scope fence: Lazy PEP 562 barrel re-exporting consolidated receipt_truth_gate symbols; creates no execution authority.
"""

from __future__ import annotations

import importlib
from typing import TYPE_CHECKING, Any

if TYPE_CHECKING:
    from anomalon.omega_engine.operations.use_cases.cicd.receipt_truth_gate import (
        ConsistencyChecker,
        ReceiptTruthGate,
        ResolvabilityChecker,
        RoadmapChecker,
    )
    from anomalon.omega_engine.operations.use_cases.cicd.truth_gate.filesystem_cache import (
        lake_targets,
        test_basenames,
        unbuildable_targets,
    )

__all__ = (
    "ConsistencyChecker",
    "ReceiptTruthGate",
    "ResolvabilityChecker",
    "RoadmapChecker",
    "lake_targets",
    "test_basenames",
    "unbuildable_targets",
)

_LAZY_IMPORTS: dict[str, tuple[str, str]] = {
    "ConsistencyChecker": (
        "anomalon.omega_engine.operations.use_cases.cicd.receipt_truth_gate",
        "ConsistencyChecker",
    ),
    "ReceiptTruthGate": (
        "anomalon.omega_engine.operations.use_cases.cicd.receipt_truth_gate",
        "ReceiptTruthGate",
    ),
    "ResolvabilityChecker": (
        "anomalon.omega_engine.operations.use_cases.cicd.receipt_truth_gate",
        "ResolvabilityChecker",
    ),
    "RoadmapChecker": (
        "anomalon.omega_engine.operations.use_cases.cicd.receipt_truth_gate",
        "RoadmapChecker",
    ),
    "lake_targets": (
        "anomalon.omega_engine.operations.use_cases.cicd.truth_gate.filesystem_cache",
        "lake_targets",
    ),
    "test_basenames": (
        "anomalon.omega_engine.operations.use_cases.cicd.truth_gate.filesystem_cache",
        "test_basenames",
    ),
    "unbuildable_targets": (
        "anomalon.omega_engine.operations.use_cases.cicd.truth_gate.filesystem_cache",
        "unbuildable_targets",
    ),
}


def __getattr__(name: str) -> Any:
    target = _LAZY_IMPORTS.get(name)
    if target is not None:
        mod_name, attr_name = target
        mod = importlib.import_module(mod_name)
        val = getattr(mod, attr_name)
        globals()[name] = val
        return val
    raise AttributeError(f"module {__name__!r} has no attribute {name!r}")


def __dir__() -> list[str]:
    return sorted(set(globals()) | set(__all__))
