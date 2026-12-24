# ruff: noqa: F403
"""Evaluated Path Kernels (EPK) Package."""

from .core import *
from .defects import *
from omega_kernels.evaluated_path import *
from .metrics import *
from .residuals import *
from .composition import (
    CompositionRecord as CompositionRecord,
    g2_action_additive as g2_action_additive,
    g3_evaluator_factorizes as g3_evaluator_factorizes,
    evaluator_residual as evaluator_residual,
)
from .error import (
    EpkError as EpkError,
    DefectThresholdExceededError as DefectThresholdExceededError,
    UngluedSegmentError as UngluedSegmentError,
    LedgerIntegrityError as LedgerIntegrityError,
)
from .ledger import TraceRecord as TraceRecord, TraceLedger as TraceLedger

__all__ = [
    "CompositionRecord",
    "g2_action_additive",
    "g3_evaluator_factorizes",
    "evaluator_residual",
    "EpkError",
    "DefectThresholdExceededError",
    "UngluedSegmentError",
    "LedgerIntegrityError",
    "TraceRecord",
    "TraceLedger",
]

# BEGIN GENERATED RUST SURFACE
# Lazy Rust-surface exports; existing Python implementations win.
from importlib import import_module as _rust_surface_import_module

_RUST_SURFACE_EXPORTS = {
    "BoundarySlice": "omega_epk.core",
    "CompositionRecord": "omega_epk.core",
    "CompositionReport": "omega_epk.composition",
    "DEFAULT_EPSILON": "omega_epk.residuals",
    "EpkError": "omega_epk.error",
    "EpkMetrics": "omega_epk.metrics",
    "EpkResidualFamilyError": "omega_epk.ledger",
    "EpkResidualFamilyReceipt": "omega_epk.ledger",
    "EpkResidualLedger": "omega_epk.ledger",
    "EvaluatorEvent": "omega_epk.core",
    "GluingDefect": "omega_epk.defects",
    "IDENTITY_TOL": "omega_epk.metrics",
    "Kernel": "omega_kernels.evaluated_path",
    "KernelKey": "omega_kernels.evaluated_path",
    "ResidualKernelReport": "omega_epk.residuals",
    "TraceLedger": "omega_epk.core",
    "TraceRecord": "omega_epk.core",
    "action_gluing_defect": "omega_epk.defects",
    "analyze_composition": "omega_epk.composition",
    "as_outcome": "omega_epk.ledger",
    "authority_effect": "omega_epk.ledger",
    "boundary_in_slice": "omega_epk.composition",
    "calculate_metrics": "omega_epk.metrics",
    "compose_kernels": "omega_kernels.evaluated_path",
    "composed_kernel": "omega_kernels.evaluated_path",
    "contains": "omega_epk.core",
    "evaluator_gluing_defect": "omega_epk.defects",
    "evaluator_residual": "omega_epk.composition",
    "fold_evaluator_events": "omega_epk.core",
    "from_metrics": "omega_epk.ledger",
    "from_records": "omega_epk.core",
    "g2_action_additive": "omega_epk.composition",
    "g3_evaluator_factorizes": "omega_epk.composition",
    "get": "omega_epk.core",
    "insert": "omega_epk.core",
    "is_empty": "omega_epk.core",
    "len": "omega_epk.core",
    "local_product": "omega_epk.core",
    "new": "omega_epk.core",
    "path_weight": "omega_kernels.evaluated_path",
    "register_stabilized_family": "omega_epk.ledger",
    "residual_kernel_error": "omega_epk.residuals",
    "resolve_boundary": "omega_epk.core",
    "segment_kernel": "omega_kernels.evaluated_path",
    "validate_metric_identity": "omega_epk.metrics",
    "weighted_path_weight": "omega_kernels.evaluated_path",
    "with_obstruction_status": "omega_epk.ledger",
}


def __getattr__(name: str):
    target = _RUST_SURFACE_EXPORTS.get(name)
    if target is None:
        raise AttributeError(f"module {__name__!r} has no attribute {name!r}")
    module = _rust_surface_import_module(target)
    value = getattr(module, name)
    globals()[name] = value
    return value


__all__ = sorted(set(globals().get("__all__", ())) | set(_RUST_SURFACE_EXPORTS))
# END GENERATED RUST SURFACE
