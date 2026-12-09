"""Release bounded context domain package.

AuthorityEffect: None.
"""

from __future__ import annotations

import importlib
from typing import TYPE_CHECKING, Any

if TYPE_CHECKING:
    from anomalon.omega_engine.operations.domain.release.errors import ReleaseMeasurementError, VersionPinError
    from anomalon.omega_engine.operations.domain.release.lggr import classify_gluing
    from anomalon.omega_engine.operations.domain.release.models import DeferredLists, GateResult, GateStatus, LggrAuditReport, RcGateReceipt, SurfaceReport, ToolchainInfo
    from anomalon.omega_engine.operations.domain.release.ports import IGitProvider, IHeadCheckout, ILggrHost, IProcessExecutor, MeasurementPorts
    from anomalon.omega_engine.operations.domain.release.version import assert_version_pinning, get_cargo_workspace_version, get_pyproject_version, get_train_version, pep440_to_semver, semver_to_pep440

__all__ = ['DeferredLists', 'GateResult', 'GateStatus', 'IGitProvider', 'IHeadCheckout', 'ILggrHost', 'IProcessExecutor', 'LggrAuditReport', 'MeasurementPorts', 'RcGateReceipt', 'ReleaseMeasurementError', 'SurfaceReport', 'ToolchainInfo', 'VersionPinError', 'assert_version_pinning', 'classify_gluing', 'get_cargo_workspace_version', 'get_pyproject_version', 'get_train_version', 'pep440_to_semver', 'semver_to_pep440']

_LAZY_IMPORTS: dict[str, tuple[str, str]] = {
    'ReleaseMeasurementError': ('anomalon.omega_engine.operations.domain.release.errors', 'ReleaseMeasurementError'),
    'VersionPinError': ('anomalon.omega_engine.operations.domain.release.errors', 'VersionPinError'),
    'classify_gluing': ('anomalon.omega_engine.operations.domain.release.lggr', 'classify_gluing'),
    'DeferredLists': ('anomalon.omega_engine.operations.domain.release.models', 'DeferredLists'),
    'GateResult': ('anomalon.omega_engine.operations.domain.release.models', 'GateResult'),
    'GateStatus': ('anomalon.omega_engine.operations.domain.release.models', 'GateStatus'),
    'LggrAuditReport': ('anomalon.omega_engine.operations.domain.release.models', 'LggrAuditReport'),
    'RcGateReceipt': ('anomalon.omega_engine.operations.domain.release.models', 'RcGateReceipt'),
    'SurfaceReport': ('anomalon.omega_engine.operations.domain.release.models', 'SurfaceReport'),
    'ToolchainInfo': ('anomalon.omega_engine.operations.domain.release.models', 'ToolchainInfo'),
    'IGitProvider': ('anomalon.omega_engine.operations.domain.release.ports', 'IGitProvider'),
    'IHeadCheckout': ('anomalon.omega_engine.operations.domain.release.ports', 'IHeadCheckout'),
    'ILggrHost': ('anomalon.omega_engine.operations.domain.release.ports', 'ILggrHost'),
    'IProcessExecutor': ('anomalon.omega_engine.operations.domain.release.ports', 'IProcessExecutor'),
    'MeasurementPorts': ('anomalon.omega_engine.operations.domain.release.ports', 'MeasurementPorts'),
    'assert_version_pinning': ('anomalon.omega_engine.operations.domain.release.version', 'assert_version_pinning'),
    'get_cargo_workspace_version': ('anomalon.omega_engine.operations.domain.release.version', 'get_cargo_workspace_version'),
    'get_pyproject_version': ('anomalon.omega_engine.operations.domain.release.version', 'get_pyproject_version'),
    'get_train_version': ('anomalon.omega_engine.operations.domain.release.version', 'get_train_version'),
    'pep440_to_semver': ('anomalon.omega_engine.operations.domain.release.version', 'pep440_to_semver'),
    'semver_to_pep440': ('anomalon.omega_engine.operations.domain.release.version', 'semver_to_pep440'),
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
