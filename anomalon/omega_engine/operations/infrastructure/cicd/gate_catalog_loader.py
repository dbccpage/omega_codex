"""Install the gate catalog and default CI/CD domain ports from infrastructure.

The domain catalog and ports stay unbound until this composition helper runs.

AuthorityEffect: None.
Origin: anomalon/omega_engine/operations/infrastructure/cicd (EPIC-OE-OECICD)
Claim: urn:omega:operations:infrastructure:cicd:gate_catalog_loader:v1
Scope fence: Installs gate catalog YAML and default domain port adapters; creates no execution authority.
"""

from __future__ import annotations

from typing import Any

from anomalon.omega_engine.operations.domain.cicd.catalog import (
    GATE_CATALOG_V3,
    install_gate_catalog,
)
from anomalon.omega_engine.operations.domain.cicd.gate_spec import load_gate_catalog_yaml
from anomalon.omega_engine.operations.domain.cicd.protocols import (
    get_gate_evaluator,
    register_gate_evaluator,
    register_local_ci_serializer_factory,
)
from anomalon.omega_engine.operations.infrastructure.cicd.filesystem_text import (
    FilesystemTextReader,
)


def _load_default_serializer() -> Any:
    from anomalon.omega_engine.operations.infrastructure.cicd.serialization import (
        LocalCiSerializer,
    )

    return LocalCiSerializer()


def ensure_gate_catalog() -> None:
    """Install the YAML catalog and default CI/CD port factories idempotently."""
    register_local_ci_serializer_factory(_load_default_serializer)
    if get_gate_evaluator() is None:
        from anomalon.omega_engine.operations.infrastructure.cicd.rust_gate_evaluator import (
            RustGateEvaluator,
        )

        register_gate_evaluator(RustGateEvaluator())
    if not GATE_CATALOG_V3.installed():
        install_gate_catalog(load_gate_catalog_yaml(FilesystemTextReader()))

