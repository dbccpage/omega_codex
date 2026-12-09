"""The domain package root re-exports its declared public names.

Those names used to resolve through ``__getattr__`` by importing the package
from inside itself. That call recurses. They are ordinary imports now.
"""

from __future__ import annotations

import anomalon.omega_engine.operations.domain as domain
from anomalon.omega_engine.operations.domain.cicd import catalog as catalog_module


def test_domain_public_names_import_without_recursion() -> None:
    missing = [name for name in domain.__all__ if not hasattr(domain, name)]
    assert missing == []
    assert domain.GATE_CATALOG_V3 == catalog_module.GATE_CATALOG_V3
    assert len(domain.GATE_CATALOG_V3) >= 1
