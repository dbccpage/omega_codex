"""
Domain Invariants — Compatibility shim for migrated modules.

DEPRECATION NOTICE:
  The following modules have moved to anomalon_kernel/application/engines/hardened_lambdas/:

  - coend_calculus → hardened_lambdas/category/coend_calculus.py
  - cohomology → hardened_lambdas/category/cohomology.py
  - homotopy → hardened_lambdas/category/homotopy.py
  - twisted_cohomology → hardened_lambdas/category/twisted_cohomology.py
  - heyting → hardened_lambdas/category/heyting.py

  Imports from `anomalon_kernel.domain.invariants.{module}` continue to work via
  individual shim files. Direct `from anomalon_kernel.domain.invariants import *`
  is NOT supported to avoid circular imports.

  Please update imports to use the new paths:
    from anomalon_kernel.application.engines.hardened_lambdas.category.heyting import Omega

The following modules remain in domain/invariants/ as they are true domain objects:
  - bedrock, bedrock_genesis — Genesis ledger and hashing
  - cosmology — Cosmic tier definitions
  - embodiment — 4E cognition modes
  - latch, latches/ — Latch mechanisms
  - errors, types, standard — Domain error types
  - witness — Witness generation
  - physics_miner — Physics mining
  - laws, lifting, magic — Domain laws
  - combinators, constraints — Domain combinators
  - invariant_semiring — Semiring structure
  - temporal_monitor — Temporal monitoring
  - xi — Xi calculations
"""

from __future__ import annotations

# NOTE: Do NOT add wildcard imports here from hardened_lambdas/
# as this creates circular imports through application/engines/__init__.py.
# Use the individual shim files (e.g., `from anomalon_kernel.domain.invariants.heyting import Omega`)
# or import directly from the new location.

__all__: list[str] = []
