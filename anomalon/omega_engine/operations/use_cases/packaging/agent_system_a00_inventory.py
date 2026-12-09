"""Deterministic Agent-System Inventory (Phase A00).

Refactored modular entry point forwarding to:
- `anomalon.omega_engine.operations.domain.packaging.inventory_models`
- `anomalon.omega_engine.operations.use_cases.packaging.inventory`
"""

from __future__ import annotations

from anomalon.omega_engine.operations.use_cases.packaging.inventory import (
    main,
)

if __name__ == "__main__":
    raise SystemExit(main())
