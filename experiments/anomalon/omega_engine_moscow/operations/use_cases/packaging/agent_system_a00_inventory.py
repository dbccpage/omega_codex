"""Deterministic Agent-System Inventory (Phase A00).

Refactored modular entry point forwarding to:
- `omega_engine_operations.domain.packaging.inventory_models`
- `omega_engine_operations.use_cases.packaging.inventory`
"""

from __future__ import annotations

from omega_engine_operations.use_cases.packaging.inventory import (
    main,
)

if __name__ == "__main__":
    raise SystemExit(main())
