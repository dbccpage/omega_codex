"""Verification Bounded Context.

AuthorityEffect: None.

Encapsulates the mechanical Lean 4 bridge, formal contracts, decode
controls and the Symbol Game bridge.
"""

from __future__ import annotations

from omega_engine_pfp.domain.bounded_contexts.verification import (
    bridge,
    contracts,
    lean_bridge,
)

__all__ = [
    "bridge",
    "contracts",
    "lean_bridge",
]
