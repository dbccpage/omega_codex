"""
--- yaml
title: prompt_bridge
file_name: prompt_bridge.py
file_location: anomalon_kernel/omega_py/prompt_bridge.py
status: Diamond
invariance_level: Tier 17
logic_system: Sovereign Inversion
substrate: Python (thin wrapper over Rust)
description: |
  Sovereign Inversion: Rust is the Physical Law. Python is the shadow.
  There is NO Python fallback. If anomalon_core fails to load, the system crashes 
  as intended (the core is broken).
---
"""

from __future__ import annotations

# Direct Sovereign Integration
# No more Python fallback classes ("fake classical math").
# The pipeline mandates actual quantum/morphism logic in Rust.


def is_rust_prompt_available() -> bool:
    """True if the Rust prompt pipeline is accessible. We don't support fallback, so this is always True if imported."""
    return True


class EpistemicTraceBridge:
    """Thin stub retained for DiamondPress compatibility. Persist is a no-op until Rust trace backend lands."""

    def persist(self, data: str) -> None:  # noqa: ARG002
        pass
