"""Pure Domain Sink for the Omega Codex Atlas bounded context.

Contains only value objects, aggregates, domain ports (Protocols),
pure domain services, and the Railway-Oriented Programming Result/Refusal types.
Zero outer-layer imports and zero I/O.
"""

from __future__ import annotations

__all__ = ["models", "ports", "rop", "services"]
