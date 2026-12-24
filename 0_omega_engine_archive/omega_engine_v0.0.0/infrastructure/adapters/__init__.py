"""
--- yaml
title: Kernel Ports
file_name: __init__.py
file_location: ~/anomalon/anomalon_kernel/ports/
status: Crystallized
invariance_level: Tier 0 (Boundary)
logic_system: Category Theory / Hexagonal Architecture
substrate: Python
---

Protocol-only boundary definitions for kernel purity.

Ports define the interfaces that the kernel expects from the outside world.
Adapters (in backend/adapters/) provide concrete implementations.

This follows the Ports & Adapters (Hexagonal) architecture pattern:
- Ports (here): Pure protocol definitions, no I/O
- Adapters (backend/): Concrete implementations with I/O

References:
    - Cockburn, A. "Hexagonal Architecture" (2005)
    - Evans, E. "Domain-Driven Design" (2003), Chapter 4
"""

from anomalon_kernel.infrastructure.adapters.embedding import EmbeddingProtocol
from anomalon_kernel.infrastructure.adapters.invoker import InvokerProtocol, PhaseConfigProtocol

__all__ = [
    "EmbeddingProtocol",
    "InvokerProtocol",
    "PhaseConfigProtocol",
]
