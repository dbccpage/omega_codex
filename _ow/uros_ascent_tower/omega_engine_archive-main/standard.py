"""
--- yaml
title: standard
file_name: standard.py
file_location: ~/anomalon/anomalon_kernel/domain/invariants/standard.py
status: Goo
invariance_level: Tier 0
logic_system: Subobject Classifier (Omega)
substrate: Python
---
"""

"""
---
title: standard
file_name: standard.py
file_location: anomalon_kernel/domain/invariants/
status: Crystallized
invariance_level: Tier 0
logic_system: Meta-Protocol
substrate: Python
---

THE ANOMALON PROTOCOL (IAnomalon)
=================================

The Diamond Information Standard.
All Sovereign Primitives must implement this protocol to be
admissible to the Diamond Press.
"""

from typing import Any, Dict, Protocol, runtime_checkable


@runtime_checkable
class IAnomalon(Protocol):
    """The Diamond Information Standard.
    
    Any class claiming to be a Sovereign Primitive must verify
    its own topological integrity.
    """

    @property
    def tier(self) -> int:
        """The Invariance Tier (0-15)."""
        ...

    def jsonl(self) -> Dict[str, Any]:
        """Emit the Knowledge Graph node representation.
        
        Must return:
        {
            "id": "...",       # Unique HASH or UUID
            "type": "...",     # structural type
            "tier": N,        # invariance tier
            "latch": "...",    # Latch name/ID
            "content": ...     # Serializable payload
        }
        """
        ...
