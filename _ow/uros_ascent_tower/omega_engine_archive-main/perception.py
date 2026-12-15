"""
--- yaml
title: perception
file_name: perception.py
file_location: ~/anomalon/anomalon_kernel/domain/ports/perception.py
status: Goo
invariance_level: Tier 0
logic_system: Subobject Classifier (Omega)
substrate: Python
---
"""

from typing import Protocol, runtime_checkable, Tuple, Any
from anomalon_kernel.domain.types.geometry import PromptGeometry
from anomalon_kernel.domain.types.verdict import OmegaVerdict

@runtime_checkable
class PerceptionPort(Protocol):
    """
    The Abstract Perception Interface (Λ171).
    Decouples the 'Observer' (MetaLoop) from the 'Eye' (SovereignBridge).
    """
    
    def perceive(self, text: str) -> PromptGeometry:
        """
        Maps raw text to a point in Hilbert Space (Entropy, Coherence, Cost).
        """
        ...

    def judge(self, prompt: str, root_path: str = ".") -> Tuple[OmegaVerdict, Any]:
        """
        Determines the Truth Value (Diamond/Coal) of a prompt.
        Returns (Verdict, Geometry).
        """
        ...
