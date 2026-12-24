"""
Cognitive Warfare Integration Module.

Provides access to the cognitive_warfare database containing:
- Detection signals for scam/manipulation identification
- Cognitive biases with exploitation/defense ratings
- Exploit patterns with H/F/D drive weights (Hunger/Fear/Desire)
- Signal-to-component mappings for claim scoring
"""

from anomalon_kernel.application.services.cognitive_warfare.models import Bias, DetectionSignal, Exploit
from anomalon_kernel.application.services.cognitive_warfare.service import CognitiveWarfareService

__all__ = [
    "CognitiveWarfareService",
    "DetectionSignal",
    "Bias",
    "Exploit",
]
