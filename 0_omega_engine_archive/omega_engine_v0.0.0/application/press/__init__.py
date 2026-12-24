"""
--- yaml
title: press_init
file_name: __init__.py
file_location: ~/anomalon/anomalon_kernel/application/press/
status: Goo
invariance_level: Tier 5
logic_system: Subobject Classifier (Omega)
substrate: Python
---
"""

from .prompts import DIAMOND_PRESS_AGENTS, JESTER_SYSTEM_PROMPT, MONKEY_SYSTEM_PROMPT

__all__ = [
    "DIAMOND_PRESS_AGENTS",
    "JESTER_SYSTEM_PROMPT",
    "MONKEY_SYSTEM_PROMPT",
]
