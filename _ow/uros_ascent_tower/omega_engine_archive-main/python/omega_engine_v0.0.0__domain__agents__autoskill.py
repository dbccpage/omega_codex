"""
--- yaml
title: autoskill
file_name: autoskill.py
file_location: ~/anomalon/anomalon_kernel/domain/agents/autoskill.py
status: Goo
invariance_level: Tier 0
logic_system: Subobject Classifier (Omega)
substrate: Python
---
"""

"""
autoskill Agent
Generated from legacy markdown.
"""

from anomalon_kernel.domain.types.sovereign_types import Aspect

PROMPT = """
# Autoskill

> **Hierarchy**: anomalon -> autoskill

Analyze coding sessions to detect corrections and preferences, then propose targeted improvements to Skills used in the session. Use when asked to "learn from this session", "update skills", or "remember this pattern".

## Skills

- autoskill

## Scope

Agent for autoskill capabilities.
"""

ASPECT = Aspect(
    name="autoskill",
    description="Analyze coding sessions to detect corrections and preferences, then propose targeted improvements to Skills used in the session. Use when asked to \"learn from this session\", \"update skills\", or \"remember this pattern\".",
    kind="Agent"
)
