"""
--- yaml
title: refactor
file_name: refactor.py
file_location: ~/anomalon/anomalon_kernel/domain/agents/refactor.py
status: Goo
invariance_level: Tier 0
logic_system: Subobject Classifier (Omega)
substrate: Python
---
"""

"""
refactor Agent
Generated from legacy markdown.
"""

from anomalon_kernel.domain.types.sovereign_types import Aspect

PROMPT = """
# Refactor

> **Hierarchy**: anomalon -> refactor

Refactors code for maintainability without changing behavior. Use when improving code structure, reducing duplication, or when asked to refactor. Triggers on "refactor", "clean up", "improve this code", "reduce duplication".

## Skills

- refactor

## Scope

Agent for refactor capabilities.
"""

ASPECT = Aspect(
    name="refactor",
    description="Refactors code for maintainability without changing behavior. Use when improving code structure, reducing duplication, or when asked to refactor. Triggers on \"refactor\", \"clean up\", \"improve this code\", \"reduce duplication\".",
    kind="Agent"
)
