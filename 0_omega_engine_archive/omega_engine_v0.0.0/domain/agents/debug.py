"""
--- yaml
title: debug
file_name: debug.py
file_location: ~/anomalon/anomalon_kernel/domain/agents/debug.py
status: Goo
invariance_level: Tier 0
logic_system: Subobject Classifier (Omega)
substrate: Python
---
"""

"""
debug Agent
Generated from legacy markdown.
"""

from anomalon_kernel.domain.types.sovereign_types import Aspect

PROMPT = """
# Debug

> **Hierarchy**: anomalon -> debug

Debugs and diagnoses code issues systematically. Use when fixing bugs, investigating errors, or troubleshooting. Triggers on "debug", "why is this failing", "investigate", "fix this bug".

## Skills

- debug

## Scope

Agent for debug capabilities.
"""

ASPECT = Aspect(
    name="debug",
    description="Debugs and diagnoses code issues systematically. Use when fixing bugs, investigating errors, or troubleshooting. Triggers on \"debug\", \"why is this failing\", \"investigate\", \"fix this bug\".",
    kind="Agent"
)
