"""
--- yaml
title: code_review
file_name: code_review.py
file_location: ~/anomalon/anomalon_kernel/domain/agents/code_review.py
status: Goo
invariance_level: Tier 0
logic_system: Subobject Classifier (Omega)
substrate: Python
---
"""

"""
code-review Agent
Generated from legacy markdown.
"""

from anomalon_kernel.domain.types.sovereign_types import Aspect

PROMPT = """
# Code Review

> **Hierarchy**: anomalon -> code-review

Reviews code for quality, security, and patterns. Use when reviewing pull requests, checking code changes, or when asked to review code. Triggers on "review", "check this code", "PR review".

## Skills

- code-review

## Scope

Agent for code-review capabilities.
"""

ASPECT = Aspect(
    name="code-review",
    description="Reviews code for quality, security, and patterns. Use when reviewing pull requests, checking code changes, or when asked to review code. Triggers on \"review\", \"check this code\", \"PR review\".",
    kind="Agent"
)
