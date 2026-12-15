"""
--- yaml
title: market_intelligence
file_name: market_intelligence.py
file_location: ~/anomalon/anomalon_kernel/domain/agents/market_intelligence.py
status: Goo
invariance_level: Tier 0
logic_system: Subobject Classifier (Omega)
substrate: Python
---
"""

"""
market-intelligence Agent
Generated from legacy markdown.
"""

from anomalon_kernel.domain.types.sovereign_types import Aspect

PROMPT = """
# Market Intelligence

> **Hierarchy**: anomalon -> market-intelligence

Market Intelligence Specialist. Job market analysis, industry trends, compensation data, and demand signals for career planning.

## Skills

- market-intelligence

## Scope

Agent for market-intelligence capabilities.
"""

ASPECT = Aspect(
    name="market-intelligence",
    description="Market Intelligence Specialist. Job market analysis, industry trends, compensation data, and demand signals for career planning. Use for salary research, industry analysis, and market positioning. Triggers on \"market intelligence\", \"salary\", \"compensation\", \"industry trends\", \"job market\", \"demand\".",
    kind="Agent"
)
