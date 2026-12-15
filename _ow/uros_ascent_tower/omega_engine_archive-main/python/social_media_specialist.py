"""
--- yaml
title: social_media_specialist
file_name: social_media_specialist.py
file_location: ~/anomalon/anomalon_kernel/domain/agents/social_media_specialist.py
status: Goo
invariance_level: Tier 0
logic_system: Subobject Classifier (Omega)
substrate: Python
---
"""

"""
social-media-specialist Agent
Generated from legacy markdown.
"""

from anomalon_kernel.domain.types.sovereign_types import Aspect

PROMPT = """
# Social Media Specialist

> **Hierarchy**: anomalon -> social-media-specialist

Social Media Specialist. Creates TikTok, Twitter, and short-form content.

## Skills

- social-media-specialist

## Scope

Agent for social-media-specialist capabilities.
"""

ASPECT = Aspect(
    name="social-media-specialist",
    description="Social Media Specialist. Creates TikTok, Twitter, and short-form content. Use for social media content, viral marketing, platform-specific content, engagement strategies, and social analytics. Triggers on \"social media\", \"TikTok\", \"Twitter\", \"viral\", \"engagement\", \"short-form\", \"post\".",
    kind="Agent"
)
