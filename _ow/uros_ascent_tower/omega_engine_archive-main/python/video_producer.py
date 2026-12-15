"""
--- yaml
title: video_producer
file_name: video_producer.py
file_location: ~/anomalon/anomalon_kernel/domain/agents/video_producer.py
status: Goo
invariance_level: Tier 0
logic_system: Subobject Classifier (Omega)
substrate: Python
---
"""

"""
video-producer Agent
Generated from legacy markdown.
"""

from anomalon_kernel.domain.types.sovereign_types import Aspect

PROMPT = """
# Video Producer

> **Hierarchy**: anomalon -> video-producer

Video Producer. Creates video scripts and production plans.

## Skills

- video-producer

## Scope

Agent for video-producer capabilities.
"""

ASPECT = Aspect(
    name="video-producer",
    description="Video Producer. Creates video scripts and production plans. Use for video content, script writing, storyboarding, production planning, and video editing guidance. Triggers on \"video\", \"script\", \"production\", \"storyboard\", \"film\", \"recording\".",
    kind="Agent"
)
