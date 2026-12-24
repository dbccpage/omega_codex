"""
--- yaml
title: __init__
file_name: __init__.py
file_location: ~/anomalon/anomalon_kernel/agents/content/publishers/
status: Goo
invariance_level: Tier 5
logic_system: Subobject Classifier (Omega)
substrate: Python
---
"""

"""
Content publishers for various platforms.

STORY-027-03: Hugo Publisher Integration
STORY-027-04: WordPress Mirror Sync
"""

from .hugo import HugoPublisher
from .wordpress import WordPressPublisher

__all__ = ["HugoPublisher", "WordPressPublisher"]
