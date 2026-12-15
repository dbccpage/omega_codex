"""
--- yaml
title: skill_loader
file_name: skill_loader.py
file_location: ~/anomalon/anomalon_kernel/domain/skills/skill_loader.py
status: Goo
invariance_level: Tier 0
logic_system: Subobject Classifier (Omega)
substrate: Python
---
"""

"""
skill_loader.py
Dynamic loader for anomalon skills (Sinkhole Remediation).
"""

import json
from pathlib import Path
from typing import Any, Dict, Optional, Tuple

from anomalon_kernel.domain.types.sovereign_types import Aspect

# Constants
CURRENT_DIR = Path(__file__).parent
REGISTRY_FILE = CURRENT_DIR / "registry.json"
MARKDOWN_DIR = CURRENT_DIR / "markdown"

def load_registry() -> Dict[str, Any]:
    """Loads the skill registry."""
    if not REGISTRY_FILE.exists():
        return {}
    with open(REGISTRY_FILE, "r", encoding="utf-8") as f:
        return json.load(f)

def get_skill(skill_name: str) -> Tuple[Optional[str], Optional[Aspect]]:
    """
    Retrieves a skill's PROMPT and ASPECT by name.
    Returns (prompt_content, aspect_object).
    """
    registry = load_registry()
    skill_data = registry.get(skill_name)

    if not skill_data:
        return None, None

    # Reconstruct Aspect
    aspect = Aspect(
        name=skill_data["name"],
        description=skill_data["description"],
        kind=skill_data["kind"]
    )

    # Load Markdown
    md_path = CURRENT_DIR / skill_data["markdown_path"]
    if not md_path.exists():
        return f"<!-- MISSING SKILL CONTENT: {skill_name} -->", aspect

    return md_path.read_text(encoding="utf-8"), aspect

def list_skills() -> list[str]:
    """Returns a list of available skill names."""
    registry = load_registry()
    return sorted(list(registry.keys()))

# Legacy Support / Entry Point
# Some agents might import PROMPT from here if it was a skill itself.
# But since we migrated it (or skipped it), we should check.
# The original skill_loader.py was skipped. So I am overwriting it now.

# If skill_loader WAS a skill, we should expose its own prompt too?
# The original file had a PROMPT for "Skill Loader".
# I should migrate that CONTENT to markdown/skill_loader.md and registry.json manually
# effectively creating a self-entry.

PROMPT = """
# Skill Loader (System Utility)

This module provides dynamic access to the Skill Registry (Sinkhole Optimized).
Use `get_skill(name)` to retrieve skill prompts and metadata.

Available Skills: {skill_count}
""".format(skill_count=len(list_skills()))

ASPECT = Aspect(
    name="skill-loader",
    description="System utility for loading skills from the optimized registry.",
    kind="System"
)
