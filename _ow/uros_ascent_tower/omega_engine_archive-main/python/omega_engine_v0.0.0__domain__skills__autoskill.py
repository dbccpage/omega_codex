"""
--- yaml
title: autoskill
file_name: autoskill.py
file_location: ~/anomalon/anomalon_kernel/domain/skills/autoskill.py
status: Goo
invariance_level: Tier 0
logic_system: Subobject Classifier (Omega)
substrate: Python
---
"""

"""
autoskill Agent
Refactored into Sub-Skills (Composite Pattern).
"""

from pathlib import Path

from anomalon_kernel.domain.types.sovereign_types import Aspect

# Define component order
COMPONENTS = [
    "_header.md",
    "entry_points.md",
    "signals.md",
    "proposals.md",
    "git_ops.md",
    "output_format.md"
]

def load_prompt() -> str:
    """Loads and concatenates sub-skill markdown files."""
    current_dir = Path(__file__).parent / "autoskill"
    prompt_parts = []

    for component in COMPONENTS:
        file_path = current_dir / component
        if file_path.exists():
            prompt_parts.append(file_path.read_text(encoding="utf-8"))
        else:
            prompt_parts.append(f"<!-- MISSING COMPONENT: {component} -->")

    return "\n\n".join(prompt_parts)

PROMPT = load_prompt()

ASPECT = Aspect(
    name="autoskill",
    description="Analyze coding sessions to detect corrections and preferences, then propose targeted improvements to Skills used in the session. Use when asked to \"learn from this session\", \"update skills\", or \"remember this pattern\".",
    kind="CompositeSkill"
)
