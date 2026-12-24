"""
--- yaml
title: Prompt Primitive
status: Crystal
invariance_level: Tier 1 (Invariant)
---

A Value Object representing an LLM Prompt.
Enforces structure: System, User, Context, Constraints.
"""

from dataclasses import dataclass, field
from typing import List, Optional


@dataclass(frozen=True)
class PromptContext:
    """Contextual information for the prompt."""
    file_path: str
    code_block: str
    related_files: List[str] = field(default_factory=list)

@dataclass(frozen=True)
class Prompt:
    """
    Immutable representation of an atomic request to an Intelligence.
    """
    instruction: str
    context: Optional[PromptContext] = None
    system_directive: str = "You are a Sovereign Code Intelligence."

    def render(self) -> str:
        """Render the prompt to a string format suitable for the LLM."""
        # Basic rendering - can be specialized for ChatML / Alpaca etc.
        parts = []
        if self.system_directive:
            parts.append(f"System: {self.system_directive}")

        parts.append(f"User: {self.instruction}")

        if self.context:
            parts.append(f"\nContext ({self.context.file_path}):")
            parts.append(f"```python\n{self.context.code_block}\n```")

        return "\n\n".join(parts)
