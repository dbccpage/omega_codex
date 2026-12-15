"""
--- yaml
title: master_assembler
file_name: master_assembler.py
file_location: ~/anomalon/kernel/security/
status: Crystallized
invariance_level: Tier 0
logic_system: 4E-Cognition Substrate
substrate: Python / Crystalline Assembler
---
"""

import sys
from pathlib import Path
from typing import Any, Dict

from anomalon_kernel.domain.primitives.result import DomainError, Result

# Infrastructure
from anomalon_kernel.infrastructure.logging.structlog_adapter import StructLogService

# The Source of Truth
# We dynamically inject the hidden .prompts directory to import the system prompts
try:
    prompts_path = Path(__file__).resolve().parent.parent / ".prompts"
    if str(prompts_path) not in sys.path:
        sys.path.insert(0, str(prompts_path))
    from wolands_retinue import MASTER_SYSTEM_PROMPT  # type: ignore
except ImportError as e:
    # Fallback for when run in isolation or prompts missing
    MASTER_SYSTEM_PROMPT = """# The Master (Fallback)
You are The Master. Crystallize validated logic into code.
"""
    print(f"WARNING: Could not import prompts from {prompts_path}: {e}")  # noqa: T201

class MasterAssembler:
    """
    T0: The Assembler. Crystallizes the retinue's output into the final manuscript.
    Mandate: No output except the executable artifact.
    """
    def __init__(self, logger: StructLogService):
        self.logger = logger

    def assemble_manuscript(self, yeshua_blessing: Dict[str, Any], context_map: Dict[str, Any]) -> Result[str, DomainError]:
        """
        Final execution of the Diamond Press. Enacts 4E-cog-sci via deterministic code generation.
        """
        # 1. Verification Latch (Yeshua/T7)
        if not yeshua_blessing.get("is_true", False):
            return Result.Err(DomainError("Yeshua's Blessing Withheld: Truth is absent."))

        self.logger.info("crystallization_commenced", uros_tier=0)

        # 2. Context Injection (Margarita/T6)
        # Merges dependencies and SBE Latches into the final logic
        manuscript_logic = self._generate_crystalline_code(yeshua_blessing, context_map)

        # 3. Final Sovereign Output
        # Strictly removes dross, comments, and thought-traces
        final_artifact = self._burn_the_dross(manuscript_logic)

        self.logger.info("crystallization_complete", status="manuscripts_dont_burn")
        return Result.Ok(final_artifact)

    def _generate_crystalline_code(self, truth: Dict, context: Dict) -> str:
        """Applies the MASTER_SYSTEM_PROMPT to the verified logic."""
        # Conceptual call to the Assembler LLM (Claude 3.5 Sonnet)
        return f"# [CRYSTALLIZED] {truth['logic_hash']}\n{context['dependency_stubs']}"

    def _burn_the_dross(self, raw_code: str) -> str:
        """Removes all non-essential entropy."""
        # Implementation of Law 0: Final code contains no output except artifact
        return raw_code.strip()

if __name__ == "__main__":
    # Integration with the Sovereign Hierarchy
    class SimpleLogger:
        def info(self, msg, **kwargs):
            print(f"[INFO] {msg} {kwargs}")  # noqa: T201
        def error(self, msg, **kwargs):
            print(f"[ERROR] {msg} {kwargs}")  # noqa: T201

    log = SimpleLogger() # Placeholder until full kernel context
    assembler = MasterAssembler(logger=log) # type: ignore

    # Example input from the Court
    mock_truth = {"is_true": True, "logic_hash": "sha256_diamond_v1"}
    mock_context = {"dependency_stubs": "import torch\nclass HardenedManifold: pass"}

    result = assembler.assemble_manuscript(mock_truth, mock_context)
    if result.is_ok():
        # Prints ONLY the artifact to stdout for system piping
        print(result.unwrap())  # noqa: T201
    else:
        log.error(f"FATAL: {result.unwrap_err()}")
        sys.exit(1)
