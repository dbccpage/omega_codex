"""
--- yaml
title: retinue_character_invoker
file_name: character_invoker.py
file_location: ~/anomalon/anomalon_kernel/engines/retinue/
status: Goo
invariance_level: Tier 5
logic_system: Functor / Lambda Calculus
substrate: Python
---

CHARACTER INVOKER: PROMPT CONSTRUCTION + LLM ROUTING
=====================================================

Loads character system prompts, builds context (system prompt +
code content + prior turns transcript), calls ModelRouter, parses
structured JSON output, and runs latch validation.
"""

from __future__ import annotations

import json
import re
import time
from datetime import datetime
from typing import Any

import structlog

from .model_router import ModelRouter
from .types import AuditTarget, CharacterTurn
from anomalon_kernel.domain.invariants.cosmology import CosmicTier
from anomalon_kernel.domain.primitives.result import Ok, Result

logger = structlog.get_logger(__name__)

# =============================================================================
# PROMPT LOADER — reads from wolands_retinue.py exports
# =============================================================================

# Lazy-loaded prompt map
_PROMPT_CACHE: dict[str, str] = {}


def _load_prompts() -> dict[str, str]:
    """Load all character system prompts from wolands_retinue.py."""
    if _PROMPT_CACHE:
        return _PROMPT_CACHE
    try:
        from anomalon_kernel._prompts.wolands_retinue import (  # type: ignore[import-untyped]
            ANOMALON_SYSTEM_PROMPT,
            GOD_SYSTEM_PROMPT,
            HELLA_SYSTEM_PROMPT,
            JESTER_SYSTEM_PROMPT,
            KOROVIEV_SYSTEM_PROMPT,
            MARGARITA_SYSTEM_PROMPT,
            MASTER_SYSTEM_PROMPT,
            MONKEY_SYSTEM_PROMPT,
            WOLAND_SYSTEM_PROMPT,
            YESHUA_SYSTEM_PROMPT,
        )

        _PROMPT_CACHE.update(
            {
                "hella": HELLA_SYSTEM_PROMPT,
                "monkey": MONKEY_SYSTEM_PROMPT,
                "koroviev": KOROVIEV_SYSTEM_PROMPT,
                "jester": JESTER_SYSTEM_PROMPT,
                "woland": WOLAND_SYSTEM_PROMPT,
                "margarita": MARGARITA_SYSTEM_PROMPT,
                "yeshua": YESHUA_SYSTEM_PROMPT,
                "master": MASTER_SYSTEM_PROMPT,
                "god": GOD_SYSTEM_PROMPT,
                "anomalon": ANOMALON_SYSTEM_PROMPT,
            }
        )
    except ImportError:
        # Fall back to direct file loading
        from pathlib import Path

        prompts_dir = Path(__file__).resolve().parents[2] / ".prompts"
        for name in (
            "hella",
            "monkey",
            "koroviev",
            "jester",
            "woland",
            "margarita",
            "yeshua",
            "master",
            "god",
            "anomalon",
        ):
            md_path = prompts_dir / f"{name}.md"
            if md_path.exists():
                _PROMPT_CACHE[name] = md_path.read_text(encoding="utf-8")
            else:
                _PROMPT_CACHE[name] = f"# {name.title()}\nYou are {name}."
    return _PROMPT_CACHE


def get_system_prompt(character: str) -> str:
    """Get the system prompt for a character."""
    prompts = _load_prompts()
    return prompts.get(character.lower(), f"You are {character}.")


# =============================================================================
# JSON EXTRACTION
# =============================================================================


def _extract_json(text: str) -> dict[str, Any] | None:
    """Try to extract a JSON object from LLM response text.

    Handles markdown code blocks and raw JSON.
    """
    # Try markdown code block first
    match = re.search(r"```(?:json)?\s*\n(.*?)\n```", text, re.DOTALL)
    if match:
        try:
            return json.loads(match.group(1))
        except json.JSONDecodeError:
            pass
    # Try raw JSON
    for start_char in ("{", "["):
        idx = text.find(start_char)
        if idx >= 0:
            try:
                return json.loads(text[idx:])
            except json.JSONDecodeError:
                pass
    return None


# =============================================================================
# LATCH VALIDATION
# =============================================================================


def _run_latches(character: str, structured: dict[str, Any] | None) -> dict[str, str] | None:
    """Run latch validation for applicable characters.

    Returns None if character has no latches or structured output is None.
    """
    if structured is None:
        return None

    if character == "monkey":
        try:
            from anomalon_kernel.domain.invariants.bedrock import GenesisLedger
            from anomalon_kernel.domain.invariants.latches.monkey_latches import run_monkey_suite

            ledger = GenesisLedger()
            return run_monkey_suite(structured, ledger)
        except Exception as e:
            logger.warning("monkey_latch_error", error=str(e))
            return {"MONKEY_LATCH_ERROR": str(e)}

    if character == "jester":
        try:
            from anomalon_kernel.domain.invariants.bedrock import GenesisLedger
            from anomalon_kernel.domain.invariants.latches.jester_latches import run_jester_suite

            ledger = GenesisLedger()
            return run_jester_suite(structured, ledger)
        except Exception as e:
            logger.warning("jester_latch_error", error=str(e))
            return {"JESTER_LATCH_ERROR": str(e)}

    return None


# =============================================================================
# CHARACTER INVOKER
# =============================================================================


class CharacterInvoker:
    """Invokes a single character against a target file.

    Builds context, routes to ModelRouter, parses output, runs latches.
    """

    def __init__(self, router: ModelRouter, *, prompt: str | None = None) -> None:
        self._router = router
        self._prompt = prompt

    async def invoke(
        self,
        character: str,
        tier: CosmicTier,
        phase: str,
        target: AuditTarget,
        prior_turns: list[CharacterTurn],
    ) -> Result[CharacterTurn, str]:
        """Invoke a character and return their turn.

        Parameters
        ----------
        character:
            Character name.
        tier:
            CosmicTier for routing.
        phase:
            Pipeline phase (FILTER, EXPAND, PRUNE, etc.).
        target:
            The file being audited.
        prior_turns:
            All prior turns for context building.
        """
        system_prompt = get_system_prompt(character)

        # Build user message with code content + prior turns
        user_message = self._build_user_message(target, phase, prior_turns)

        start_ms = time.monotonic() * 1000

        # Special cases: God (silence) and Anomalon (local)
        if tier == CosmicTier.GOD:
            return Ok(
                CharacterTurn(
                    character=character,
                    tier=tier.value,
                    phase=phase,
                    raw_response="The silence that governs all.",
                    timestamp=datetime.now().isoformat(),
                    target_file=target.file_path,
                )
            )

        if tier == CosmicTier.ANOMALON:
            summary = self._build_emergence_summary(target, prior_turns)
            return Ok(
                CharacterTurn(
                    character=character,
                    tier=tier.value,
                    phase=phase,
                    raw_response=summary,
                    timestamp=datetime.now().isoformat(),
                    target_file=target.file_path,
                )
            )

        # LLM call
        result = await self._router.invoke(
            tier,
            system_prompt,
            user_message,
        )

        end_ms = time.monotonic() * 1000
        duration = end_ms - start_ms

        if result.is_err:
            error_msg = result.unwrap_err()
            logger.warning(
                "character_invoke_failed",
                character=character,
                tier=tier.name,
                error=error_msg,
            )
            return Ok(
                CharacterTurn(
                    character=character,
                    tier=tier.value,
                    phase=phase,
                    raw_response=f"{character} is silent -- the gateway refused. Error: {error_msg}",
                    duration_ms=duration,
                    timestamp=datetime.now().isoformat(),
                    target_file=target.file_path,
                    error=error_msg,
                )
            )

        raw_response = result.unwrap()
        token_estimate = len(raw_response) // 4  # rough estimate

        # Parse structured output
        structured = _extract_json(raw_response)

        # Run latches
        latch_results = _run_latches(character, structured)

        return Ok(
            CharacterTurn(
                character=character,
                tier=tier.value,
                phase=phase,
                raw_response=raw_response,
                structured_output=structured,
                latch_results=latch_results,
                token_count=token_estimate,
                duration_ms=duration,
                timestamp=datetime.now().isoformat(),
                target_file=target.file_path,
            )
        )

    # -------------------------------------------------------------------------
    # CONTEXT BUILDING
    # -------------------------------------------------------------------------

    def _build_user_message(
        self,
        target: AuditTarget,
        phase: str,
        prior_turns: list[CharacterTurn],
    ) -> str:
        """Build the user message with code content and prior turns."""
        parts: list[str] = []

        # Include the user's prompt/directive if provided
        if self._prompt:
            parts.extend(
                [
                    "## Directive",
                    "",
                    self._prompt,
                    "",
                ]
            )

        parts.extend(
            [
                f"## Target File: {target.file_path}",
                f"## Phase: {phase}",
                "",
                "### Code Content",
                "```",
                target.content[:8000],  # truncate large files
                "```",
            ]
        )

        if prior_turns:
            parts.append("")
            parts.append("### Prior Analysis (conversation so far)")
            for turn in prior_turns:
                parts.append(f"\n**{turn.character}** ({turn.phase}):")
                # Include truncated response to keep context manageable
                response_preview = turn.raw_response[:2000]
                parts.append(response_preview)
                if turn.latch_results:
                    latch_summary = ", ".join(f"{k}={v}" for k, v in turn.latch_results.items())
                    parts.append(f"Latch results: {latch_summary}")

        parts.append("")
        parts.append(f"Now perform your {phase} analysis.")

        return "\n".join(parts)

    def _build_emergence_summary(
        self,
        target: AuditTarget,
        prior_turns: list[CharacterTurn],
    ) -> str:
        """Build Anomalon's emergence summary from all prior turns."""
        parts: list[str] = [
            f"# Emergence Summary: {target.file_path}",
            "",
            f"Total characters heard: {len(prior_turns)}",
            "",
        ]

        # Collect findings
        escalations: list[str] = []
        latch_failures: list[str] = []
        errors: list[str] = []

        for turn in prior_turns:
            parts.append(f"## {turn.character} ({turn.phase})")
            if turn.error:
                errors.append(f"{turn.character}: {turn.error}")
                parts.append(f"  ERROR: {turn.error}")
            else:
                parts.append(f"  Tokens: {turn.token_count}, Duration: {turn.duration_ms:.0f}ms")
            if turn.latch_results:
                failures = [k for k, v in turn.latch_results.items() if v != "pass"]
                if failures:
                    latch_failures.extend(f"{turn.character}.{f}" for f in failures)
                    parts.append(f"  Latch failures: {', '.join(failures)}")
            # Check for escalation markers in response
            if "ESCALATE" in turn.raw_response.upper() or "BEYOND_RETINUE" in turn.raw_response.upper():
                escalations.append(turn.character)
                parts.append("  ** ESCALATION REQUESTED **")

        parts.append("")
        parts.append("## Session Summary")
        parts.append(f"- Errors: {len(errors)}")
        parts.append(f"- Latch failures: {len(latch_failures)}")
        parts.append(f"- Escalations requested: {len(escalations)}")

        if latch_failures:
            parts.append(f"- Failed latches: {', '.join(latch_failures)}")
        if escalations:
            parts.append(f"- Escalating characters: {', '.join(escalations)}")

        return "\n".join(parts)


__all__ = [
    "CharacterInvoker",
    "get_system_prompt",
]
