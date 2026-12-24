"""
--- yaml
title: retinue_orchestrator
file_name: orchestrator.py
file_location: ~/anomalon/anomalon_kernel/engines/retinue/
status: Goo
invariance_level: Tier 5
logic_system: Subobject Classifier (Omega)
substrate: Python
---

RETINUE ORCHESTRATOR: THE CORE PIPELINE
=========================================

Runs all characters against each target file in sequence.
Writes per-character markdown files, escalation prompts,
distillation records, and compiles the SAGA novella.

Pipeline per target:
  Hella FILTER -> Monkey EXPAND -> Koroviev TRANSLATE ->
  Jester PRUNE -> Woland JUDGE -> Margarita MAP ->
  Yeshua VERIFY -> Master CRYSTALLIZE -> God SILENCE ->
  Anomalon EMERGENCE

Error handling: if an LLM call fails, the show goes on.
"""

from __future__ import annotations

import asyncio
import uuid
from collections.abc import Callable
from datetime import datetime
from pathlib import Path

import structlog

from .character_invoker import CharacterInvoker
from .distillery import Distillery
from .model_router import TIER_COST_USD
from .scenarios import (
    FULL_CAST,
    CastMember,
    Scenario,
)
from .scene_converter import (
    write_character_file,
    write_saga,
)
from .types import (
    AuditSession,
    AuditTarget,
    CharacterTurn,
    Escalation,
)
from anomalon_kernel.domain.invariants.catkit.core import AsyncKleisli
from anomalon_kernel.domain.primitives.result import Ok, Result

logger = structlog.get_logger(__name__)

# =============================================================================
# OUTPUT PATHS
# =============================================================================

_SAGAS_DIR = Path("anomalon_kernel/.woland/.sagas")


# =============================================================================
# ORCHESTRATOR
# =============================================================================


class RetinueOrchestrator:
    """Runs all characters against each target file in sequence.

    Parameters
    ----------
    invoker:
        Character invoker for LLM calls.
    cast:
        Which characters participate and in what order.
    on_turn:
        Optional callback fired after each turn (for live output).
    distillery:
        Optional distillery for recording turns to corpus.
    """

    def __init__(
        self,
        invoker: CharacterInvoker,
        *,
        cast: tuple[CastMember, ...] | None = None,
        on_turn: Callable[[CharacterTurn], None] | None = None,
        distillery: Distillery | None = None,
    ) -> None:
        self._invoker = invoker
        self._cast = cast or FULL_CAST
        self._on_turn = on_turn
        self._distillery = distillery or Distillery()

    def run_audit(
        self,
        targets: list[AuditTarget],
        *,
        scenario: Scenario | None = None,
    ) -> Result[AuditSession, str]:
        """Execute the full retinue pipeline. Synchronous wrapper.

        Parameters
        ----------
        targets:
            Files to audit.
        scenario:
            Optional scenario to use (overrides cast and provides prologue/epilogue).
        """
        return asyncio.run(self._run_audit_async(targets, scenario=scenario))

    async def _run_audit_async(
        self,
        targets: list[AuditTarget],
        *,
        scenario: Scenario | None = None,
    ) -> Result[AuditSession, str]:
        """Execute the full retinue pipeline asynchronously."""
        session_id = uuid.uuid4().hex[:12]
        started_at = datetime.now().isoformat()
        timestamp = datetime.now().strftime("%Y%m%d_%H%M%S")

        # Determine cast
        cast = tuple(scenario.cast) if scenario else self._cast

        # Create session directory
        session_dir = _SAGAS_DIR / f"retinue_{timestamp}"
        session_dir.mkdir(parents=True, exist_ok=True)
        escalation_dir = session_dir / "escalations"

        all_turns: list[CharacterTurn] = []
        all_escalations: list[Escalation] = []
        total_tokens = 0
        total_cost = 0.0

        for target in targets:
            logger.info(
                "retinue_target_start",
                target=target.file_path,
                session_id=session_id,
            )

            prior_turns: list[CharacterTurn] = []

            for character, tier, phase in cast:
                # Invoke the character
                result = await self._invoker.invoke(
                    character,
                    tier,
                    phase,
                    target,
                    prior_turns,
                )

                if result.is_err:
                    # Create a failure turn — the show goes on
                    turn = CharacterTurn(
                        character=character,
                        tier=tier.value,
                        phase=phase,
                        raw_response=f"{character} is silent -- the gateway refused.",
                        timestamp=datetime.now().isoformat(),
                        target_file=target.file_path,
                        error=result.unwrap_err(),
                    )
                else:
                    turn = result.unwrap()

                # Track costs
                cost = TIER_COST_USD.get(tier, 0.0)
                total_cost += cost
                total_tokens += turn.token_count

                # Write per-character file
                char_path = write_character_file(turn, session_dir)

                # Record to distillery
                context_hash = self._distillery.compute_context_hash(
                    target.content,
                    prior_turns,
                )
                self._distillery.record_turn(
                    turn,
                    context_hash=context_hash,
                    survived=True,  # updated in post-processing
                    raw_response_path=str(char_path),
                    session_id=session_id,
                )

                # Live output callback
                if self._on_turn:
                    self._on_turn(turn)

                prior_turns.append(turn)
                all_turns.append(turn)

                logger.info(
                    "retinue_character_done",
                    character=character,
                    phase=phase,
                    tier=tier.name,
                    tokens=turn.token_count,
                    duration_ms=f"{turn.duration_ms:.0f}",
                    error=turn.error or "",
                )

            # Check for escalations from this target's turns
            escalations = self._check_escalations(
                target,
                prior_turns,
                escalation_dir,
                session_id,
            )
            all_escalations.extend(escalations)

        session = AuditSession(
            session_id=session_id,
            targets=tuple(targets),
            turns=tuple(all_turns),
            escalations=tuple(all_escalations),
            total_tokens=total_tokens,
            total_cost_usd=total_cost,
            started_at=started_at,
            finished_at=datetime.now().isoformat(),
            session_dir=str(session_dir),
        )

        # Write SAGA novella
        prologue = scenario.prologue if scenario else ""
        epilogue = scenario.epilogue if scenario else ""
        saga_path = write_saga(
            session,
            targets,
            session_dir,
            prologue=prologue,
            epilogue=epilogue,
        )
        logger.info("retinue_saga_written", path=str(saga_path))

        # Post-processing: extract hardened lambdas from character turns
        from .lambda_synthesizer import synthesize_lambdas

        try:
            synthesize_lambdas(session)
        except Exception:
            logger.exception("lambda_synthesis_failed")

        return Ok(session)

    def as_kleisli(self) -> AsyncKleisli[list["AuditTarget"], "AuditSession"]:
        """Return an AsyncKleisli arrow wrapping ``_run_audit_async()``.

        Composable with other engine arrows via ``>>``.
        """

        async def _run(targets: list[AuditTarget]) -> Result[AuditSession, str]:
            return await self._run_audit_async(targets)

        return AsyncKleisli(_run, Result)

    # -------------------------------------------------------------------------
    # ESCALATION DETECTION
    # -------------------------------------------------------------------------

    def _check_escalations(
        self,
        target: AuditTarget,
        turns: list[CharacterTurn],
        escalation_dir: Path,
        session_id: str,
    ) -> list[Escalation]:
        """Check for unresolved escalations after all characters have spoken."""
        escalations: list[Escalation] = []

        for turn in turns:
            response_upper = turn.raw_response.upper()

            # Explicit escalation markers
            if "ESCALATE" in response_upper or "BEYOND_RETINUE" in response_upper:
                esc = self._create_escalation(
                    target,
                    turn,
                    turns,
                    escalation_dir,
                    session_id,
                    reason="explicit_escalate",
                )
                escalations.append(esc)
                continue

            # Persistent latch failures (nobody fixed it)
            if turn.latch_results:
                failures = [k for k, v in turn.latch_results.items() if v != "pass"]
                if failures:
                    # Check if a later character addressed it
                    later_turns = turns[turns.index(turn) + 1 :]
                    still_failing = True
                    for lt in later_turns:
                        if lt.latch_results:
                            later_failures = [k for k, v in lt.latch_results.items() if v != "pass"]
                            if not any(f in later_failures for f in failures):
                                still_failing = False
                                break
                    if still_failing and turn.character not in ("god", "anomalon"):
                        esc = self._create_escalation(
                            target,
                            turn,
                            turns,
                            escalation_dir,
                            session_id,
                            reason="latch_failure",
                        )
                        escalations.append(esc)

        return escalations

    def _create_escalation(
        self,
        target: AuditTarget,
        trigger_turn: CharacterTurn,
        all_turns: list[CharacterTurn],
        escalation_dir: Path,
        session_id: str,
        *,
        reason: str,
    ) -> Escalation:
        """Create an escalation prompt file and return the Escalation record."""
        escalation_dir.mkdir(parents=True, exist_ok=True)
        timestamp = datetime.now().strftime("%Y%m%d_%H%M%S")
        file_stem = target.file_path.replace("/", "_").replace("\\", "_").replace(".", "_")
        prompt_filename = f"ESCALATION_{timestamp}_{file_stem}.md"
        prompt_path = escalation_dir / prompt_filename

        # Build escalation prompt
        lines: list[str] = [
            f"# Escalation: {target.file_path}",
            "",
            f"**Session:** {session_id}",
            f"**Originating character:** {trigger_turn.character}",
            f"**Reason:** {reason}",
            f"**Timestamp:** {datetime.now().isoformat()}",
            "",
            "## Target File",
            "",
            "```",
            target.content[:4000],
            "```",
            "",
            "## Retinue Findings",
            "",
        ]

        for turn in all_turns:
            lines.append(f"### {turn.character} ({turn.phase})")
            lines.append(turn.raw_response[:1000])
            if turn.latch_results:
                failures = [k for k, v in turn.latch_results.items() if v != "pass"]
                if failures:
                    lines.append(f"**Latch failures:** {', '.join(failures)}")
            lines.append("")

        lines.extend(
            [
                "## Question for ooutwire",
                "",
                f"The retinue could not resolve this ({reason}). ",
                f"{trigger_turn.character} flagged the issue. ",
                "Please review the findings above and provide guidance.",
            ]
        )

        prompt_path.write_text("\n".join(lines), encoding="utf-8")

        question = f"{trigger_turn.character} flagged {reason} on {target.file_path}"
        context_summary = f"{len(all_turns)} characters analyzed; {reason} unresolved"

        return Escalation(
            target_file=target.file_path,
            question=question,
            context_summary=context_summary,
            prompt_path=str(prompt_path),
            originating_character=trigger_turn.character,
            reason=reason,
        )


__all__ = [
    "RetinueOrchestrator",
]
