"""
--- yaml
title: retinue_lambda_synthesizer
file_name: lambda_synthesizer.py
file_location: ~/anomalon/anomalon_kernel/application/services/retinue/
status: Goo
invariance_level: Tier 5
logic_system: Subobject Classifier (Omega)
substrate: Python
---

RETINUE LAMBDA SYNTHESIZER
============================

Extracts Python code blocks from Retinue character turns and feeds
them through the hardened lambda production path (LambdaCurator).

Pipeline:
  CharacterTurn.raw_response -> extract_code_blocks -> write to hardened_lambdas/
  -> LambdaCurator.evaluate -> survive (register+promote) | compost
"""

from __future__ import annotations

import ast
import hashlib
import re
from dataclasses import dataclass

import structlog

from .types import AuditSession

logger = structlog.get_logger(__name__)

# Phases that produce code worth extracting.
_CODE_PHASES = frozenset({"EXPAND", "CRYSTALLIZE"})

# Minimum lines for a code block to be worth curating.
_MIN_LINES = 15

_CODE_BLOCK_RE = re.compile(
    r"```(?:python|py)\s*\n(.*?)```",
    re.DOTALL | re.IGNORECASE,
)


@dataclass(frozen=True, slots=True)
class SynthesisResult:
    """Outcome of writing and curating one extracted code block."""

    file_path: str
    survives: bool
    sbe_score: float
    domain: str
    reasons: tuple[str, ...]


def extract_code_blocks(raw_response: str) -> list[str]:
    """Parse markdown fenced Python code blocks from an LLM response."""
    return [m.group(1).strip() for m in _CODE_BLOCK_RE.finditer(raw_response)]


def _is_valid_python(source: str) -> bool:
    """Return True if source parses as valid Python."""
    try:
        ast.parse(source)
    except SyntaxError:
        return False
    return True


def _build_header(
    character: str,
    phase: str,
    slug: str,
    filename: str,
    session_id: str,
    target_file: str,
) -> str:
    """Build a sovereign YAML header for the synthesized lambda."""
    return (
        '"""\n'
        "--- yaml\n"
        f"title: retinue_{character}_{slug}\n"
        f"file_name: {filename}\n"
        "file_location: ~/anomalon/anomalon_kernel/application/engines/hardened_lambdas/\n"
        "status: Goo\n"
        "invariance_level: Tier 5\n"
        "logic_system: Retinue Synthesis\n"
        "substrate: Python\n"
        "---\n"
        "\n"
        f"Synthesized by {character} ({phase}) during Retinue session {session_id}.\n"
        f"Target: {target_file}\n"
        '"""\n\n'
    )


def _make_filename(character: str, target_file: str, source: str) -> str:
    """Generate a deterministic filename from character, target, and content."""
    slug = (
        target_file.replace("/", "_")
        .replace("\\", "_")
        .replace(".", "_")[:30]
    )
    digest = hashlib.sha256(source.encode()).hexdigest()[:8]
    return f"retinue_{character}_{slug}_{digest}.py"


def synthesize_lambdas(session: AuditSession) -> list[SynthesisResult]:
    """Extract code from character turns, write to hardened_lambdas/, curate.

    Only processes turns from code-producing phases (EXPAND, CRYSTALLIZE).
    Blocks smaller than ``_MIN_LINES`` or with syntax errors are skipped.

    Returns a list of ``SynthesisResult`` indicating the curator verdict
    for each extracted block.
    """
    # Lazy imports to avoid circular deps and heavy startup cost.
    from anomalon_kernel.application.services.lambda_curator import (
        HARDENED_DIR,
        LambdaCurator,
    )

    results: list[SynthesisResult] = []

    # Filter to code-producing turns.
    code_turns = [t for t in session.turns if t.phase in _CODE_PHASES]
    if not code_turns:
        logger.debug(
            "retinue_synth_no_code_turns",
            session_id=session.session_id,
            total_turns=len(session.turns),
        )
        return results

    HARDENED_DIR.mkdir(parents=True, exist_ok=True)
    curator = LambdaCurator()

    for turn in code_turns:
        blocks = extract_code_blocks(turn.raw_response)
        if not blocks:
            continue

        for source in blocks:
            # Skip trivially small blocks.
            if len(source.splitlines()) < _MIN_LINES:
                continue

            # Skip unparseable Python.
            if not _is_valid_python(source):
                logger.debug(
                    "retinue_synth_skip_invalid",
                    character=turn.character,
                    phase=turn.phase,
                    target=turn.target_file,
                )
                continue

            filename = _make_filename(turn.character, turn.target_file, source)
            file_path = HARDENED_DIR / filename

            # Build header + source.
            header = _build_header(
                character=turn.character,
                phase=turn.phase,
                slug=filename.removesuffix(".py"),
                filename=filename,
                session_id=session.session_id,
                target_file=turn.target_file,
            )
            try:
                file_path.write_text(header + source, encoding="utf-8")

                # Curate.
                verdict = curator.evaluate(file_path)

                if verdict.survives:
                    curator._register(verdict)
                    curator._promote(file_path, verdict)
                    logger.info(
                        "retinue_synth_survive",
                        file=filename,
                        sbe=verdict.sbe_score,
                        domain=verdict.domain,
                    )
                else:
                    curator._compost(file_path, verdict)
                    logger.info(
                        "retinue_synth_compost",
                        file=filename,
                        reasons=verdict.reasons,
                    )

                results.append(
                    SynthesisResult(
                        file_path=str(file_path),
                        survives=verdict.survives,
                        sbe_score=verdict.sbe_score,
                        domain=verdict.domain,
                        reasons=tuple(verdict.reasons),
                    )
                )
            except Exception as exc:  # noqa: BLE001
                logger.error(
                    "retinue_synth_error",
                    file=filename,
                    character=turn.character,
                    phase=turn.phase,
                    target=turn.target_file,
                    session_id=session.session_id,
                    error=str(exc),
                    exc_info=True,
                )
    if results:
        survived = sum(1 for r in results if r.survives)
        logger.info(
            "retinue_synth_summary",
            total=len(results),
            survived=survived,
            composted=len(results) - survived,
            session_id=session.session_id,
        )

    return results


__all__ = [
    "SynthesisResult",
    "extract_code_blocks",
    "synthesize_lambdas",
]
