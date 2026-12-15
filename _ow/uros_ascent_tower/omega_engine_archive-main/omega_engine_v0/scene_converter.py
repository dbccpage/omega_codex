"""
--- yaml
title: retinue_scene_converter
file_name: scene_converter.py
file_location: ~/anomalon/anomalon_kernel/engines/retinue/
status: Goo
invariance_level: Tier 5
logic_system: Functor (Lift)
substrate: Python
---

SCENE CONVERTER: TURN -> DIALOGUESCENE -> PER-CHARACTER .MD FILES
==================================================================

Bridges CharacterTurn data to the existing DialogueScene / NovellaWriter
pipeline. Writes per-character markdown files and compiles the SAGA.
"""

from __future__ import annotations

import json
from datetime import datetime
from pathlib import Path
from typing import Any

from .types import AuditSession, AuditTarget, CharacterTurn
from anomalon_kernel.domain.invariants.cosmology import CosmicTier
from anomalon_kernel.frontend.ui.dialogue_generator import DialogueLine, DialogueScene
from anomalon_kernel.frontend.ui.novella_writer import NovellaWriter
from anomalon_kernel.frontend.ui.voice_mesh import VOICE_MESH

# Character -> tier mapping for scene conversion
_CHARACTER_TIERS: dict[str, CosmicTier] = {
    "master": CosmicTier.THE_PIT,
    "hella": CosmicTier.HELLA,
    "monkey": CosmicTier.BEHEMOTH,
    "koroviev": CosmicTier.KOROVIEV,
    "jester": CosmicTier.AZAZELLO,
    "woland": CosmicTier.WOLAND,
    "margarita": CosmicTier.MARGARITA,
    "yeshua": CosmicTier.YESHUA,
    "god": CosmicTier.GOD,
    "anomalon": CosmicTier.ANOMALON,
}

# Phase ordering for per-character file naming
_PHASE_ORDER: dict[str, str] = {
    "FILTER": "01",
    "EXPAND": "02",
    "TRANSLATE": "03",
    "PRUNE": "04",
    "JUDGE": "05",
    "MAP": "06",
    "VERIFY": "07",
    "COMPRESS": "07",
    "CRYSTALLIZE": "08",
    "SILENCE": "08_god",
    "EMERGENCE": "09",
}


def _stage_direction(character: str, phase: str) -> str:
    """Generate a stage direction from the voice mesh."""
    tier = _CHARACTER_TIERS.get(character.lower())
    if tier is None:
        return ""
    voice = VOICE_MESH.get(tier)
    if voice is None:
        return ""
    tone = voice.tone_register

    directions: dict[str, dict[str, str]] = {
        "hella": {
            "FILTER": "Hella's eyes flash red as she scans the incoming code.",
        },
        "monkey": {
            "EXPAND": "The cat produces a magnifying glass, grinning wildly.",
        },
        "koroviev": {
            "TRANSLATE": "Koroviev adjusts his pince-nez, translating chaos into structure.",
        },
        "jester": {
            "PRUNE": "Azazello draws his blade. The pruning begins.",
        },
        "woland": {
            "JUDGE": "Woland surveys from his throne, monocle glinting in moonlight.",
        },
        "margarita": {
            "MAP": "Margarita rises above the codebase, mapping every hidden path.",
        },
        "yeshua": {
            "VERIFY": "A calm voice speaks from above, weighing truth against falsehood.",
            "COMPRESS": "A calm voice speaks, compressing truth to its essence.",
        },
        "master": {
            "CRYSTALLIZE": "The Master opens his notebook. The final crystallization begins.",
        },
        "god": {
            "SILENCE": "Silence. The kind that created everything.",
        },
        "anomalon": {
            "EMERGENCE": "The emergence layer stirs. Patterns converge.",
        },
    }

    char_dirs = directions.get(character.lower(), {})
    return char_dirs.get(phase, f"*{tone}*")


def turn_to_scene(turn: CharacterTurn, target: AuditTarget) -> DialogueScene:
    """Convert a CharacterTurn into a DialogueScene.

    Parameters
    ----------
    turn:
        The character's contribution.
    target:
        The file being audited (for scene title).
    """
    tier = _CHARACTER_TIERS.get(turn.character.lower(), CosmicTier.THE_PIT)
    stage_dir = _stage_direction(turn.character, turn.phase)

    lines: list[DialogueLine] = [
        DialogueLine(
            speaker=turn.character.title(),
            tier=tier,
            text=turn.raw_response[:2000] if turn.raw_response else "(silence)",
            stage_direction=stage_dir,
        ),
    ]

    # Add latch results as secondary dialogue
    if turn.latch_results:
        failures = [k for k, v in turn.latch_results.items() if v != "pass"]
        passes = [k for k, v in turn.latch_results.items() if v == "pass"]
        if failures:
            lines.append(
                DialogueLine(
                    speaker="Narrator",
                    tier=tier,
                    text=f"Latch failures: {', '.join(failures)}",
                    stage_direction="The latches groan under the weight of violations.",
                )
            )
        if passes:
            lines.append(
                DialogueLine(
                    speaker="Narrator",
                    tier=tier,
                    text=f"Latches passed: {', '.join(passes)}",
                    stage_direction="",
                )
            )

    file_short = target.file_path.split("/")[-1] if "/" in target.file_path else target.file_path

    return DialogueScene(
        title=f"{turn.character.title()} — {turn.phase}: {file_short}",
        lines=tuple(lines),
        kernel_event=f"retinue_{turn.phase.lower()}",
        timestamp=turn.timestamp,
    )


def write_character_file(turn: CharacterTurn, session_dir: Path) -> Path:
    """Write a per-character markdown file.

    Returns the path to the written file.
    Compliant with markdown_file_standards.md (Tier 0).
    """
    order = _PHASE_ORDER.get(turn.phase, "99")
    filename = f"{order}_{turn.character}_{turn.phase}.md"
    file_path = session_dir / filename
    title_slug = f"retinue_{turn.character}_{turn.phase}".lower()

    # Sovereign Header (RULE 001 / S=142)
    lines: list[str] = [
        "--- yaml",
        f"title: {title_slug}",
        f"file_name: {filename}",
        f"file_location: ~/anomalon/{session_dir.as_posix()}/",
        "status: Goo",
        "invariance_level: Tier 5",
        f"logic_system: Retinue ({turn.phase})",
        "substrate: Markdown",
        'schema_version: "S=142"',
        "uros_mapping:",
        f'  - section: "{turn.character.title()} {turn.phase}"',
        "    uros: UROS-3",
        '    role: "Retinue Character Output"',
        # Extra retinue-specific fields
        f"tier: {turn.tier}",
        f"character: {turn.character}",
        f"phase: {turn.phase}",
        f"target: {turn.target_file}",
        f"tokens: {turn.token_count}",
        f"duration_ms: {turn.duration_ms:.0f}",
        f"timestamp: {turn.timestamp}",
        "---",
        "",
    ]

    # H1 Document Title with blockquote summary
    lines.append(f"# {turn.character.title()} -- {turn.phase}")
    lines.append("")
    lines.append("> **Status:** Goo | **Invariance Level:** Tier 5 | **Schema:** S=142")
    lines.append(">")
    lines.append(f"> {turn.character.title()} speaks in the {turn.phase} phase against `{turn.target_file}`.")
    lines.append("")

    # Root JSON-L invariant block
    lines.append(
        _jsonl_block(
            {
                "header": title_slug,
                "diamond_hardness": 3,
                "tier": "T5",
                "character": turn.character,
                "phase": turn.phase,
                "tokens": turn.token_count,
            }
        )
    )
    lines.append("")

    if turn.error:
        lines.append(f"> **ERROR:** {turn.error}")
        lines.append("")

    lines.append("---")
    lines.append("")

    # Section 1: Response
    lines.append("## 1. Response")
    lines.append("")
    lines.append(
        _jsonl_block({"header": "response", "diamond_hardness": 3, "tier": "T5"})
    )
    lines.append("")
    lines.append(turn.raw_response)
    lines.append("")

    # Section 2: Latch Validation (if applicable)
    if turn.latch_results:
        lines.append("---")
        lines.append("")
        lines.append("## 2. Latch Validation")
        lines.append("")
        lines.append(
            _jsonl_block({"header": "latch_validation", "diamond_hardness": 3, "tier": "T5"})
        )
        lines.append("")
        for name, result in turn.latch_results.items():
            marker = "PASS" if result == "pass" else "FAIL"
            lines.append(f"- {marker} `{name}`")
        lines.append("")

    # Footer blockquote
    lines.append("---")
    lines.append("")
    lines.append(f"> **End of {turn.character.title()} -- {turn.phase}**")
    lines.append(">")
    lines.append("> _Anomalon Kernel -- S=142_")
    lines.append("")

    file_path.parent.mkdir(parents=True, exist_ok=True)
    file_path.write_text("\n".join(lines), encoding="utf-8")
    return file_path


def _jsonl_block(*entries: dict[str, Any]) -> str:
    """Render a JSON-L invariant block (markdown_file_standards SS3)."""
    inner = "\n".join(json.dumps(e, separators=(",", ":")) for e in entries)
    return f"```jsonl\n{inner}\n```"


def session_to_novella(
    session: AuditSession,
    targets: list[AuditTarget],
    *,
    prologue: str = "",
    epilogue: str = "",
    saga_file_name: str = "SAGA_RETINUE.md",
    saga_file_location: str = "~/anomalon/anomalon_kernel/.woland/.diamond_press/",
) -> str:
    """Compile all turns into a SAGA novella markdown.

    Parameters
    ----------
    session:
        The completed audit session.
    targets:
        The audit targets.
    prologue:
        Optional opening narration.
    epilogue:
        Optional closing narration.
    saga_file_name:
        The output filename (for the Sovereign Header).
    saga_file_location:
        The output directory (for the Sovereign Header).
    """
    timestamp = datetime.now().strftime("%Y%m%d_%H%M%S")
    writer = NovellaWriter(
        title=f"SAGA RETINUE {timestamp}",
        file_name=saga_file_name,
        file_location=saga_file_location,
    )

    # Build target lookup
    target_map: dict[str, AuditTarget] = {t.file_path: t for t in targets}

    for turn in session.turns:
        target = target_map.get(
            turn.target_file,
            AuditTarget(file_path=turn.target_file, content="", selection_reason="unknown"),
        )
        scene = turn_to_scene(turn, target)
        writer.append_scene(scene)

    saga_md = writer.render_markdown()

    # The Sovereign Header is already in the rendered markdown from NovellaWriter.
    # Inject session metadata as an HTML comment after the frontmatter.
    session_meta = (
        f'<!-- {{"session_id":"{session.session_id}",'
        f'"total_tokens":{session.total_tokens},'
        f'"total_cost_usd":{session.total_cost_usd:.4f},'
        f'"targets":{len(session.targets)},'
        f'"turns":{len(session.turns)},'
        f'"escalations":{len(session.escalations)}}} -->\n\n'
    )

    # Insert session metadata after the closing --- of the frontmatter
    # The rendered markdown starts with "--- yaml\n...\n---\n"
    fm_end = saga_md.find("---\n", saga_md.find("--- yaml") + 8)
    if fm_end >= 0:
        insert_pos = fm_end + 4  # after "---\n"
        saga_md = saga_md[:insert_pos] + session_meta + saga_md[insert_pos:]

    # Insert prologue after the root JSON-L block (before the TOC)
    if prologue:
        toc_marker = "## Table of Contents"
        toc_pos = saga_md.find(toc_marker)
        if toc_pos >= 0:
            prologue_block = (
                "## 0. Prologue\n\n"
                + _jsonl_block({"header": "prologue", "diamond_hardness": 3, "tier": "T5"})
                + f"\n\n*{prologue}*\n\n---\n\n"
            )
            saga_md = saga_md[:toc_pos] + prologue_block + saga_md[toc_pos:]

    # Append epilogue before the footer blockquote
    if epilogue or session.escalations:
        footer_marker = "> **End of"
        footer_pos = saga_md.find(footer_marker)
        insert_before = footer_pos if footer_pos >= 0 else len(saga_md)

        extra_parts: list[str] = []
        if epilogue:
            extra_parts.extend(
                [
                    "---",
                    "",
                    "## Epilogue",
                    "",
                    _jsonl_block({"header": "epilogue", "diamond_hardness": 3, "tier": "T5"}),
                    "",
                    f"*{epilogue}*",
                    "",
                ]
            )

        if session.escalations:
            extra_parts.extend(
                [
                    "---",
                    "",
                    "## Escalations",
                    "",
                    _jsonl_block({"header": "escalations", "diamond_hardness": 3, "tier": "T5"}),
                    "",
                ]
            )
            for esc in session.escalations:
                extra_parts.append(f"- **{esc.originating_character}** ({esc.reason}): {esc.question}")
                extra_parts.append(f"  Prompt: `{esc.prompt_path}`")
            extra_parts.append("")

        saga_md = saga_md[:insert_before] + "\n".join(extra_parts) + "\n" + saga_md[insert_before:]

    return saga_md


def write_saga(session: AuditSession, targets: list[AuditTarget], session_dir: Path, **kwargs: Any) -> Path:
    """Write the compiled SAGA novella to disk.

    Returns the path to the written file.
    """
    timestamp = datetime.now().strftime("%Y%m%d_%H%M%S")
    saga_filename = f"SAGA_RETINUE_{timestamp}.md"
    saga_path = session_dir / saga_filename
    content = session_to_novella(
        session,
        targets,
        saga_file_name=saga_filename,
        saga_file_location=f"~/anomalon/{session_dir.as_posix()}/",
        **kwargs,
    )
    saga_path.parent.mkdir(parents=True, exist_ok=True)
    saga_path.write_text(content, encoding="utf-8")
    return saga_path


__all__ = [
    "session_to_novella",
    "turn_to_scene",
    "write_character_file",
    "write_saga",
]
