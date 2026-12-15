"""
--- yaml
title: saga_compiler
file_name: saga_compiler.py
file_location: ~/anomalon/anomalon_kernel/engines/retinue/
status: Goo
invariance_level: Tier 5
logic_system: Functor (Lift)
substrate: Python
---

SAGA COMPILER: MARKDOWN FILES -> SAGA NOVELLA (LOCAL, NO API)
==============================================================

Parses existing markdown files (chat exports, per-character files,
raw narrative) and compiles them into a SAGA novella using the
NovellaWriter pipeline. Entirely local -- no LLM calls.

Supported input formats:
  1. Chat conversation exports (### User Input / ### Planner Response)
  2. Per-character retinue files (YAML frontmatter with tier/character/phase)
  3. Raw narrative markdown (blockquotes, bold speakers, headers)
"""

from __future__ import annotations

import argparse
import re
import sys
from datetime import datetime
from pathlib import Path

from anomalon_kernel.domain.invariants.cosmology import CosmicTier
from anomalon_kernel.frontend.ui.dialogue_generator import DialogueLine, DialogueScene
from anomalon_kernel.frontend.ui.novella_writer import NovellaWriter

# =============================================================================
# OUTPUT PATH
# =============================================================================

_SAGAS_DIR = Path("anomalon_kernel/.woland/.sagas")

# =============================================================================
# CHARACTER DETECTION
# =============================================================================

_KNOWN_CHARACTERS: dict[str, CosmicTier] = {
    "woland": CosmicTier.WOLAND,
    "koroviev": CosmicTier.KOROVIEV,
    "behemoth": CosmicTier.BEHEMOTH,
    "monkey": CosmicTier.BEHEMOTH,
    "azazello": CosmicTier.AZAZELLO,
    "jester": CosmicTier.AZAZELLO,
    "hella": CosmicTier.HELLA,
    "margarita": CosmicTier.MARGARITA,
    "yeshua": CosmicTier.YESHUA,
    "master": CosmicTier.THE_PIT,
    "the master": CosmicTier.THE_PIT,
    "god": CosmicTier.GOD,
    "anomalon": CosmicTier.ANOMALON,
    "math guru": CosmicTier.YESHUA,
    "the math guru": CosmicTier.YESHUA,
    "narrator": CosmicTier.WOLAND,
    "planner": CosmicTier.WOLAND,
    "universal python architect": CosmicTier.MARGARITA,
    "the universal architect": CosmicTier.MARGARITA,
    "universal architect": CosmicTier.MARGARITA,
    "fields medal math guru": CosmicTier.YESHUA,
}

_SPEAKER_RE = re.compile(r"\*?\*?(?P<name>[A-Z][A-Za-z\s]+?)(?:\s*\([^)]*\))?\*?\*?:\s*")


def _detect_speaker(line: str) -> tuple[str, CosmicTier, str] | None:
    """Try to extract a speaker name and their text from a line.

    Returns (speaker_name, tier, remaining_text) or None.
    """
    # Pattern: **SPEAKER:** text  or  > **SPEAKER:** text
    cleaned = line.lstrip("> ").strip()

    # Bold speaker pattern: **Name** or **Name:**
    bold_match = re.match(r"\*\*([^*]+?)\*\*\s*(?:\([^)]*\))?\s*:?\s*(.*)", cleaned)
    if bold_match:
        name = bold_match.group(1).strip()
        text = bold_match.group(2).strip()
        name_lower = name.lower()
        tier = _KNOWN_CHARACTERS.get(name_lower, CosmicTier.WOLAND)
        return name, tier, text

    # Italicized dialogue: *"Name: text"*
    italic_match = re.match(r'\*"?([A-Z][A-Za-z\s]+?):\s*(.*?)"?\*', cleaned)
    if italic_match:
        name = italic_match.group(1).strip()
        text = italic_match.group(2).strip()
        name_lower = name.lower()
        tier = _KNOWN_CHARACTERS.get(name_lower, CosmicTier.WOLAND)
        return name, tier, text

    return None


# =============================================================================
# PARSERS
# =============================================================================


def _parse_chat_export(content: str, source_name: str) -> list[DialogueScene]:
    """Parse a chat conversation export with ### User Input / ### Planner Response.

    Extracts narrative content from Planner Response sections,
    skips tool action markers (*Viewed ...*, *Edited ...*, etc.),
    and builds scenes from the structured content.
    """
    scenes: list[DialogueScene] = []
    now = datetime.now().isoformat()

    # Split into sections by ### headers
    sections = re.split(r"^### ", content, flags=re.MULTILINE)

    chapter_num = 0
    for section in sections:
        if not section.strip():
            continue

        # Get the header line and body
        header_line, _, body = section.partition("\n")
        header_line = header_line.strip()

        if header_line.startswith(("Planner Response", "Assistant")):
            # This is a response section -- extract narrative content
            chapter_num += 1
            lines_list = _extract_narrative_lines(body)

            if lines_list:
                # Try to find a title from the first heading in the body
                title_match = re.search(r"^#+\s+(.+)$", body, re.MULTILINE)
                title = title_match.group(1).strip() if title_match else f"Chapter {chapter_num}"

                scene = DialogueScene(
                    title=title,
                    lines=tuple(lines_list),
                    kernel_event=f"saga_compile_{source_name}",
                    timestamp=now,
                )
                scenes.append(scene)

        elif header_line.startswith(("User Input", "User")):
            # Extract user directive as a brief scene
            user_text = _clean_action_markers(body).strip()
            if user_text and len(user_text) > 10:
                chapter_num += 1
                scene = DialogueScene(
                    title=f"Directive {chapter_num}",
                    lines=(
                        DialogueLine(
                            speaker="ooutwire",
                            tier=CosmicTier.ANOMALON,
                            text=user_text[:2000],
                            stage_direction="The voice of the operator echoes through the chamber.",
                        ),
                    ),
                    kernel_event=f"saga_compile_{source_name}",
                    timestamp=now,
                )
                scenes.append(scene)

    return scenes


def _parse_retinue_file(content: str, source_name: str) -> list[DialogueScene]:
    """Parse a per-character retinue file with YAML frontmatter."""
    now = datetime.now().isoformat()

    # Extract frontmatter
    fm_match = re.match(r"^---\s*\n(.*?)\n---\s*\n(.*)", content, re.DOTALL)
    if not fm_match:
        return _parse_raw_narrative(content, source_name)

    frontmatter = fm_match.group(1)
    body = fm_match.group(2)

    # Parse frontmatter fields
    character = _extract_fm_field(frontmatter, "character") or "unknown"
    phase = _extract_fm_field(frontmatter, "phase") or "UNKNOWN"
    target = _extract_fm_field(frontmatter, "target") or source_name

    tier = _KNOWN_CHARACTERS.get(character.lower(), CosmicTier.WOLAND)

    # Build the scene
    lines_list: list[DialogueLine] = [
        DialogueLine(
            speaker=character.title(),
            tier=tier,
            text=body.strip()[:2000],
            stage_direction=f"{character.title()} speaks in the {phase} phase.",
        ),
    ]

    return [
        DialogueScene(
            title=f"{character.title()} -- {phase}: {target}",
            lines=tuple(lines_list),
            kernel_event=f"retinue_{phase.lower()}",
            timestamp=now,
        )
    ]


def _parse_raw_narrative(content: str, source_name: str) -> list[DialogueScene]:
    """Parse raw narrative markdown into scenes.

    Splits on ## headings, extracts dialogue from bold speakers
    and blockquotes.
    """
    scenes: list[DialogueScene] = []
    now = datetime.now().isoformat()

    # Split by ## headings
    parts = re.split(r"^## ", content, flags=re.MULTILINE)

    for part in parts:
        if not part.strip():
            continue

        title_line, _, body = part.partition("\n")
        title = title_line.strip()
        if not title:
            continue

        lines_list = _extract_narrative_lines(body)
        if lines_list:
            scenes.append(
                DialogueScene(
                    title=title,
                    lines=tuple(lines_list),
                    kernel_event=f"saga_compile_{source_name}",
                    timestamp=now,
                )
            )

    # If no ## headings found, treat the whole file as one scene
    if not scenes:
        lines_list = _extract_narrative_lines(content)
        if lines_list:
            scenes.append(
                DialogueScene(
                    title=source_name,
                    lines=tuple(lines_list),
                    kernel_event=f"saga_compile_{source_name}",
                    timestamp=now,
                )
            )

    return scenes


# =============================================================================
# HELPERS
# =============================================================================


def _extract_fm_field(frontmatter: str, field: str) -> str | None:
    """Extract a YAML field value from frontmatter text."""
    match = re.search(rf"^{field}:\s*(.+)$", frontmatter, re.MULTILINE)
    return match.group(1).strip() if match else None


def _clean_action_markers(text: str) -> str:
    """Remove tool action markers like *Viewed ...*, *Edited ...*, etc.

    Handles multi-line blocks: *User accepted the command `...
    multi-line content
    `*
    """
    lines = []
    in_action_block = False

    for line in text.split("\n"):
        stripped = line.strip()

        # Start of a multi-line action block (opens with * but doesn't close)
        if not in_action_block and re.match(
            r"^\*(?:Viewed|Edited|Listed|Searched|Grep|Checked|User accepted|"
            r"Ran|Created|Deleted|Moved|Copied|Downloaded|Uploaded|"
            r"Searched filesystem|Listed directory|Viewed file)\b",
            stripped,
        ):
            # Check if it closes on the same line
            if stripped.endswith("*") and stripped.count("*") >= 2:
                continue  # Single-line marker, skip entirely
            in_action_block = True
            continue

        # Inside a multi-line action block -- skip until closing `*
        if in_action_block:
            if stripped.endswith("`*") or stripped == "*":
                in_action_block = False
            continue

        lines.append(line)
    return "\n".join(lines)


def _extract_narrative_lines(body: str) -> list[DialogueLine]:
    """Extract DialogueLines from a body of markdown text.

    Looks for:
    - Bold speaker patterns: **Name:** text
    - Blockquote dialogue: > **Name:** *"text"*
    - Scene descriptions (## headers become stage directions)
    - Regular narrative paragraphs become Narrator lines
    """
    cleaned = _clean_action_markers(body)
    result: list[DialogueLine] = []

    # Accumulate paragraphs
    current_paragraph: list[str] = []

    for line in cleaned.split("\n"):
        stripped = line.strip()

        # Skip empty lines (flush paragraph)
        if not stripped:
            if current_paragraph:
                _flush_paragraph(current_paragraph, result)
                current_paragraph = []
            continue

        # Skip JSONL code blocks
        if stripped.startswith("```"):
            if current_paragraph:
                _flush_paragraph(current_paragraph, result)
                current_paragraph = []
            continue

        # Skip pure metadata/command lines
        if stripped.startswith(("*User accepted", "*Checked")):
            continue

        current_paragraph.append(stripped)

    # Flush remaining
    if current_paragraph:
        _flush_paragraph(current_paragraph, result)

    return result


def _flush_paragraph(lines: list[str], result: list[DialogueLine]) -> None:
    """Convert accumulated paragraph lines into DialogueLine(s)."""
    text = " ".join(lines)

    # Check if this is a blockquote dialogue line
    if text.startswith(">"):
        # Blockquote -- likely dialogue
        cleaned = text.lstrip("> ").strip()
        speaker_info = _detect_speaker(cleaned)
        if speaker_info:
            name, tier, dialogue_text = speaker_info
            # Clean italics from the text
            dialogue_text = dialogue_text.strip("*\"' ")
            result.append(
                DialogueLine(
                    speaker=name,
                    tier=tier,
                    text=dialogue_text[:2000] if dialogue_text else "(silence)",
                    stage_direction="",
                )
            )
            return

    # Check if it starts with a bold speaker
    speaker_info = _detect_speaker(text)
    if speaker_info:
        name, tier, dialogue_text = speaker_info
        result.append(
            DialogueLine(
                speaker=name,
                tier=tier,
                text=dialogue_text[:2000] if dialogue_text else "(continues)",
                stage_direction="",
            )
        )
        return

    # Check for heading-style stage directions
    heading_match = re.match(r"^#+\s+(.+)$", text)
    if heading_match:
        # Don't create a line for headings; they become scene titles
        return

    # Regular narrative paragraph -- attribute to Narrator
    if len(text) > 20:
        result.append(
            DialogueLine(
                speaker="Narrator",
                tier=CosmicTier.WOLAND,
                text=text[:2000],
                stage_direction="",
            )
        )

    lines.clear()


# =============================================================================
# DETECTION: WHICH PARSER TO USE
# =============================================================================


def _detect_format(content: str) -> str:
    """Detect the input file format.

    Returns: 'chat_export', 'retinue', or 'raw'
    """
    if "### User Input" in content or "### Planner Response" in content:
        return "chat_export"

    # Check for YAML frontmatter with retinue fields
    if content.startswith("---"):
        fm_match = re.match(r"^---\s*\n(.*?)\n---", content, re.DOTALL)
        if fm_match:
            fm = fm_match.group(1)
            if "character:" in fm and ("phase:" in fm or "tier:" in fm):
                return "retinue"

    return "raw"


# =============================================================================
# MAIN COMPILER
# =============================================================================


def compile_saga(
    input_path: Path,
    *,
    title: str | None = None,
    output_path: Path | None = None,
) -> Path:
    """Compile markdown file(s) into a SAGA novella.

    Parameters
    ----------
    input_path:
        Path to a single .md file or a directory of .md files.
    title:
        Optional custom title for the SAGA.
    output_path:
        Optional custom output path. Defaults to .woland/.sagas/.

    Returns
    -------
    Path to the compiled SAGA file.
    """
    input_path = Path(input_path).resolve()

    # Collect input files
    if input_path.is_dir():
        md_files = sorted(input_path.glob("*.md"))
        if not md_files:
            print(f"No .md files found in {input_path}")
            sys.exit(1)
        source_name = input_path.name
    elif input_path.is_file():
        md_files = [input_path]
        source_name = input_path.stem
    else:
        print(f"Path does not exist: {input_path}")
        sys.exit(1)

    # Determine title
    if title is None:
        title = f"SAGA: {source_name}"

    # Parse all files into scenes
    all_scenes: list[DialogueScene] = []

    for md_file in md_files:
        content = md_file.read_text(encoding="utf-8", errors="replace")
        fmt = _detect_format(content)
        file_name = md_file.stem

        print(f"  Parsing [{fmt}]: {md_file.name}")

        if fmt == "chat_export":
            scenes = _parse_chat_export(content, file_name)
        elif fmt == "retinue":
            scenes = _parse_retinue_file(content, file_name)
        else:
            scenes = _parse_raw_narrative(content, file_name)

        all_scenes.extend(scenes)

    if not all_scenes:
        print("No narrative content extracted from input files.")
        sys.exit(1)

    # Determine output path (need filename before rendering for Sovereign Header)
    if output_path is None:
        timestamp = datetime.now().strftime("%Y%m%d_%H%M%S")
        output_dir = _SAGAS_DIR
        output_dir.mkdir(parents=True, exist_ok=True)
        output_path = output_dir / f"SAGA_COMPILED_{timestamp}.md"
    else:
        output_path = Path(output_path)
        output_path.parent.mkdir(parents=True, exist_ok=True)

    # Build the novella with file metadata for Sovereign Header
    writer = NovellaWriter(
        title=title,
        file_name=output_path.name,
        file_location=f"~/anomalon/{output_path.parent.as_posix()}/",
    )
    for scene in all_scenes:
        writer.append_scene(scene)

    saga_md = writer.render_markdown()

    output_path.write_text(saga_md, encoding="utf-8")

    print(f"\n  SAGA compiled: {len(all_scenes)} scenes from {len(md_files)} file(s)")
    print(f"  Written to: {output_path}")
    print("\n  Manuscripts don't burn.")

    return output_path


# =============================================================================
# CLI ENTRY POINT
# =============================================================================


def main() -> None:
    """CLI entry point for saga compilation."""
    parser = argparse.ArgumentParser(
        description="Compile markdown files into a SAGA novella (local, no API calls).",
        epilog="Manuscripts don't burn.",
    )
    parser.add_argument(
        "input",
        type=str,
        help="Path to a markdown file or directory of markdown files",
    )
    parser.add_argument(
        "--title",
        type=str,
        default=None,
        help="Custom title for the SAGA novella",
    )
    parser.add_argument(
        "--output",
        type=str,
        default=None,
        help="Custom output path (default: anomalon_kernel/.woland/.sagas/)",
    )

    args = parser.parse_args()

    print("  Woland's Diamond Press -- Local SAGA Compiler")
    print("  =============================================\n")

    compile_saga(
        Path(args.input),
        title=args.title,
        output_path=Path(args.output) if args.output else None,
    )


if __name__ == "__main__":
    main()


__all__ = [
    "compile_saga",
]
