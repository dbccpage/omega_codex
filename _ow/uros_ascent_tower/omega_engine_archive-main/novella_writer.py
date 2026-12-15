"""
--- yaml
title: novella_writer
file_name: novella_writer.py
file_location: ~/anomalon/anomalon_kernel/ui/
status: Goo
invariance_level: Tier 5
logic_system: Coend Aggregation
substrate: Python
---

NOVELLA WRITER: COEND OVER DIALOGUE SCENES
============================================

Aggregates DialogueScenes into a growing markdown novella.
Each scene becomes a chapter. The novella is append-only —
manuscripts don't burn.

Sprint 157 / SAGA-005 — Story Engine foundation.
"""

from __future__ import annotations

import json
from datetime import datetime
from pathlib import Path
from typing import Any, Final

from anomalon_kernel.frontend.ui.dialogue_generator import DialogueScene


def _sovereign_header(
    *,
    title: str,
    file_name: str,
    file_location: str,
    status: str = "Goo",
    invariance_level: str = "Tier 5",
    logic_system: str = "Coend Aggregation",
    substrate: str = "Markdown",
) -> str:
    """Render a YAML Sovereign Header (RULE 001 / S=142 compliant)."""
    return (
        "--- yaml\n"
        f"title: {title}\n"
        f"file_name: {file_name}\n"
        f"file_location: {file_location}\n"
        f"status: {status}\n"
        f"invariance_level: {invariance_level}\n"
        f"logic_system: {logic_system}\n"
        f"substrate: {substrate}\n"
        'schema_version: "S=142"\n'
        "uros_mapping:\n"
        '  - section: "Novella"\n'
        "    uros: UROS-3\n"
        '    role: "Bridge (Human <-> Machine)"\n'
        "---"
    )


def _jsonl_block(*entries: dict[str, Any]) -> str:
    """Render a JSON-L invariant block (RULE 003 / markdown_file_standards SS3)."""
    inner = "\n".join(json.dumps(e, separators=(",", ":")) for e in entries)
    return f"```jsonl\n{inner}\n```"


class NovellaWriter:
    """Aggregation (End computation) over dialogue scenes.

    The writer maintains an ordered list of scenes and renders them
    as markdown chapters. Scenes are append-only — once added, they
    cannot be removed or reordered.

    Parameters
    ----------
    title:
        The novella title (used in the markdown header).
    file_name:
        The output file name (for the Sovereign Header).
    file_location:
        The output file location (for the Sovereign Header).
    """

    __slots__ = ("_title", "_scenes", "_file_name", "_file_location")

    def __init__(
        self,
        title: str = "NOVELLA SAGA-005: The Diamond Press",
        *,
        file_name: str = "SAGA.md",
        file_location: str = "~/anomalon/anomalon_kernel/.woland/.sagas/",
    ) -> None:
        self._title: Final = title
        self._file_name: Final = file_name
        self._file_location: Final = file_location
        self._scenes: list[DialogueScene] = []

    def append_scene(self, scene: DialogueScene) -> None:
        """Append a dialogue scene as the next chapter."""
        self._scenes.append(scene)

    @property
    def scene_count(self) -> int:
        """Number of scenes in the novella."""
        return len(self._scenes)

    def render_markdown(self) -> str:
        """Render the full novella as markdown.

        Compliant with markdown_file_standards.md (Tier 0):
        - Sovereign Header (YAML frontmatter)
        - H1 document title with blockquote summary
        - Root JSON-L invariant block
        - Table of Contents
        - Numbered H2 sections with JSON-L blocks
        - Footer blockquote
        """
        now = datetime.now().isoformat()
        title_slug = self._title.lower().replace(" ", "_").replace(":", "").replace("-", "_")
        lines: list[str] = []

        # 1. Sovereign Header (YAML frontmatter) -- RULE 001
        lines.append(
            _sovereign_header(
                title=title_slug,
                file_name=self._file_name,
                file_location=self._file_location,
            )
        )
        lines.append("")

        # 2. H1 Document Title with blockquote summary
        lines.append(f"# {self._title}")
        lines.append("")
        lines.append("> **Status:** Goo | **Invariance Level:** Tier 5 | **Schema:** S=142")
        lines.append(">")
        lines.append("> *Manuscripts don't burn.*")
        lines.append("")

        # 3. Root JSON-L invariant block
        lines.append(
            _jsonl_block(
                {
                    "header": title_slug,
                    "diamond_hardness": 3,
                    "tier": "T5",
                    "chapters": len(self._scenes),
                    "rendered_at": now,
                }
            )
        )
        lines.append("")

        if not self._scenes:
            lines.append("*The novella awaits its first chapter...*")
            lines.append("")
            lines.append("---")
            lines.append("")
            lines.append("> **End of Novella**")
            lines.append(">")
            lines.append("> _Anomalon Kernel -- S=142_")
            return "\n".join(lines)

        lines.append("---")
        lines.append("")

        # 4. Table of Contents (numbered)
        lines.append("## Table of Contents")
        lines.append("")
        for i, scene in enumerate(self._scenes, 1):
            section_slug = scene.title.lower().replace(" ", "-").replace("'", "")
            lines.append(f"{i}. [{scene.title}](#{i}-{section_slug})")
        lines.append("")
        lines.append("---")
        lines.append("")

        # 5. Numbered H2 chapters, each with JSON-L block
        for i, scene in enumerate(self._scenes, 1):
            lines.append(f"## {i}. {scene.title}")
            lines.append("")

            # JSON-L invariant block for the chapter
            lines.append(
                _jsonl_block(
                    {
                        "header": f"chapter_{i}",
                        "diamond_hardness": 3,
                        "tier": "T5",
                        "kernel_event": scene.kernel_event,
                    }
                )
            )
            lines.append("")
            lines.append(f"*{scene.kernel_event} -- {scene.timestamp}*")
            lines.append("")

            for line in scene.lines:
                if line.stage_direction:
                    lines.append(f"*{line.stage_direction}*")
                    lines.append("")
                lines.append(f"**{line.speaker}** ({line.tier.persona}): {line.text}")
                lines.append("")

            lines.append("---")
            lines.append("")

        # 6. Footer blockquote
        lines.append(f"> **End of {self._title}**")
        lines.append(">")
        lines.append("> The performance concludes. Each character has spoken.")
        lines.append("> The manuscript is crystallized. It does not burn.")
        lines.append(">")
        lines.append("> _Anomalon Kernel -- S=142_")
        lines.append("")

        return "\n".join(lines)

    def write_to_file(self, path: Path) -> Path:
        """Write the novella to a markdown file.

        Creates parent directories if needed. Returns the resolved path.
        """
        path = Path(path)
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_text(self.render_markdown(), encoding="utf-8")
        return path.resolve()


__all__ = [
    "NovellaWriter",
]
