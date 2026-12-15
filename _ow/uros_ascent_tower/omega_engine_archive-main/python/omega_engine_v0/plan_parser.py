"""
--- yaml
title: plan_parser
file_name: plan_parser.py
file_location: ~/anomalon/anomalon_kernel/agents/workflow/parsers/
status: Goo
invariance_level: Tier 5
logic_system: Subobject Classifier (Omega)
substrate: Python
---
"""

"""
Parse sprint plan markdown into work items (one per story).

Single source of truth: given a sprint location (directory or plan file path),
finds the plan file, parses ## Stories / ### STORY-XXX-NNN: Title (N pts)
and returns a list of work item dicts for CreateUOW.

Unit of work definition: one work item per story. Each story block becomes
one WorkItem (item_id, title, description) for the workflow engine.
"""

import re
from pathlib import Path
from typing import List

# Repo root: workflow is mcp_servers/agents/workflow/parsers/
_REPO_ROOT = Path(__file__).resolve().parent.parent.parent.parent.parent


def resolve_plan_path(sprint_location: str | Path) -> Path | None:
    """
    Resolve sprint location to a single plan file.

    - If path is a file and name matches sprint_*_plan.md, return it.
    - If path is a directory, find first sprint_*_plan.md inside it (non-recursive).
    - If path is a directory, also check one level down (e.g. 000_sprint_archive/108/).

    Returns None if no plan file found.
    """
    path = Path(sprint_location)
    if not path.is_absolute():
        path = _REPO_ROOT / path

    if path.is_file():
        if _is_plan_filename(path.name):
            return path
        return None

    if path.is_dir():
        # Direct: sprint_137_plan.md in .anomalon/sprints/137/
        for f in path.glob("sprint_*_plan.md"):
            return f
        # Archive: .anomalon/sprints/000_sprint_archive/108/sprint_108_plan.md
        for child in path.iterdir():
            if child.is_dir():
                for f in child.glob("sprint_*_plan.md"):
                    return f
    return None


def _is_plan_filename(name: str) -> bool:
    return bool(re.match(r"sprint_.*_plan\.md$", name))


def parse_plan_to_work_items(plan_path: str | Path) -> List[dict]:
    """
    Parse a sprint plan markdown file into work items (one per story).

    Expects plan format:
      ## Stories
      ### STORY-108-001: Title (8 pts)
      **As a** ...
      **I want** ...
      **So that** ...
      ... rest of story ...

    Returns list of dicts with keys: item_id, title, description
    (suggested_role optional if we ever parse Owner from backlog table).
    """
    path = Path(plan_path)
    if not path.is_absolute():
        path = _REPO_ROOT / path
    if not path.exists() or not path.is_file():
        return []

    text = path.read_text(encoding="utf-8")

    # Split on ### STORY- (keep delimiter in second part so we can parse header)
    story_blocks = re.split(r"\n### (STORY-[\w\-]+:\s*.+?)\s*\n", text, flags=re.DOTALL)

    work_items: List[dict] = []
    # story_blocks[0] = content before first story; then [id_line, body, id_line, body, ...]
    for i in range(1, len(story_blocks), 2):
        if i + 1 >= len(story_blocks):
            break
        header_line = story_blocks[i].strip()
        body = story_blocks[i + 1]

        # Parse "STORY-108-001: MCP Handler Triage (8 pts)" or "STORY-108-001: Title"
        match = re.match(r"STORY-([\w\-]+):\s*(.+)\s*$", header_line, re.IGNORECASE)
        if not match:
            continue
        story_slug = match.group(1)
        raw_title = match.group(2).strip()
        title = re.sub(r"\s*\(\d+\s*pts?\)\s*$", "", raw_title).strip() or raw_title
        item_id = f"STORY-{story_slug}"

        description = _story_body_to_description(body)
        work_items.append(
            {
                "item_id": item_id,
                "title": title,
                "description": description,
            }
        )

    return work_items


def _story_body_to_description(body: str, max_len: int = 500) -> str:
    """Use 'As a / I want / So that' or first paragraph as description."""
    lines = [ln.strip() for ln in body.splitlines() if ln.strip()]
    parts = []
    for line in lines:
        if line.startswith(("**As a**", "**I want**", "**So that**")):
            parts.append(line)
        elif line.startswith(("#### ", "---")):
            break
        elif not parts and len(line) > 20:
            parts.append(line)
    desc = " ".join(parts).strip()
    if not desc:
        desc = body.strip()[:max_len]
    if len(desc) > max_len:
        desc = desc[: max_len - 3] + "..."
    return desc or "(No description)"
