"""ENC paper-view reader — the join's ENC side. READ-ONLY.

Parses the generated ``indexes/ledgers/paper_NNN.md`` markdown table:

    | id | kind | name | status | lean_status | paper aliases | layer |

into a list of dicts. This module NEVER writes; it never touches
``entries/`` at all.
"""

from __future__ import annotations

from pathlib import Path
from typing import List

from .paths import ledgers_dir


def paper_view_path(paper: str) -> Path:
    return ledgers_dir() / f"paper_{paper}.md"


def _parse_aliases(cell: str) -> List[str]:
    out = []
    for chunk in cell.split(","):
        c = chunk.strip().strip("`").strip()
        if c:
            out.append(c)
    return out


def read_paper_entries(paper: str) -> List[dict]:
    """Return the ENC entry rows for a paper, parsed from its ledger view.

    Returns ``[]`` if the paper view file is absent.
    """
    path = paper_view_path(paper)
    if not path.is_file():
        return []

    rows: List[dict] = []
    for raw in path.read_text(encoding="utf-8").splitlines():
        # strip exactly one leading and trailing pipe if present
        content = raw
        if content.startswith("|"):
            content = content[1:]
        if content.endswith("|"):
            content = content[:-1]
        cells = [c.strip() for c in content.split("|")]
        if len(cells) < 7:
            continue
        first = cells[0]
        # skip header + separator rows
        if first in ("id", "") or set(first) <= set("-: "):
            continue
        if not first.startswith("ENC-"):
            continue
        rows.append(
            {
                "id": cells[0],
                "kind": cells[1],
                "name": cells[2],
                "status": cells[3],
                "lean_status": cells[4],
                "aliases": _parse_aliases(cells[5]),
                "layer": cells[6],
            }
        )
    return rows
