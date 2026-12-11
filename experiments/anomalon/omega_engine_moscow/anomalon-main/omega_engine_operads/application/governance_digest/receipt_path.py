"""Receipt destinations. ``--out`` never selects a corpus write."""

from __future__ import annotations

import os
from pathlib import Path

FORBIDDEN_RECEIPT_PARTS = frozenset({".agents", ".claude", ".codex", "_intelligence", "_ic"})


def _normalized_parts(path: str) -> tuple[str, ...]:
    parts: list[str] = []
    for part in Path(path).parts:
        if part in {".", ""}:
            continue
        if part == "..":
            if parts:
                parts.pop()
            continue
        parts.append(part)
    return tuple(parts)


def _governed_parts(path: str, root: Path) -> tuple[str, ...]:
    # An absolute path inside the repository root is judged by its parts below that
    # root, so a checkout under .claude/worktrees/ can still write runs/ receipts.
    candidate = Path(path)
    if candidate.is_absolute():
        base = Path(os.path.normpath(root))
        try:
            return _normalized_parts(str(Path(os.path.normpath(candidate)).relative_to(base)))
        except ValueError:
            pass
    return _normalized_parts(path)


def receipt_destination_allowed(path: str, root: Path, resolved_path: Path) -> bool:
    """False when any path component below the repository root (explicitly supplied) is a governed corpus root."""
    base = root
    candidate = Path(path)
    if not candidate.is_absolute():
        candidate = base / candidate
    for location in (candidate, resolved_path):
        parts = tuple(part.casefold() for part in _governed_parts(str(location), base))
        if any(part in FORBIDDEN_RECEIPT_PARTS for part in parts):
            return False
        if (
            len(parts) >= 2
            and parts[0] == "omega_engine_operads"
            and parts[1]
            in {
                "skills",
                "rules",
                "registry",
                "hooks",
                "patterns",
                "workflows",
                "catalog",
                "skill_operad",
                "application",
                "domain",
                "infrastructure",
                "controllers",
                "frontend",
                "contracts",
                "documentation",
            }
        ):
            return False
    return True
