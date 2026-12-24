"""
--- yaml
title: dispatcher
file_name: dispatcher.py
file_location: ~/anomalon/anomalon_kernel/application/services/analytic/dispatcher.py
status: Goo
invariance_level: Tier 0
logic_system: Subobject Classifier (Omega)
substrate: Python
---

Centralized Skill Dispatcher: keyword match over .anomalon/skills/ for agent context.

Scans the skills directory once at startup (cached); get_skill_context(query)
returns raw markdown text of the best-matching skill file for use as a system
prefix by other agents. Lookup is O(1) for exact token match, with optional
substring fallback.

LambdaDispatcher: maps problem-vector queries to Lambda kernels via CODEX categories
using a pre-indexed manifest (O(1) category lookup).
"""

from __future__ import annotations

import json
import re
from pathlib import Path
from typing import Any

# Default skills root relative to process cwd (repo root in normal runs).
DEFAULT_SKILLS_ROOT = Path(".anomalon/skills")

# Directories to skip when scanning (e.g. archived skills).
DEFAULT_EXCLUDE_DIRS = frozenset({"_archived"})


def _tokenize(name: str) -> list[str]:
    """Lowercase tokenize by underscore, hyphen, and dot; keep only word chars."""
    normalized = name.lower().replace("-", "_").replace(".", "_")
    return [s for s in re.split(r"_+", normalized) if s and s.isalnum()]


class SkillDispatcher:
    """Dispatches skill context by keyword match against .anomalon/skills/ filenames.

    At initialization, scans the skills directory once and builds an in-memory
    index (token -> list of file paths). No disk scan is performed on
    get_skill_context(). File contents are cached after first read for O(1)
    repeated access.
    """

    def __init__(
        self,
        skills_root: Path | str | None = None,
        exclude_dirs: frozenset[str] | None = None,
    ) -> None:
        """Initialize dispatcher by scanning the skills tree once.

        Args:
            skills_root: Root directory to scan for .md files. Defaults to
                .anomalon/skills (relative to cwd).
            exclude_dirs: Directory names to skip (e.g. _archived). Defaults
                to DEFAULT_EXCLUDE_DIRS.
        """
        self._root = Path(skills_root) if skills_root is not None else DEFAULT_SKILLS_ROOT
        self._exclude = exclude_dirs if exclude_dirs is not None else DEFAULT_EXCLUDE_DIRS
        self._paths: list[Path] = []
        self._index: dict[str, list[Path]] = {}
        self._content_cache: dict[Path, str] = {}
        self._build_index()

    def _build_index(self) -> None:
        """Scan skills root for .md files and build token -> paths index. Single pass."""
        if not self._root.exists():
            return
        self._paths = []
        self._index = {}
        for path in self._root.rglob("*.md"):
            try:
                rel = path.relative_to(self._root)
            except ValueError:
                continue
            if any(part in self._exclude for part in rel.parts):
                continue
            self._paths.append(path)
            # Tokenize both the stem and the path (so "lambda_analyst" in subdir counts).
            stem = path.stem
            path_tokens = _tokenize(stem)
            for token in path_tokens:
                if token not in self._index:
                    self._index[token] = []
                if path not in self._index[token]:
                    self._index[token].append(path)

    def get_skill_context(self, query: str) -> str:
        """Return raw markdown text of the best-matching skill file for the query.

        Performs keyword match against indexed filenames (tokens from path/stem).
        First tries exact token match (O(1)); if no match, tries substring match
        (token in query word or query word in token) over index keys. Returns
        the content of the first matched file, or empty string if none.

        The returned text is intended to be used as a system prefix for other
        agents.

        Args:
            query: Free-text query (e.g. "geometry", "lambda analyst diffgeo").

        Returns:
            Raw text of the matched markdown file, or "" if no match. File
            contents are cached after first read.
        """
        if not self._index:
            return ""
        words = _tokenize(query)
        if not words:
            return ""
        candidates: list[Path] = []
        seen: set[Path] = set()
        for w in words:
            # O(1) exact match
            for p in self._index.get(w, []):
                if p not in seen:
                    seen.add(p)
                    candidates.append(p)
        if not candidates:
            # Substring fallback: query word or its 3-gram in key, or key in word
            for w in words:
                for key, paths in self._index.items():
                    if w in key or key in w:
                        matched = True
                    else:
                        matched = any(w[i : i + 3] in key for i in range(max(0, len(w) - 2)))
                    if matched:
                        for p in paths:
                            if p not in seen:
                                seen.add(p)
                                candidates.append(p)
        if not candidates:
            return ""
        path = candidates[0]
        if path not in self._content_cache:
            try:
                self._content_cache[path] = path.read_text(encoding="utf-8")
            except OSError:
                return ""
        return self._content_cache[path]

    def list_skills(self) -> list[Path]:
        """Return the list of indexed skill paths (read-only). O(1)."""
        return list(self._paths)

    def get_index_size(self) -> int:
        """Return number of distinct tokens in the index. O(1)."""
        return len(self._index)


# Default manifest path: backend/skills_manifest.json relative to repo root.
def _default_manifest_path() -> Path:
    return Path(__file__).resolve().parent.parent.parent / "skills_manifest.json"


# Keyword-based triage: map query terms to CODEX category for route().
_LAMBDA_ROUTING_RULES: list[tuple[re.Pattern[str], str]] = [
    (re.compile(r"temporal|time|history|flow|dynamics|evolution", re.IGNORECASE), "CODEX-4"),
    (re.compile(r"structural|structure|node|graph|category|morphism|sheaf|homotopy|topos", re.IGNORECASE), "CODEX-1"),
    (re.compile(r"complexity|limit|space|algorithmic", re.IGNORECASE), "CODEX-2"),
    (re.compile(r"transform|functor|duality|natural\.transformation", re.IGNORECASE), "CODEX-3"),
    (re.compile(r"create|generate", re.IGNORECASE), "CODEX-5"),
    (re.compile(r"cognitive|pedagog|narrative|scaffold", re.IGNORECASE), "CODEX-6"),
    (re.compile(r"linguistic|language|semantic|grammar|syntax", re.IGNORECASE), "CODEX-7"),
    (re.compile(r"logic|proof|verification|model", re.IGNORECASE), "CODEX-8"),
    (re.compile(r"fusion|integration|mapping", re.IGNORECASE), "CODEX-9"),
]


class LambdaDispatcher:
    """Maps problem-vector queries to Lambda kernels via CODEX category triage.

    Loads backend/skills_manifest.json at init and builds a category index
    (CODEX-1..10 -> list of lambda entries). route(query) performs keyword-based
    triage to select a CODEX category, then returns the pre-indexed list (O(1)
    lookup). Uses only the standard library.
    """

    def __init__(self, manifest_path: Path | str | None = None) -> None:
        """Initialize from a skills manifest JSON.

        Args:
            manifest_path: Path to skills_manifest.json. Defaults to
                backend/skills_manifest.json relative to repo root.
        """
        path = Path(manifest_path) if manifest_path is not None else _default_manifest_path()
        with open(path, encoding="utf-8") as f:
            data = json.load(f)
        self._manifest = data
        self._lambdas: list[dict[str, Any]] = data.get("lambdas", [])
        self._category_map: dict[str, list[dict[str, Any]]] = {f"CODEX-{i}": [] for i in range(1, 11)}
        self._id_map: dict[int, dict[str, Any]] = {}
        self._build_index()

    def _build_index(self) -> None:
        """Pre-index lambdas by category and by id for O(1) lookup."""
        for item in self._lambdas:
            cat = item.get("category")
            if cat and cat in self._category_map:
                self._category_map[cat].append(item)
            lid = item.get("id")
            if lid is not None:
                self._id_map[int(lid)] = item

    def route(self, query: str) -> list[dict[str, Any]]:
        """Perform keyword-based triage and return lambdas for the matched CODEX category.

        Problem-vector keywords (e.g. temporal, structure, complexity) map to
        CODEX-1..9; if no rule matches, returns CODEX-10 (meta/synthesis).
        Lookup after triage is O(1) via the pre-built category map.

        Args:
            query: Natural-language or keyword query (e.g. "Analyzing the temporal flow").

        Returns:
            List of lambda entries (id, category, logic_reflex) for the selected category.
        """
        for pattern, category in _LAMBDA_ROUTING_RULES:
            if pattern.search(query):
                return list(self._category_map.get(category, []))
        return list(self._category_map.get("CODEX-10", []))

    def get_by_id(self, lambda_id: int) -> dict[str, Any] | None:
        """Return the lambda entry for the given id, or None. O(1)."""
        return self._id_map.get(lambda_id)

    def list_categories(self) -> dict[str, list[dict[str, Any]]]:
        """Return the full category map (read-only)."""
        return {k: list(v) for k, v in self._category_map.items()}
