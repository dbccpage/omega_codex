"""OEARS S5 budgeted package digests. AuthorityEffect: None."""

from __future__ import annotations

import hashlib
import re
from dataclasses import asdict, dataclass, field
from pathlib import Path
from typing import Any, List

from omega_engine_woland.domain.research.math_skeleton import extract_package_skeleton
from omega_engine_woland.domain.research.protocols import (
    PaperCarrierPort,
    get_paper_carrier_port,
)

_TEXT_SUFFIXES = frozenset({".md", ".tex", ".ltx"})
_SKIP_DIRS = frozenset(
    {
        ".git",
        ".venv",
        "venv",
        "__pycache__",
        "node_modules",
        "target",
        ".mypy_cache",
        ".pytest_cache",
        "exports",
        ".oears_store",
    }
)
_HEADING = re.compile(r"^(#{1,6})\s+(.+)$", re.MULTILINE)

DEFAULT_MAX_TOTAL_CHARS = 12_000
DEFAULT_SECTION_CHARS = 800
DEFAULT_LEAD_CHARS = 1_200
DEFAULT_MATH_EXCERPT = 240


@dataclass(frozen=True)
class DigestChunk:
    kind: str
    title: str
    text: str
    path: str
    char_count: int
    authority_effect: str = "None"

    def to_dict(self) -> dict[str, Any]:
        return asdict(self)


@dataclass
class PackageDigest:
    package_id: str
    paper_stem: str
    paper_root: str
    tree_sha256: str
    digest_sha256: str
    chunks: List[DigestChunk] = field(default_factory=list)
    total_chars: int = 0
    max_total_chars: int = DEFAULT_MAX_TOTAL_CHARS
    truncated: bool = False
    authority_effect: str = "None"
    claims_global_green: bool = False
    schema_version: str = "omega.oears.package_digest.v0"

    def to_dict(self) -> dict[str, Any]:
        return {
            "schema_version": self.schema_version,
            "package_id": self.package_id,
            "paper_stem": self.paper_stem,
            "paper_root": self.paper_root,
            "tree_sha256": self.tree_sha256,
            "digest_sha256": self.digest_sha256,
            "chunks": [c.to_dict() for c in self.chunks],
            "total_chars": self.total_chars,
            "max_total_chars": self.max_total_chars,
            "truncated": self.truncated,
            "authority_effect": self.authority_effect,
            "claims_global_green": self.claims_global_green,
            "note": "Budgeted package digest; not proof or ranking",
        }


def _collapse(s: str) -> str:
    return re.sub(r"\s+", " ", (s or "").strip())


def _paragraph_after(text: str, start: int, limit: int) -> str:
    rest = re.sub(r"^\s*\n+", "", text[start:])
    m = _HEADING.search(rest)
    body = rest[: m.start()] if m else rest
    return _collapse(body)[:limit]


def _iter_files(root: Path) -> List[Path]:
    out: list[Path] = []
    for p in sorted(root.rglob("*")):
        if not p.is_file() or p.suffix.lower() not in _TEXT_SUFFIXES:
            continue
        parts = p.relative_to(root).parts
        if any(x in _SKIP_DIRS for x in parts[:-1]):
            continue
        out.append(p)
    return out


def build_package_digest(
    *,
    package_id: str,
    paper_root: Path | str,
    paper_stem: str = "",
    max_total_chars: int = DEFAULT_MAX_TOTAL_CHARS,
    section_chars: int = DEFAULT_SECTION_CHARS,
    lead_chars: int = DEFAULT_LEAD_CHARS,
    math_excerpt_chars: int = DEFAULT_MATH_EXCERPT,
    carrier_port: PaperCarrierPort | None = None,
) -> PackageDigest:
    if not package_id.strip():
        raise ValueError("package_id required")
    if max_total_chars < 200:
        raise ValueError("max_total_chars must be >= 200")
    root = Path(paper_root).resolve()
    if not root.is_dir():
        raise ValueError(f"not a directory: {root}")
    stem = paper_stem.strip() or root.name
    port = carrier_port or get_paper_carrier_port()
    th = port.compute_tree_hash(root)
    chunks: list[DigestChunk] = []
    used = 0
    truncated = False

    def try_add(kind: str, title: str, text: str, path: str) -> bool:
        nonlocal used, truncated
        text = _collapse(text)
        if not text:
            return True
        room = max_total_chars - used
        if room <= 0:
            truncated = True
            return False
        if len(text) > room:
            text = text[:room]
            truncated = True
        chunks.append(
            DigestChunk(
                kind=kind, title=title[:200], text=text, path=path, char_count=len(text)
            )
        )
        used += len(text)
        return not truncated

    files = _iter_files(root)
    if files:
        first = files[0]
        rel = first.relative_to(root).as_posix()
        try:
            text = first.read_text(encoding="utf-8")
        except (OSError, UnicodeDecodeError):
            text = ""
        if text:
            body = re.sub(r"^---\n.*?\n---\n", "", text, count=1, flags=re.DOTALL)
            try_add("lead", "package_lead", _collapse(body)[:lead_chars], rel)
            for m in _HEADING.finditer(text):
                if not try_add(
                    "section",
                    m.group(2).strip(),
                    _paragraph_after(text, m.end(), section_chars),
                    rel,
                ):
                    break

    if used < max_total_chars:
        for n in extract_package_skeleton(root):
            if n.kind.startswith("math") or n.kind.startswith("env_"):
                if not try_add("math", n.kind, n.text[:math_excerpt_chars], n.path):
                    break
            elif n.kind == "claim_row":
                if not try_add("claim", "claim_row", n.text[:200], n.path):
                    break

    h = hashlib.sha256()
    h.update(th.encode("ascii") + b"\n")
    for c in chunks:
        h.update(
            c.kind.encode() + b"\0" + c.title.encode() + b"\0" + c.text.encode() + b"\n"
        )
    return PackageDigest(
        package_id=package_id.strip(),
        paper_stem=stem,
        paper_root=str(root),
        tree_sha256=th,
        digest_sha256=h.hexdigest(),
        chunks=chunks,
        total_chars=used,
        max_total_chars=max_total_chars,
        truncated=truncated,
    )
