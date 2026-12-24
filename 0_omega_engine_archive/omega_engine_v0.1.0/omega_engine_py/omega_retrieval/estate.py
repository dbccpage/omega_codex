"""Estate registry, locus extraction, and estate-root path binding.

STORY-001-003 -- the security story. The previous implementation confined a URI
to REPO_ROOT but NOT to the estate root, and guarded the staleness check with
`if want:` so an EMPTY content_digest skipped verification entirely. A poisoned
index cache (gitignored, therefore not review-protected) could redirect one
estate at any repo-local file. Reproduced 2026-07-28: requesting `library`
returned `omega_engine_py/tools/fsr.py`, 9088 bytes, with DISCOVERY_OK.
"""

from __future__ import annotations

import os
import re
from pathlib import Path
from typing import Any, Dict, List, Optional

import yaml

from . import digest as _digest

REPO_ROOT = Path(__file__).resolve().parents[2]

ESTATES: Dict[str, Dict[str, str]] = {
    "library": {"root": "omega_engine/research/library", "kind": "docs"},
    "archive": {"root": "omega_engine/research/_archive", "kind": "docs"},
    "published": {"root": "omega_engine/research/published", "kind": "docs"},
    "encyclopedia": {"root": "omega_engine/research/encyclopedia", "kind": "docs"},
    "skills": {"root": ".claude/skills", "kind": "skill"},
    "agents": {"root": ".agents/agents", "kind": "agent"},
    "code-py": {"root": "omega_engine_py", "kind": "code"},
    "code-rs": {"root": "omega_engine/crates", "kind": "code"},
}

EXTS = {"docs": (".md",), "skill": (".md",), "agent": (".md",), "code": (".py", ".rs")}

STOPWORDS = {
    "the",
    "a",
    "an",
    "of",
    "to",
    "in",
    "on",
    "for",
    "and",
    "or",
    "is",
    "are",
    "with",
    "how",
    "what",
    "which",
    "my",
    "me",
    "using",
    "use",
    "via",
    "by",
    "do",
    "does",
    "can",
    "find",
    "get",
    "that",
    "this",
    "it",
    "as",
    "at",
    "be",
}


class EstateRefusal(Exception):
    """Typed refusal. Never a silent skip."""

    def __init__(self, code: str, detail: str) -> None:
        super().__init__(f"{code}: {detail}")
        self.code = code
        self.detail = detail


def estate_root(estate: str) -> Path:
    if estate not in ESTATES:
        raise EstateRefusal("SCHEMA_INVALID", f"unknown estate {estate!r}")
    return (REPO_ROOT / ESTATES[estate]["root"]).resolve()


def resolve_in_estate(uri: str, estate: str) -> Path:
    """Resolve a persisted URI strictly inside the DECLARED ESTATE ROOT, or refuse.

    The index cache is a gitignored on-disk file, so its URIs are untrusted input.
    Containment is checked against the estate root -- not merely REPO_ROOT, which
    is what allowed one estate to serve another estate's files.
    """
    if not uri or "\x00" in uri:
        raise EstateRefusal("ROUTE_INVALID", "empty or NUL-bearing uri")
    candidate = Path(uri)
    if candidate.is_absolute() or candidate.drive or candidate.root:
        raise EstateRefusal("ROUTE_INVALID", f"absolute path discards the root: {uri}")
    root = estate_root(estate)
    try:
        # resolve() first, so symlink escapes are caught by the containment test.
        resolved = (REPO_ROOT / candidate).resolve()
    except Exception as exc:
        raise EstateRefusal(
            "ROUTE_INVALID", f"unresolvable: {type(exc).__name__}"
        ) from exc
    if resolved != root and root not in resolved.parents:
        raise EstateRefusal(
            "ROUTE_INVALID",
            f"locus escapes estate {estate!r} root ({ESTATES[estate]['root']}): {uri}",
        )
    return resolved


def verify_locus_digest(path: Path, expected: str) -> None:
    """A missing/empty digest is a REFUSAL, never a bypass.

    Absence of evidence must not read as evidence of freshness.
    """
    if not expected:
        raise EstateRefusal(
            "RECEIPT_INVALID", f"locus carries no content_digest: {path}"
        )
    try:
        actual = _digest.locus_digest(path.read_bytes())
    except Exception as exc:
        raise EstateRefusal(
            "MANIFEST_PARSE_ERROR", f"{type(exc).__name__}: {path}"
        ) from exc
    if actual != expected:
        raise EstateRefusal("STALE_INDEX", f"content moved since indexing: {path}")


# ---------------------------------------------------------------- extraction
def tokenize(s: str) -> List[str]:
    return [
        t
        for t in re.split(r"[^a-z0-9]+", s.lower())
        if t and t not in STOPWORDS and len(t) > 2
    ]


def _frontmatter(text: str, suffix: str) -> Dict[str, Any]:
    blocks: List[str] = []
    if suffix == ".md":
        m = re.match(r"^---[ \t]*\w*[ \t]*\n(.*?)\n---", text, re.DOTALL)
        if m:
            blocks.append(m.group(1))
    elif suffix == ".py":
        m = re.search(r'"""\s*---\s*(.*?)\s*---\s*"""', text, re.DOTALL)
        if m:
            blocks.append(m.group(1))
    elif suffix == ".rs":
        doc = "\n".join(
            l.lstrip("!/ ").strip() for l in text.splitlines() if l.startswith("//!")
        )
        m = re.search(r"---\s*(.*?)\s*---", doc, re.DOTALL)
        if m:
            blocks.append(m.group(1))
    for b in blocks:
        try:
            data = yaml.safe_load(b)
            if isinstance(data, dict):
                return data
        except Exception:
            continue
    return {}


def _flatten(value: Any) -> List[str]:
    out: List[str] = []
    if isinstance(value, str):
        out.extend(tokenize(value))
    elif isinstance(value, list):
        for v in value:
            out.extend(_flatten(v))
    elif isinstance(value, dict):
        for v in value.values():
            out.extend(_flatten(v))
    return out


def _code_symbols(suffix: str, text: str) -> List[str]:
    if suffix == ".py":
        pat = r"^\s*(?:def|class)\s+([A-Za-z_]\w*)"
    else:
        pat = r"^\s*(?:pub\s+)?(?:async\s+)?(?:fn|struct|enum|trait|impl)\s+([A-Za-z_]\w*)"
    out: List[str] = []
    for m in re.finditer(pat, text, re.MULTILINE):
        out.extend(tokenize(re.sub(r"([a-z0-9])([A-Z])", r"\1 \2", m.group(1))))
    return out


def extract_locus(path: Path, kind: str) -> Optional[Dict[str, Any]]:
    try:
        raw = path.read_bytes()
    except Exception:
        return None
    text = raw.decode("utf-8", errors="ignore")
    if not text.strip():
        return None

    uri = path.relative_to(REPO_ROOT).as_posix()
    manifest = _frontmatter(text, path.suffix)
    facets: List[str] = []
    for seg in path.relative_to(REPO_ROOT).parts[:-1]:
        facets.extend(tokenize(seg))
    facets.extend(tokenize(path.stem))

    title = path.stem.replace("_", " ").strip()
    if path.suffix == ".md":
        for line in text.splitlines():
            if line.startswith("# "):
                title = line.lstrip("# ").strip()
                break

    if kind == "code":
        facets.extend(_code_symbols(path.suffix, text))
    else:
        for key in (
            "tags",
            "families",
            "category",
            "concepts",
            "packet_type",
            "logic_system",
            "name",
            "title",
            "description",
            "carrier",
        ):
            if key in manifest:
                facets.extend(_flatten(manifest[key]))
    facets.extend(tokenize(title))

    seen: set = set()
    facets = [f for f in facets if not (f in seen or seen.add(f))]
    return {
        "uri": uri,
        "title": title[:120],
        "facets": facets,
        "kind": kind,
        "content_digest": _digest.locus_digest(raw),
        "lines": text.count("\n") + 1,
    }


def scan_estate(estate: str) -> List[Dict[str, Any]]:
    root = estate_root(estate)
    kind = ESTATES[estate]["kind"]
    exts = EXTS[kind]
    loci: List[Dict[str, Any]] = []
    for dirpath, dirnames, files in os.walk(root):
        dirnames[:] = [
            d
            for d in dirnames
            if d
            not in {
                ".git",
                "target",
                "node_modules",
                "__pycache__",
                ".lake",
                "_fsr_index",
            }
        ]
        for f in files:
            if f.endswith(exts):
                loc = extract_locus(Path(dirpath) / f, kind)
                if loc:
                    loci.append(loc)
    loci.sort(key=lambda x: x["uri"])
    return loci
