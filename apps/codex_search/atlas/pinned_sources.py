"""Map original Atlas local links onto the pinned GitHub tree.

The published Atlas HTML is copied unchanged. Its readers still address
repository files as ``../dag/...``, ``../lean4/...``, and ``../lean-toolchain``.
Those paths are not copied into the site. Local serving and the Vercel
middleware both send them to the blob URL for the edition commit.
"""

from __future__ import annotations

import re
from urllib.parse import quote

_COMMIT = re.compile(r"[0-9a-f]{40}")
_EXACT = frozenset({"lean-toolchain"})
_PREFIXES = ("dag/", "lean4/", "fm/", "code/")


def pinned_github_blob_url(commit: str, repo_path: str) -> str | None:
    """Return the pinned blob URL, or None when the path is not a reader link."""
    if not _COMMIT.fullmatch(commit):
        return None
    if not repo_path or repo_path.startswith(("/", "\\")) or "\\" in repo_path:
        return None
    if any(ord(ch) < 32 or ch in "?#" for ch in repo_path):
        return None
    parts = repo_path.split("/")
    if any(part in ("", ".", "..") for part in parts):
        return None
    if repo_path not in _EXACT and not repo_path.startswith(_PREFIXES):
        return None
    encoded = "/".join(quote(part, safe="-_.!~*'()") for part in parts)
    return f"https://github.com/dbccpage/omega_codex/blob/{commit}/{encoded}"


def pilot_reader_links(commit: str, claim_id: str) -> dict[str, str]:
    """Site-root links for one pilot page and its three sibling exports."""
    stem = claim_id.lower().replace("-", "_")
    directory = f"./pilot/editions/{commit}"
    return {
        "id": claim_id,
        "href": f"{directory}/{stem}.html",
        "markdown_href": f"{directory}/{stem}.md",
        "json_href": f"{directory}/{stem}.export.json",
        "bibtex_href": f"{directory}/{stem}.bib",
    }
