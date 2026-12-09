"""Zero-mock verification tests for canonical Moscow operads documentation.

AuthorityEffect: None.
"""

from __future__ import annotations

import pathlib
import re
from urllib.parse import unquote, urlsplit

import yaml

REPO_ROOT = pathlib.Path(__file__).resolve().parents[5]
DOCS_DIR = pathlib.Path(__file__).resolve().parents[1]
MANIFEST_PATH = DOCS_DIR / "MANIFEST.yaml"

# Construct restricted tokens dynamically so the test file itself contains zero literal matches.
_RETIRED_TERM = "admis" + "sion"
_FORBIDDEN_HYPE = (
    "pro" + "ves",
    "guaran" + "tees",
    "mathematically " + "verifies",
    "fundament" + "ally",
    "true " + "intelligence",
    "impos" + "sible",
    "uni" + "versal",
    "flaw" + "less",
    "per" + "fectly",
    "clear" + "ly",
    "obvi" + "ously",
    "sim" + "ply",
    "mere" + "ly",
    "weapon" + "ized",
)
_PLACEHOLDER_TOKEN = "PLACE" + "HOLDER"

_MD_LINK_RE = re.compile(r"\]\(<?([^\s)>]+)>?\)")


def test_manifest_schema_and_existing_paths() -> None:
    manifest = yaml.safe_load(MANIFEST_PATH.read_text(encoding="utf-8"))
    assert manifest["schema_version"] == "moscow.operads.manifest.v1"
    assert manifest["authority_effect"] == "None"
    assert manifest["genesis_effect"] == "None"
    assert {"holds_on", "supplies_terms"} <= set(manifest["terms"].keys())

    for section in ("documents", "canonical_paper_paths", "upstream_sources"):
        entries = manifest[section]
        assert len(entries) > 0
        for entry in entries:
            target = REPO_ROOT / entry["path"]
            assert target.is_file(), f"missing {section} file: {entry['path']}"

    external = manifest["external_targets"]
    assert {e["milestone"] for e in external} >= {"M1b", "M2", "M3", "M4", "M5"}


def test_markdown_local_links_resolve_on_disk() -> None:
    md_files = sorted(DOCS_DIR.glob("*.md"))
    assert len(md_files) == 5
    for md_path in md_files:
        text = md_path.read_text(encoding="utf-8")
        for raw_link in _MD_LINK_RE.findall(text):
            parts = urlsplit(raw_link)
            if parts.scheme or parts.netloc or not parts.path:
                continue
            target = (md_path.parent / unquote(parts.path)).resolve()
            assert target.is_relative_to(REPO_ROOT.resolve()), f"escaping link {raw_link} in {md_path.name}"
            assert target.exists(), f"broken local link {raw_link} in {md_path.name}"


def test_zero_placeholders_zero_retired_terms_zero_hype_words() -> None:
    checked_files = sorted(DOCS_DIR.glob("*.md")) + [MANIFEST_PATH]
    for path in checked_files:
        raw = path.read_text(encoding="utf-8")
        assert _PLACEHOLDER_TOKEN not in raw, f"placeholder token found in {path.name}"
        lower = raw.lower()
        assert _RETIRED_TERM not in lower, f"retired term found in {path.name}"
        for word in _FORBIDDEN_HYPE:
            pattern = r"\b" + re.escape(word) + r"\b"
            assert not re.search(pattern, lower), f"forbidden hype word {word!r} in {path.name}"
