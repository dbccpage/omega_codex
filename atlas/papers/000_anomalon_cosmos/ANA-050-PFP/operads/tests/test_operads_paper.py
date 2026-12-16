"""Zero-mock verification tests for the canonical Paper 008 operads package.

AuthorityEffect: None.
"""

from __future__ import annotations

import hashlib
import json
import pathlib
import re
from urllib.parse import unquote, urlsplit

REPO_ROOT = pathlib.Path(__file__).resolve().parents[5]
PAPER_DIR = pathlib.Path(__file__).resolve().parents[1]
PAPER_PATH = PAPER_DIR / "paper.md"
LEDGER_PATH = PAPER_DIR / "paper_claim_ledger.md"
PROVENANCE_PATH = PAPER_DIR / "docs" / "source_provenance.json"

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
_CLAIM_ROW_RE = re.compile(r"^\|\s*`([A-Za-z0-9-]+)`\s*\|", re.MULTILINE)
_BACKTICK_PATH_RE = re.compile(
    r"`((?:experiments|code|atlas|fm)/[A-Za-z0-9_./-]+(?:\.(?:lean|py|rs|json|md|yaml|toml)|/))`"
)


def test_claim_ledger_ids_and_baseline_witnesses_exist() -> None:
    paper_text = PAPER_PATH.read_text(encoding="utf-8")
    ledger_text = LEDGER_PATH.read_text(encoding="utf-8")

    claim_ids = _CLAIM_ROW_RE.findall(ledger_text)
    expected_ids = (
        [f"OP-{i:02d}" for i in range(1, 13)]
        + ["OP-13a", "OP-13b"]
        + [f"OP-{i:02d}" for i in range(14, 22)]
        + ["SW-01", "SW-02"]
        + [f"WOL-OP-{i:02d}" for i in range(1, 6)]
        + [f"OP-{i:02d}" for i in range(22, 25)]
    )
    assert claim_ids == expected_ids

    for cid in claim_ids:
        assert cid in paper_text, f"claim {cid} missing from paper.md"

    # Every file/directory path in columns 5 ('Verified Baseline Witness') and 6 ('Consolidated Target') must exist on disk.
    for line in ledger_text.splitlines():
        if not line.startswith("| `"):
            continue
        cols = [c.strip() for c in line.split("|")]
        if len(cols) < 7:
            continue
        for col_idx, col_label in ((5, "baseline witness"), (6, "consolidated target")):
            for rel_path in _BACKTICK_PATH_RE.findall(cols[col_idx]):
                assert (REPO_ROOT / rel_path).exists(), f"missing {col_label} path: {rel_path}"


def test_source_provenance_hashes_match_disk() -> None:
    prov = json.loads(PROVENANCE_PATH.read_text(encoding="utf-8"))
    assert prov["authority_effect"] == "None"
    assert prov["genesis_effect"] == "None"
    assert len(prov["sources"]) >= 5
    for entry in prov["sources"]:
        target = REPO_ROOT / entry["path"]
        assert target.is_file(), f"missing provenance source: {entry['path']}"
        raw = target.read_bytes().replace(b"\r\n", b"\n")
        assert len(raw) == entry["bytes"], f"byte size mismatch for {entry['path']}"
        assert hashlib.sha256(raw).hexdigest() == entry["sha256"], f"sha256 mismatch for {entry['path']}"


def test_markdown_local_links_resolve_on_disk() -> None:
    md_files = sorted(PAPER_DIR.rglob("*.md"))
    assert len(md_files) >= 4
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
    checked_files = sorted(PAPER_DIR.rglob("*.md")) + [PROVENANCE_PATH]
    for path in checked_files:
        raw = path.read_text(encoding="utf-8")
        assert _PLACEHOLDER_TOKEN not in raw, f"placeholder token found in {path.name}"
        lower = raw.lower()
        assert _RETIRED_TERM not in lower, f"retired term found in {path.name}"
        for word in _FORBIDDEN_HYPE:
            pattern = r"\b" + re.escape(word) + r"\b"
            assert not re.search(pattern, lower), f"forbidden hype word {word!r} in {path.name}"
