"""Live four-host law/register byte contract (PR 174 repair).

INVARIANT: the four copies of `_shared/test_quality_law.md` are one UTF-8 LF
blob; the four copies of `ooutwire/proposed_skills_register.md` are one UTF-8
LF blob; every `sha256` hex cited in the register is a full lowercase 64-hex
digest of the live law blob; the law does not present `pytest.skip` as a
Python-legal skip.

BREAK: a CR byte in any of the eight files, a truncated digest citation, or
restoring the pytest.skip blessing next to Rust #[ignore].

WITNESS: `path.read_bytes()` on the live trees (not fixtures); hashlib.sha256
of those bytes; substring absence of the skip blessing.

MUTATION: inject one CR into a live register copy and this module goes red.
"""
from __future__ import annotations

import hashlib
import re
from pathlib import Path

HOST_SKILL_ROOTS = (
    ".agents/skills",
    ".claude/skills",
    ".codex/skills",
)
LAW_REL = Path("_shared") / "test_quality_law.md"
REGISTER_REL = Path("ooutwire") / "proposed_skills_register.md"
SHA256_CITATION = re.compile(r"sha256\s+`([0-9a-fA-F]+)`")
SKIP_BLESSING = "or `pytest.skip`"
REPO = Path(__file__).resolve().parents[3]


def _live_bytes(rel: Path) -> list[tuple[str, Path, bytes]]:
    rows: list[tuple[str, Path, bytes]] = []
    for host in HOST_SKILL_ROOTS:
        path = REPO / host / rel
        assert path.is_file(), f"live four-host file missing: {path}"
        rows.append((host, path, path.read_bytes()))
    return rows


def test_four_host_law_and_register_are_lf_utf8_without_bom() -> None:
    for rel in (LAW_REL, REGISTER_REL):
        for host, path, data in _live_bytes(rel):
            assert not data.startswith(b"\xef\xbb\xbf"), f"BOM in {path}"
            assert data.count(b"\r") == 0, f"CR bytes in {path} host={host}"
            data.decode("utf-8")


def test_four_host_law_copies_are_byte_identical() -> None:
    blobs = [data for _, _, data in _live_bytes(LAW_REL)]
    assert blobs[1:] == blobs[:-1]


def test_four_host_register_copies_are_byte_identical() -> None:
    blobs = [data for _, _, data in _live_bytes(REGISTER_REL)]
    assert blobs[1:] == blobs[:-1]


def test_register_sha256_citations_are_full_lowercase_and_match_live_law() -> None:
    law = _live_bytes(LAW_REL)[0][2]
    register_text = _live_bytes(REGISTER_REL)[0][2].decode("utf-8")
    law_digest = hashlib.sha256(law).hexdigest()
    citations = SHA256_CITATION.findall(register_text)
    assert citations, "register must cite a sha256 digest next to the law"
    for cited in citations:
        assert cited == cited.lower(), f"digest is not lowercase: {cited}"
        assert len(cited) == 64, f"digest is not 64 hex: {cited}"
        assert cited == law_digest, (
            f"cited {cited} != hashlib.sha256(live law).hexdigest() {law_digest}"
        )


def test_law_does_not_present_pytest_skip_as_python_legal_skip() -> None:
    text = _live_bytes(LAW_REL)[0][2].decode("utf-8")
    assert SKIP_BLESSING not in text
    assert "`pytest.skip` allowance" not in text
    assert "suite stays green" not in text
    assert "Invert this test when the gap closes" not in text
    assert "FAILS THE SESSION" in text
    assert "banned Python outcomes" in text
