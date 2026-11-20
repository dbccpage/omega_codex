"""Check immutable Codex source resolution and its failure boundaries."""

import hashlib
import json
from pathlib import Path
import subprocess
import sys

import pytest


sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from codex_derivation_sources import MANIFEST, link_moved_sources, read_source  # noqa: E402


SOURCE = "dag/derivations/01_pregenesis/checks/fixture.py"
DEST = SOURCE + ".txt"
CONTENT = b"def witness():\r\n    return True\r\n"


def git(repo, *args):
    return subprocess.check_output(["git", "-C", str(repo), *args]).decode().strip()


@pytest.fixture
def fixture(tmp_path, monkeypatch):
    codex = tmp_path / "codex"
    codex.mkdir()
    git(codex, "init", "-q")
    (codex / ".gitattributes").write_text("* -text\n", encoding="utf-8")
    target = codex / DEST
    target.parent.mkdir(parents=True)
    target.write_bytes(CONTENT)
    git(codex, "add", "--", ".gitattributes", DEST)
    git(codex, "-c", "user.name=Fixture", "-c", "user.email=fixture@example.invalid",
        "-c", "commit.gpgsign=false", "commit", "-qm", "fixture")
    root = tmp_path / "tfqm"
    path = root / MANIFEST
    path.parent.mkdir(parents=True)
    data = {
        "schema_version": 1,
        "destination_repository": "dbccpage/omega_codex",
        "destination_commit": git(codex, "rev-parse", "HEAD"),
        "files": [{
            "source_path": SOURCE,
            "destination_path": DEST,
            "blob_sha1": git(codex, "rev-parse", f"HEAD:{DEST}"),
            "sha256": hashlib.sha256(CONTENT).hexdigest(),
        }],
    }
    path.write_text(json.dumps(data), encoding="utf-8")
    monkeypatch.setenv("TFQM_CODEX_REPO", str(codex))
    return root, path, data, target


def test_reads_commit_bytes_and_preserves_link_anchor(fixture):
    root, _, data, target = fixture
    target.write_bytes(b"dirty checkout")
    assert read_source(root, SOURCE) == CONTENT
    assert read_source(root, SOURCE.replace("fixture", "missing")) is None
    text = "[fixture](../01_pregenesis/checks/fixture.py#L1-L2)"
    result = link_moved_sources(root, "dag/derivations/elsewhere/note.md", text)
    assert result == f"[fixture](https://github.com/dbccpage/omega_codex/blob/{data['destination_commit']}/{DEST}#L1-L2)"


def test_missing_checkout_fails(fixture, monkeypatch):
    root, _, _, _ = fixture
    monkeypatch.delenv("TFQM_CODEX_REPO")
    with pytest.raises(RuntimeError, match="Set TFQM_CODEX_REPO"):
        read_source(root, SOURCE)


@pytest.mark.parametrize("sha,symptom", [("bad-pin", "missing pinned Codex blob"), ("wrong-hash", "hash mismatch")])
def test_missing_pin_or_wrong_bytes_fail(fixture, sha, symptom):
    root, path, data, _ = fixture
    if sha == "bad-pin":
        data["destination_commit"] = "1" * 40
    else:
        data["files"][0]["sha256"] = "1" * 64
    path.write_text(json.dumps(data), encoding="utf-8")
    with pytest.raises(RuntimeError, match=symptom):
        read_source(root, SOURCE)
