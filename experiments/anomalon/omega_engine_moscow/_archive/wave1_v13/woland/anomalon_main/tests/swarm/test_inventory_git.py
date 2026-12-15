"""Pin resolution must read the declared Git tree even when working files differ."""

from __future__ import annotations

import subprocess
from pathlib import Path

import pytest


def _git(root: Path, *args: str) -> str:
    return subprocess.run(
        ["git", "-C", str(root), *args], check=True, capture_output=True,
        encoding="utf-8", timeout=15,
    ).stdout.strip()


@pytest.fixture
def local_tree(tmp_path):
    _git(tmp_path, "init", "--quiet")
    artifact = tmp_path / "terms.md"
    artifact.write_bytes(b"checked terms\n")
    _git(tmp_path, "add", "--", "terms.md")
    _git(tmp_path, "-c", "user.name=Fixture", "-c", "user.email=fixture@invalid",
         "-c", "commit.gpgSign=false", "commit", "--quiet", "-m", "fixed terms")
    revision = _git(tmp_path, "rev-parse", "HEAD")
    oid = _git(tmp_path, "rev-parse", "HEAD:terms.md")
    artifact.write_bytes(b"uncommitted replacement\n")
    return tmp_path, revision, oid


def test_pin_reads_declared_commit_and_original_blob(local_tree, monkeypatch):
    from omega_engine_woland.tools.inventory_git import read_blobs

    root, revision, expected_oid = local_tree
    monkeypatch.setenv("GIT_DIR", str(root / "not-this-repo"))
    blob = read_blobs(root, revision, ["terms.md"])["terms.md"]
    assert (blob.oid, blob.data, blob.text) == (expected_oid, b"checked terms\n", "checked terms\n")


def test_pin_refuses_missing_object_and_mutable_revision(local_tree):
    from omega_engine_woland.tools.inventory_git import read_blobs

    root, revision, _ = local_tree
    with pytest.raises(ValueError, match="missing Git blob"):
        read_blobs(root, revision, ["absent.md"])
    with pytest.raises(ValueError, match="full commit"):
        read_blobs(root, "HEAD", ["terms.md"])


def test_pin_requires_a_commit_and_an_in_tree_path(local_tree):
    from omega_engine_woland.tools.inventory_git import read_blobs

    root, _, blob_oid = local_tree
    with pytest.raises(ValueError, match="not a commit"):
        read_blobs(root, blob_oid, ["terms.md"])
    with pytest.raises(ValueError, match="repository-relative path"):
        read_blobs(root, blob_oid, ["../terms.md"])


def test_missing_blob_with_spaces_identifies_the_missing_path(local_tree):
    from omega_engine_woland.tools.inventory_git import read_blobs

    root, revision, _ = local_tree
    with pytest.raises(ValueError, match="missing Git blob .*:missing file.md"):
        read_blobs(root, revision, ["missing file.md"])
