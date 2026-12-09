"""Tests for the infrastructure committed-byte git reader.

AuthorityEffect: None.
"""

from pathlib import Path

import pytest

from anomalon.omega_engine.operations.domain.cicd.packet_gate import main as packet_gate_main
from anomalon.omega_engine.operations.infrastructure.cicd.committed_byte_git_reader import (
    compute_committed_blob_sha256,
    get_committed_blob_bytes,
)

REPO_ROOT = Path(__file__).resolve().parents[3]
COMMITTED_PATH = "README.md"


def test_get_committed_blob_bytes_success():
    data = get_committed_blob_bytes(REPO_ROOT, "HEAD", COMMITTED_PATH)
    assert isinstance(data, bytes)
    assert len(data) > 0


def test_compute_committed_blob_sha256_success():
    digest = compute_committed_blob_sha256(REPO_ROOT, "HEAD", COMMITTED_PATH)
    assert isinstance(digest, str)
    assert len(digest) == 64


def test_get_committed_blob_bytes_not_found():
    with pytest.raises(FileNotFoundError) as exc_info:
        get_committed_blob_bytes(REPO_ROOT, "HEAD", "non_existent_file_xyz_12345.md")
    assert "COMMITTED_BLOB_NOT_FOUND" in str(exc_info.value)


def test_packet_gate_infrastructure_failure_is_not_admitted(monkeypatch, capsys):
    """A git/infrastructure failure must not admit the commit."""
    monkeypatch.delenv("OMEGA_SKIP_PACKET_GATE", raising=False)

    class UnavailableGit:
        def show_toplevel(self) -> str:
            raise OSError("git missing")

        def read_staged_paths(self, repo_root: Path) -> list[str]:
            raise OSError("git missing")

    monkeypatch.setattr(
        "anomalon.omega_engine.operations.domain.cicd.packet_gate.get_git_staged_paths_port",
        lambda: UnavailableGit(),
    )
    code = packet_gate_main()
    captured = capsys.readouterr()
    assert code != 0
    assert "OPEN" not in captured.err
    assert "CLOSED" in captured.err
