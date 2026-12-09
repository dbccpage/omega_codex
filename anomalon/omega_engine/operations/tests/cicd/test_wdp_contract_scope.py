"""Git mutation controls for WDP scope; the frozen baseline is never refreshed."""

import subprocess
from pathlib import Path

import pytest

from anomalon.omega_engine.operations.use_cases.cicd.wdp_contract_scope import PAPER, unchanged_paper_tree


def git(root: Path, *args: str) -> str:
    return subprocess.check_output(["git", "-C", str(root), *args], stderr=subprocess.PIPE).decode().strip()


@pytest.fixture
def repo(tmp_path):
    git(tmp_path, "init")
    git(tmp_path, "config", "user.name", "Scope test")
    git(tmp_path, "config", "user.email", "scope@example.invalid")
    paper = tmp_path / PAPER
    (paper / "manifests").mkdir(parents=True)
    (paper / "paper.md").write_text("original\n", encoding="utf-8")
    (paper / "manifests/paper_contract.baseline.json").write_text("frozen\n", encoding="utf-8")
    git(tmp_path, "add", ".")
    git(tmp_path, "commit", "-m", "base")
    return tmp_path, git(tmp_path, "rev-parse", "HEAD")


def commit(root):
    git(root, "add", "-A")
    git(root, "commit", "-m", "candidate")


def test_unrelated_changes_skip_comparison_without_claiming_baseline_match(repo):
    root, base = repo
    (root / "other.txt").write_text("unrelated", encoding="utf-8")
    commit(root)
    assert unchanged_paper_tree(root, base)


@pytest.mark.parametrize("path", ["paper.md", "manifests/paper_contract.baseline.json", "code/checker.py", "evidence/receipt.json"])
def test_any_paper_change_requires_strict_comparison(repo, path):
    root, base = repo
    target = root / PAPER / path
    target.parent.mkdir(parents=True, exist_ok=True)
    target.write_text("changed", encoding="utf-8")
    commit(root)
    assert not unchanged_paper_tree(root, base)


def test_deleted_paper_requires_strict_comparison(repo):
    root, base = repo
    git(root, "rm", "-r", "--", PAPER)
    git(root, "commit", "-m", "deleted")
    assert not unchanged_paper_tree(root, base)


def test_invalid_trusted_base_refuses(repo):
    root, _ = repo
    with pytest.raises(subprocess.CalledProcessError):
        unchanged_paper_tree(root, "missing-base")
