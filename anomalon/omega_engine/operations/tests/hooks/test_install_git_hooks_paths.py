"""Hook installer citations resolve, and missing hook files prevent installation."""

from __future__ import annotations

import os
import re
import shutil
import subprocess
from pathlib import Path

import pytest

ROOT = Path(__file__).resolve().parents[5]
HOOKS = ROOT / "anomalon/omega_engine/operations/infrastructure/git_hooks"
POWERSHELL_INSTALLER = (
    "anomalon/omega_engine/operations/infrastructure/git_hooks/install_git_hooks.ps1"
)
_PATH = re.compile(r"[A-Za-z0-9_./-]+/[A-Za-z0-9_.-]+\.(?:ps1|sh)")


def _leading_comment(path: Path) -> str:
    lines = []
    for line in path.read_text(encoding="utf-8").splitlines():
        if not line.startswith("#"):
            break
        lines.append(line)
    return "\n".join(lines)


def test_installer_comments_name_existing_files() -> None:
    assert POWERSHELL_INSTALLER in _PATH.findall(
        _leading_comment(HOOKS / "install_git_hooks.sh")
    )
    cited = sorted(
        {
            match
            for name in ("install_git_hooks.sh", "install_git_hooks.ps1")
            for match in _PATH.findall(_leading_comment(HOOKS / name))
        }
    )
    missing = [p for p in cited if not (ROOT / p).is_file()]
    assert missing == []


@pytest.mark.parametrize(
    "shell",
    [
        "sh",
        pytest.param(
            "pwsh",
            marks=pytest.mark.skipif(shutil.which("pwsh") is None, reason="PowerShell unavailable"),
        ),
    ],
)
def test_installer_refuses_missing_pre_push_without_changing_git_config(
    tmp_path: Path, shell: str
) -> None:
    git = shutil.which("git")
    assert git, "Git is required for the hook installer tests"
    if shell == "sh" and os.name == "nt":
        git_root = Path(git).resolve().parents[1]
        interpreter = git_root / "bin" / "sh.exe"
        assert interpreter.is_file(), f"Git for Windows shell missing: {interpreter}"
        command = [str(interpreter), (HOOKS / "install_git_hooks.sh").as_posix()]
    elif shell == "sh":
        interpreter = shutil.which("sh")
        assert interpreter, "A POSIX shell is required for the hook installer tests"
        command = [interpreter, str(HOOKS / "install_git_hooks.sh")]
    else:
        interpreter = shutil.which("pwsh")
        assert interpreter, "PowerShell is required for the hook installer tests"
        command = [
            interpreter,
            "-NoProfile",
            "-NonInteractive",
            "-File",
            str(ROOT / POWERSHELL_INSTALLER),
        ]

    def run_git(*args: str) -> None:
        subprocess.run(
            [git, *args], cwd=tmp_path, check=True, capture_output=True, timeout=30
        )

    run_git("init", "--quiet")
    run_git("config", "--local", "core.hooksPath", "existing-hooks")
    config = tmp_path / ".git" / "config"
    before = config.read_bytes()
    fixture_hooks = tmp_path / ".githooks"
    fixture_hooks.mkdir()
    for name in ("commit-msg", "pre-commit", "prepare-commit-msg"):
        (fixture_hooks / name).touch()

    result = subprocess.run(
        command, cwd=tmp_path, capture_output=True, text=True, timeout=30
    )

    assert result.returncode == 1, result.stdout + result.stderr
    assert re.search(
        r"BLOCKED -- tracked hook\(s\) missing from \.githooks/: pre-push(?:\.|\s|$)",
        result.stderr,
    ), result.stderr
    assert config.read_bytes() == before
