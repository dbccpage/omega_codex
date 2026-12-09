"""The v1 contract pre-push gate fails closed when it cannot validate."""

from __future__ import annotations

import os
import shutil
import subprocess
from pathlib import Path

import pytest

ROOT = Path(__file__).resolve().parents[5]
HOOKS = ROOT / "anomalon/omega_engine/operations/infrastructure/git_hooks"
GATE_SH = HOOKS / "v1_contract_gate.sh"
GATE_PS1 = HOOKS / "v1_contract_gate.ps1"
SH = shutil.which("sh")
GIT = shutil.which("git")
PWSH = shutil.which("pwsh")


def _run(gate: list[str], tmp_path: Path, cwd: Path, **extra: str) -> subprocess.CompletedProcess[str]:
    assert GIT is not None
    bindir = tmp_path / "bin"
    bindir.mkdir(exist_ok=True)
    if os.name == "nt":
        # Git for Windows locates its helpers relative to its installed executable.
        # A symlink in an otherwise empty directory breaks that lookup.
        git_path = str(Path(GIT).parent)
    else:
        if not (bindir / "git").exists():
            os.symlink(GIT, bindir / "git")
        git_path = str(bindir)
    assert shutil.which("git", path=git_path) is not None
    assert shutil.which("cargo", path=git_path) is None
    env = {key: value for key, value in os.environ.items() if not key.startswith("GIT_")}
    env.pop("OMEGA_SKIP_V1_GATE", None)
    env.update({"PATH": git_path, "HOME": str(tmp_path), **extra})
    return subprocess.run(
        gate, cwd=cwd, env=env, check=False, capture_output=True, text=True, timeout=60
    )


def _sh() -> list[str]:
    assert SH is not None
    return [SH, str(GATE_SH)]


def _pwsh() -> list[str]:
    if PWSH is None:
        pytest.skip("pwsh not on PATH")
    return [PWSH, "-NoProfile", "-File", str(GATE_PS1)]


def _outside(tmp_path: Path) -> Path:
    outside = tmp_path / "not_a_repo"
    outside.mkdir()
    return outside


def test_v1_gate_without_cargo_is_nonzero(tmp_path: Path) -> None:
    done = _run(_sh(), tmp_path, ROOT)
    assert done.returncode == 3
    assert done.stderr.splitlines()[0].startswith("v1 gate: REFUSED CARGO_UNAVAILABLE")


def test_v1_gate_outside_a_repository_is_refused(tmp_path: Path) -> None:
    done = _run(_sh(), tmp_path, _outside(tmp_path), GIT_CEILING_DIRECTORIES=str(tmp_path))
    assert done.returncode == 1
    assert done.stderr.splitlines()[0].startswith("v1 gate: REFUSED NOT_A_REPOSITORY")


def test_operator_skip_prints_a_residual(tmp_path: Path) -> None:
    done = _run(_sh(), tmp_path, ROOT, OMEGA_SKIP_V1_GATE="1")
    assert done.returncode == 0
    assert "OMEGA_V1_GATE_RESIDUAL=SKIPPED_BY_OPERATOR" in done.stdout.splitlines()


def test_sh_gate_enters_the_workspace_directory() -> None:
    text = GATE_SH.read_text(encoding="utf-8")
    assert text.count('cd "$repo_root/omega_engine/crates_rs"') == 1
    assert (ROOT / "omega_engine/crates_rs/Cargo.toml").is_file()


def test_ps1_gate_without_cargo_is_nonzero(tmp_path: Path) -> None:
    done = _run(_pwsh(), tmp_path, ROOT)
    assert done.returncode == 3
    assert done.stderr.splitlines()[0].startswith("v1 gate: REFUSED CARGO_UNAVAILABLE")


def test_ps1_gate_outside_a_repository_is_refused(tmp_path: Path) -> None:
    done = _run(_pwsh(), tmp_path, _outside(tmp_path), GIT_CEILING_DIRECTORIES=str(tmp_path))
    assert done.returncode == 1
    assert done.stderr.splitlines()[0].startswith("v1 gate: REFUSED NOT_A_REPOSITORY")


def test_ps1_operator_skip_prints_a_residual(tmp_path: Path) -> None:
    done = _run(_pwsh(), tmp_path, ROOT, OMEGA_SKIP_V1_GATE="1")
    assert done.returncode == 0
    assert "OMEGA_V1_GATE_RESIDUAL=SKIPPED_BY_OPERATOR" in done.stdout.splitlines()


def test_ps1_gate_names_the_refusals() -> None:
    text = GATE_PS1.read_text(encoding="utf-8")
    assert "v1 gate: REFUSED CARGO_UNAVAILABLE" in text
    assert "v1 gate: REFUSED NOT_A_REPOSITORY" in text
    assert "Write-Output 'OMEGA_V1_GATE_RESIDUAL=SKIPPED_BY_OPERATOR'" in text
