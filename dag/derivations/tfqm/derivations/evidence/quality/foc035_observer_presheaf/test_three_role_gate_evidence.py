"""Regression checks for the Rust three-role gate: three designated semantic faults.

Each fault is applied to a temporary copy of code/rust/src/three_role_gate; the real source is
never overwritten. The ported test suite must pass on the original and fail on every mutant.
The full mutation campaign is evidence/three_role_gate/mutation_receipt.json; this file is a
selected regression campaign, not an exhaustive mutation benchmark.
"""
from __future__ import annotations

import os
import re
import shutil
import subprocess
from pathlib import Path

import pytest

ROOT = Path(__file__).resolve().parents[3]
CRATE = ROOT / "code/rust/src/three_role_gate"
SOURCE = CRATE / "lib.rs"
LOCK = ROOT / "code/rust/Cargo.lock"

FAULTS = [
    ("if packet.scope != self.scope {", "if false {", "scope"),
    ("if !self.admitted_roots.contains(&packet.authority_root) {", "if false {", "root"),
    ("x.identifier != y.identifier && x.principal == y.principal", "false", "principal"),
]


def standalone(tmp: Path, source: str) -> Path:
    """Copy the crate without the workspace governance hook so it builds on its own."""
    crate = tmp / "three_role_gate"
    shutil.copytree(CRATE, crate, ignore=shutil.ignore_patterns("build.rs", "*.contract.score.yaml"))
    manifest = (crate / "Cargo.toml").read_text(encoding="utf-8")
    manifest = re.sub(r"\n# Contract governance hook.*", "\n", manifest, flags=re.S) + "\n[workspace]\n"
    (crate / "Cargo.toml").write_text(manifest, encoding="utf-8")
    shutil.copyfile(LOCK, crate / "Cargo.lock")
    (crate / "lib.rs").write_text(source, encoding="utf-8")
    return crate


def cargo_test(crate: Path, target: Path) -> subprocess.CompletedProcess[str]:
    env = {**os.environ, "CARGO_TARGET_DIR": str(target)}
    return subprocess.run(["cargo", "test", "-q", "--offline"], cwd=crate, env=env, capture_output=True, text=True)


@pytest.fixture(scope="module")
def target(tmp_path_factory: pytest.TempPathFactory) -> Path:
    return tmp_path_factory.mktemp("target")


def test_original_suite_passes(tmp_path: Path, target: Path) -> None:
    result = cargo_test(standalone(tmp_path, SOURCE.read_text(encoding="utf-8")), target)
    assert result.returncode == 0, result.stdout + result.stderr
    assert "15 passed" in result.stdout


@pytest.mark.parametrize("old,new,boundary", FAULTS)
def test_suite_kills_each_designated_semantic_fault(old: str, new: str, boundary: str, tmp_path: Path, target: Path) -> None:
    source = SOURCE.read_text(encoding="utf-8")
    assert source.count(old) == 1, "mutation target changed; re-review the selected fault"
    result = cargo_test(standalone(tmp_path, source.replace(old, new)), target)
    assert result.returncode != 0, boundary + " mutant survived"
    assert "test result: FAILED" in result.stdout, result.stderr


def test_gate_function_size_budget() -> None:
    lines = SOURCE.read_text(encoding="utf-8").splitlines()
    starts = [i for i, line in enumerate(lines) if re.match(r"\s*(pub )?fn ", line)]
    assert starts
    for start in starts:
        indent = len(lines[start]) - len(lines[start].lstrip())
        end = next(j for j in range(start + 1, len(lines)) if lines[j] == " " * indent + "}")
        assert end - start + 1 <= 60, lines[start]
