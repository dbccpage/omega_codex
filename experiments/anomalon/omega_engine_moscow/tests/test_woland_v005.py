"""W-005 genome contract on woland_v013 Profile::V005.

AuthorityEffect: None.

One content-addressed genome id, no self-edge, retrieved precedent at causal
weight zero. The v005 command is genome. Runs
src/rust/omega_engine/woland_v013/tests/w005_contract.rs.
"""

from __future__ import annotations

import os
import tempfile
import subprocess
from pathlib import Path

REPO_ROOT = Path(__file__).resolve().parents[4]
MANIFEST = REPO_ROOT / "src" / "rust" / "omega_engine" / "woland_v013" / "Cargo.toml"
TARGET_DIR = Path(tempfile.gettempdir()) / "woland-target-w005"
CONTRACT_TESTS = (
    "one_genome_id_has_no_self_edge_and_precedent_weight_zero",
    "second_genome_id_self_edge_or_nonzero_weight_is_refused",
)


def test_w005_v013_profile_contract() -> None:
    env = os.environ.copy()
    env["CARGO_TARGET_DIR"] = str(TARGET_DIR)
    env["CARGO_TERM_COLOR"] = "never"
    completed = subprocess.run(
        [
            "cargo",
            "test",
            "--offline",
            "--locked",
            "--manifest-path",
            str(MANIFEST),
            "--test",
            "w005_contract",
            "--",
            "--test-threads=1",
        ],
        cwd=REPO_ROOT,
        env=env,
        capture_output=True,
        text=True,
        encoding="utf-8",
        errors="replace",
        check=False,
    )
    output = f"{completed.stdout}\n{completed.stderr}"
    assert completed.returncode == 0, f"exit {completed.returncode}\n{output}"
    for name in CONTRACT_TESTS:
        assert f"test {name} ... ok" in completed.stdout, output
    assert "test result: ok. 2 passed; 0 failed" in completed.stdout, output
