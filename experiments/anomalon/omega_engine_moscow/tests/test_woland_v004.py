"""W-004 two-signal quarantine contract.

AuthorityEffect: None.

Runs the woland_v013 Profile::V004 Rust contract. A row is written only when
the pattern signal and an independent danger signal both match. Signal 2
alone does not select a lockdown. Written status stays CANDIDATE. The v004
command is quarantine.
"""

from __future__ import annotations

import os
import tempfile
import subprocess
from pathlib import Path

REPO_ROOT = Path(__file__).resolve().parents[4]
MANIFEST = REPO_ROOT / "src" / "rust" / "omega_engine" / "woland_v013" / "Cargo.toml"
TARGET_DIR = Path(tempfile.gettempdir()) / "woland-target-w004"
CONTRACT_TESTS = (
    "two_signals_write_a_candidate_row_and_signal_2_alone_does_not_lock_down",
    "signal_2_alone_selecting_a_lockdown_is_refused",
)


def test_w004_v013_profile_contract() -> None:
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
            "w004_contract",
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
    assert "test result: ok" in completed.stdout, output
