"""W-002 integer budget at spend 0, run through the v013 V002 profile.

AuthorityEffect: None.

The contract assertions live in the Rust test. This module only launches
that test. It does not open a socket, read an env file, or call a model.
"""

from __future__ import annotations

import os
import tempfile
import pathlib
import subprocess

REPO_ROOT = pathlib.Path(__file__).resolve().parents[4]
CRATE = REPO_ROOT / "src" / "rust" / "omega_engine" / "woland_v013"
TARGET_DIR = pathlib.Path(tempfile.gettempdir()) / "woland-target-w002"
PASSED = (
    "test three_budget_states_at_integer_spend_zero ... ok",
    "test near_miss_refund_nonzero_settled_and_paid_dispatch ... ok",
)


def test_w002_contract() -> None:
    env = os.environ.copy()
    env["CARGO_TARGET_DIR"] = str(TARGET_DIR)
    completed = subprocess.run(
        [
            "cargo",
            "test",
            "--offline",
            "--locked",
            "--manifest-path",
            str(CRATE / "Cargo.toml"),
            "--test",
            "w002_contract",
        ],
        cwd=CRATE,
        env=env,
        capture_output=True,
        text=True,
        check=False,
    )
    output = (completed.stdout + "\n" + completed.stderr).replace("\r\n", "\n")
    assert completed.returncode == 0, output
    for line in PASSED:
        assert line in output, output
    assert "test result: ok. 2 passed" in output, output
