"""W-009 four tower moves contract.

AuthorityEffect: None.

Runs src/rust/omega_engine/woland_v013/tests/w009_contract.rs through
dispatch_profile(Profile::V009, "tower", ...). Moves are discharge, build,
enlarge, and refuse. authorized_by stays null. Cargo writes only to
C:\\Users\\a343o\\AppData\\Local\\Temp\\woland-target-w009.
"""

from __future__ import annotations

import os
import subprocess
from pathlib import Path

REPO_ROOT = Path(__file__).resolve().parents[4]
MANIFEST = REPO_ROOT / "src" / "rust" / "omega_engine" / "woland_v013" / "Cargo.toml"
TARGET_DIR = Path(r"C:\Users\a343o\AppData\Local\Temp\woland-target-w009")
CONTRACT_TESTS = (
    "four_moves_discharge_build_enlarge_refuse_and_authority_effect_stays_none",
    "unknown_move_and_authorized_by_injection_are_refused",
)


def test_w009_v013_tower_contract() -> None:
    env = os.environ.copy()
    env["CARGO_TARGET_DIR"] = str(TARGET_DIR)
    env["CARGO_TERM_COLOR"] = "never"
    env["CARGO_NET_OFFLINE"] = "true"
    completed = subprocess.run(
        [
            "cargo",
            "test",
            "--offline",
            "--locked",
            "--manifest-path",
            str(MANIFEST),
            "--test",
            "w009_contract",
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
    assert (
        "test result: ok. 2 passed; 0 failed; 0 ignored; 0 measured; 0 filtered out"
        in completed.stdout
    ), output
