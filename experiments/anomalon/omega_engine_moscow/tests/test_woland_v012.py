"""W-012 catalog registration contract.

AuthorityEffect: None.

Runs src/rust/omega_engine/woland_v013/tests/w012_contract.rs through
dispatch_profile(Profile::V012, "catalog", ...). Cargo writes only to
C:\\Users\\a343o\\AppData\\Local\\Temp\\woland-target-w012.
"""

from __future__ import annotations

import os
import subprocess
from pathlib import Path

REPO_ROOT = Path(__file__).resolve().parents[4]
MANIFEST = REPO_ROOT / "src" / "rust" / "omega_engine" / "woland_v013" / "Cargo.toml"
TARGET_DIR = Path(r"C:\Users\a343o\AppData\Local\Temp\woland-target-w012")
CONTRACT_TESTS = (
    "stage_2_ideation_and_mode_2_return_one_registered_row",
    "pipeline_dispatch_execution_and_mode_title_are_refused",
)


def test_w012_v013_catalog_contract() -> None:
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
            "w012_contract",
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
