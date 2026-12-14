"""W-007 local Symbol Game shell contract.

AuthorityEffect: None.

Runs src/rust/omega_engine/woland_v013/tests/w007_contract.rs through
dispatch_profile(Profile::V007, "symbol", ...). Cargo writes only to
C:\\Users\\a343o\\AppData\\Local\\Temp\\woland-target-w007.
"""

from __future__ import annotations

import os
import pathlib
import subprocess

REPO_ROOT = pathlib.Path(__file__).resolve().parents[4]
CRATE = REPO_ROOT / "src" / "rust" / "omega_engine" / "woland_v013"
TARGET_DIR = pathlib.Path(r"C:\Users\a343o\AppData\Local\Temp\woland-target-w007")
PASSED = (
    "test typed_refusal_or_replay_id_and_authority_effect_stays_none ... ok",
    "test symbol_sources_have_no_symbol_host_runtime_path ... ok",
    "test result: ok. 2 passed; 0 failed; 0 ignored; 0 measured; 0 filtered out",
)


def test_w007_v013_symbol_contract() -> None:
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
            str(CRATE / "Cargo.toml"),
            "--test",
            "w007_contract",
            "--",
            "--test-threads=1",
        ],
        cwd=CRATE,
        env=env,
        capture_output=True,
        text=True,
        encoding="utf-8",
        errors="replace",
        check=False,
    )
    output = (completed.stdout + "\n" + completed.stderr).replace("\r\n", "\n")
    assert completed.returncode == 0, output
    for line in PASSED:
        assert line in output, output
