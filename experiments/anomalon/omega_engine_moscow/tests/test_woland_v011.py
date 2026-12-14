"""W-011 template-aware mine contract.

AuthorityEffect: None.

Runs src/rust/omega_engine/woland_v013/tests/w011_contract.rs through
dispatch_profile(Profile::V011, "mine-operads", ...). Cargo writes only to
C:\\Users\\a343o\\AppData\\Local\\Temp\\woland-target-w011.
"""

from __future__ import annotations

import os
import pathlib
import subprocess

REPO_ROOT = pathlib.Path(__file__).resolve().parents[4]
CRATE = REPO_ROOT / "src" / "rust" / "omega_engine" / "woland_v013"
TARGET_DIR = pathlib.Path(r"C:\Users\a343o\AppData\Local\Temp\woland-target-w011")
PASSED = (
    "test mine_body_carries_traces_and_each_named_template_id ... ok",
    "test missing_or_other_string_is_refused_before_an_operad_id ... ok",
    "test result: ok. 2 passed; 0 failed; 0 ignored; 0 measured; 0 filtered out",
)


def test_w011_v013_mine_operads_contract() -> None:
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
            str(CRATE / "Cargo.toml"),
            "--test",
            "w011_contract",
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
