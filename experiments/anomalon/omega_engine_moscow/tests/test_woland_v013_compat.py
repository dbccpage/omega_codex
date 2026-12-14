"""W-013 compatibility-profile contract.

AuthorityEffect: None.

Runs src/rust/omega_engine/woland_v013/tests/w013_contract.rs. Each compat
test calls woland_v013::dispatch_profile and compares that wire with the
historical woland_v00N binary. Cargo writes the v013 test to
C:\\Users\\a343o\\AppData\\Local\\Temp\\woland-target-w013.
"""

from __future__ import annotations

import os
import subprocess
from pathlib import Path

REPO_ROOT = Path(__file__).resolve().parents[4]
MANIFEST = REPO_ROOT / "src" / "rust" / "omega_engine" / "woland_v013" / "Cargo.toml"
TARGET_DIR = Path(r"C:\Users\a343o\AppData\Local\Temp\woland-target-w013")
CONTRACT_TESTS = tuple(
    f"t_w013_c{index:03d}_compat_v{index:03d}_wire_shape" for index in range(1, 13)
)


def test_w013_compat_profiles_match_historical_wire() -> None:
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
            "w013_contract",
            "--",
            "--test-threads=1",
            "t_w013_c",
        ],
        cwd=REPO_ROOT,
        env=env,
        capture_output=True,
        text=True,
        encoding="utf-8",
        errors="replace",
        check=False,
    )
    output = f"{completed.stdout}\n{completed.stderr}".replace("\r\n", "\n")
    assert completed.returncode == 0, f"exit {completed.returncode}\n{output}"
    for name in CONTRACT_TESTS:
        assert f"test {name} ... ok" in output, output
    assert (
        "test result: ok. 12 passed; 0 failed; 0 ignored; 0 measured; 2 filtered out"
        in output
    ), output
