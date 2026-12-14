"""W-006 one `import Init` Lean snippet contract.

AuthorityEffect: None.

Runs the woland_v013 Profile::V006 Rust contract. The command is `lean`.
The snippet source is exactly `import Init`, and the recorded checker
exit code is 0. An absent local lean executable fails closed and is not
downloaded.
"""

from __future__ import annotations

import os
import tempfile
import subprocess
from pathlib import Path

REPO_ROOT = Path(__file__).resolve().parents[4]
MANIFEST = REPO_ROOT / "src" / "rust" / "omega_engine" / "woland_v013" / "Cargo.toml"
TARGET_DIR = Path(tempfile.gettempdir()) / "woland-target-w006"
CONTRACT_TESTS = (
    "import_init_records_snippet_and_checker_exit_code",
    "different_snippet_is_refused_before_a_checker_exit",
)


def test_w006_v013_profile_contract() -> None:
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
            "w006_contract",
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
