"""W-001 contract runner for the v013 Profile::V001 Rust test.

AuthorityEffect: None.
"""

from __future__ import annotations

import os
import tempfile
import subprocess
from pathlib import Path

REPO_ROOT = Path(__file__).resolve().parents[4]
MANIFEST = REPO_ROOT / "src" / "rust" / "omega_engine" / "woland_v013" / "Cargo.toml"
TARGET_DIR = Path(tempfile.gettempdir()) / "woland-target-w001"
EXPECTED_OK = (
    "test traces_only_body_returns_the_seven_stage_names ... ok",
    "test near_miss_refuses_prompt_template_id ... ok",
    "test seven_response_colours_stay_distinct ... ok",
    "test authority_effect_stays_none ... ok",
)


def test_w001_contract_via_dispatch_profile() -> None:
    env = os.environ.copy()
    env["CARGO_TARGET_DIR"] = str(TARGET_DIR)
    env["CARGO_NET_OFFLINE"] = "true"
    proc = subprocess.run(
        [
            "cargo",
            "test",
            "--offline",
            "--locked",
            "--manifest-path",
            str(MANIFEST),
            "--test",
            "w001_contract",
            "--",
            "--test-threads=1",
        ],
        cwd=REPO_ROOT,
        env=env,
        capture_output=True,
        text=True,
        check=False,
    )
    output = proc.stdout + "\n" + proc.stderr
    assert proc.returncode == 0, output
    for line in EXPECTED_OK:
        assert line in output, output
    assert "test result: ok. 4 passed; 0 failed" in output, output
