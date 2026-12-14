"""W-003 eight-letter tape contract on woland_v013 Profile::V003.

AuthorityEffect: None.

Runs src/rust/omega_engine/woland_v013/tests/w003_contract.rs. Cargo writes
only to C:\\Users\\a343o\\AppData\\Local\\Temp\\woland-target-w003.
"""

from __future__ import annotations

import os
import pathlib
import subprocess

REPO_ROOT = pathlib.Path(__file__).resolve().parents[4]
CRATE = REPO_ROOT / "src" / "rust" / "omega_engine" / "woland_v013"
MANIFEST = CRATE / "Cargo.toml"
TARGET_DIR = pathlib.Path(r"C:\Users\a343o\AppData\Local\Temp\woland-target-w003")

PASSED = (
    "test v003_command_is_tape_and_authority_effect_stays_none ... ok",
    "test eight_letter_alphabet_is_accepted_and_lambda_is_stored_as_the_glyph ... ok",
    "test cp_stage_seat_and_gate_are_refused_before_a_tape_id ... ok",
    "test result: ok. 3 passed; 0 failed; 0 ignored; 0 measured; 0 filtered out",
)


def test_w003_v013_tape_contract() -> None:
    env = os.environ.copy()
    env["CARGO_TARGET_DIR"] = str(TARGET_DIR)
    env["CARGO_TERM_COLOR"] = "never"
    completed = subprocess.run(
        [
            "cargo",
            "test",
            "--offline",
            "--manifest-path",
            str(MANIFEST),
            "--test",
            "w003_contract",
            "--",
            "--nocapture",
        ],
        cwd=CRATE,
        env=env,
        capture_output=True,
        text=True,
        check=False,
    )
    output = completed.stdout + "\n" + completed.stderr
    assert completed.returncode == 0, output
    for line in PASSED:
        assert line in output, output
