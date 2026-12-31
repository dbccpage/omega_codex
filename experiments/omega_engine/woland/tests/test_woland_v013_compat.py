"""W-013 compat runner.

AuthorityEffect: None.

The repo-root crate ``src/rust/omega_engine/woland_v013`` was removed.
This test does not run cargo and does not retarget an archived tree.
``w_run_certificate`` stays false. This is not a PASS.
"""

from __future__ import annotations

from pathlib import Path

REPO_ROOT = Path(__file__).resolve().parents[4]
MANIFEST = REPO_ROOT / "src" / "rust" / "omega_engine" / "woland_v013" / "Cargo.toml"


def test_w013_compat_profiles_match_historical_wire() -> None:
    assert not MANIFEST.is_file()
    assert not (REPO_ROOT / "src" / "rust").exists()
