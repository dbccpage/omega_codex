"""Exercise the reviewer's inventory CLI from the application's real package."""

from __future__ import annotations

import json
import subprocess
import sys
from pathlib import Path

import pytest

REPO_ROOT = Path(__file__).resolve().parents[3]
DOCS = REPO_ROOT / "omega_engine_woland" / "documentation"


@pytest.fixture
def run_inventory_cli():
    def run(
        *, codex_root: Path, correspondence: Path,
        scope: Path | None = None, anomalon_root: Path | None = None,
    ) -> tuple[int, dict]:
        proc = subprocess.run(
            [
                sys.executable, "-B", "-m", "omega_engine_woland.tools.verify_seat_cover_inventory",
                "--anomalon-root", str(anomalon_root or REPO_ROOT),
                "--codex-root", str(codex_root),
                "--correspondence", str(correspondence),
                "--scope", str(scope or DOCS / "swarm_rc_scope.json"),
            ],
            cwd=REPO_ROOT, capture_output=True, encoding="utf-8", timeout=60, check=False,
        )
        try:
            return proc.returncode, json.loads(proc.stdout)
        except ValueError as exc:
            raise AssertionError(f"incomplete CLI response (exit {proc.returncode}): {proc.stderr}") from exc

    return run
