"""Black Rod halt paths do not reach a Woland run. AuthorityEffect: None.

Council ratification veto and the OEOS queued-task halt exist. Neither is called
from a Woland run, and the spine has no halt field. A new import of those names
is a deliberate change to this test.
"""

from __future__ import annotations

import dataclasses
import subprocess
from pathlib import Path

from omega_engine_woland.use_cases.base_swarm.woland_swarm import WolandSpineV1

REPO = Path(__file__).resolve().parents[3]
HALT_NAMES = r"blackrod_enforcement|blackrod_active_interceptor|QueuedHalt|IQueuedTaskControl"


def test_black_rod_has_no_halt_path_into_woland_today():
    grep = subprocess.run(
        ["git", "grep", "-nE", HALT_NAMES, "--",
         "omega_engine_woland", ":!omega_engine_woland/tests",
         "omega_engine/crates_rs/omega_woland/src"],
        cwd=REPO, capture_output=True, text=True,
    )
    assert grep.returncode == 1, grep.stdout
    assert not {f.name for f in dataclasses.fields(WolandSpineV1)} & {"halt", "black_rod", "blackrod"}
