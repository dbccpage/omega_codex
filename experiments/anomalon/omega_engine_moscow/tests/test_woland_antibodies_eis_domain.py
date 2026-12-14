"""W-021 EIS promotion stays behind the human firewall.

AuthorityEffect: None.

Calls pfp_eis.clonal_selection. This module does not reimplement the screen
or the status refusal.
"""

from __future__ import annotations

import sys
from dataclasses import asdict
from pathlib import Path

import pytest

_CODE = Path(__file__).resolve().parents[1] / "eis" / "moscow" / "eis" / "code"
if str(_CODE) not in sys.path:
    sys.path.insert(0, str(_CODE))

from pfp_eis.clonal_selection import (  # noqa: E402
    ClonalCandidate,
    KillConditionReceipt,
    check_kill_condition,
)
from pfp_eis.self_panel import SelfPanel  # noqa: E402


def test_t_w021_001_eis_promotion_stays_behind_human_firewall() -> None:
    """A self-reactive detector on a clean panel is rejected. An agent write of PROMOTED fails."""
    panel = SelfPanel.from_strings([
        "AuthorityEffect: None",
        "exact duality gap is zero",
        "clean fixture",
    ])
    parent = ClonalCandidate("parent", "external-defect", "outside")
    self_reactive = ClonalCandidate("clone", "external-defect", "duality", "parent")

    killed, receipt = check_kill_condition(self_reactive, parent, panel)

    assert panel.authority_effect == "None"
    assert killed is True
    assert type(receipt) is KillConditionReceipt
    assert receipt.status == "PURGED_SELF_REACTIVE"
    assert receipt.status != "PROMOTED"
    assert receipt.authority_effect == "None"
    assert receipt.matches_inputs(self_reactive, parent, panel)

    spared, empty = check_kill_condition(
        ClonalCandidate("clone-clean", "external-defect", "absent-marker", "parent"),
        parent,
        panel,
    )
    assert spared is False
    assert empty is None

    production = (_CODE / "pfp_eis" / "clonal_selection.py").read_text(encoding="utf-8")
    assert '"PROMOTED"' not in production
    assert "'PROMOTED'" not in production

    with pytest.raises(ValueError, match="invalid status"):
        KillConditionReceipt(**{**asdict(receipt), "status": "PROMOTED"})
