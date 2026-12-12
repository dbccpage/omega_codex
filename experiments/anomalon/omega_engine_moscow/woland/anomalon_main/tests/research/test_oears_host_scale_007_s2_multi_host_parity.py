"""SCALE-007 S2 — Soviet: multi-host parity drift refuse."""

from __future__ import annotations

import pytest

from omega_engine_woland.entrypoints.research.multi_host_parity import (
    MultiHostParityError,
    evaluate_presence_gaps,
    refuse_if_presence_drift,
)


def test_no_gaps_pass() -> None:
    rec = refuse_if_presence_drift([])
    assert rec.status == "PASS"
    assert rec.authority_effect == "None"
    assert rec.claims_global_green is False


def test_presence_drift_refused() -> None:
    gaps = [
        {
            "host": ".claude/skills",
            "missing_vs_agents": ["some-skill"],
            "extra_vs_agents": [],
        }
    ]
    with pytest.raises(MultiHostParityError, match="DRIFT"):
        refuse_if_presence_drift(gaps)


def test_evaluate_refused_drift_receipt() -> None:
    rec = evaluate_presence_gaps([{"host": ".grok/skills", "missing_vs_agents": ["x"]}])
    assert rec.status == "REFUSED_DRIFT"
    assert rec.presence_gap_count == 1
    assert "OEARS-SCALE-007-MULTI-HOST-PARITY-DRIFT" in rec.residual_open_ids
