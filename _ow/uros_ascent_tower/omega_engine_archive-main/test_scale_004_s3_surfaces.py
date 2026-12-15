"""SCALE-004 S3 — terminalizer, replayer, proposal (+ thin engine/runtime/narrative)."""

from __future__ import annotations

import pytest

from omega_factory_interfaces.engine import StaticEngine
from omega_factory_interfaces.narrative import StaticNarrative
from omega_factory_interfaces.proposal import ProposalCarrier, StaticProposal
from omega_factory_interfaces.replayer import ReplayRequest, StaticReplayer
from omega_factory_interfaces.runtime import StaticRuntime
from omega_factory_interfaces.terminalizer import StaticTerminalizer, TerminalReceipt
from omega_factory_interfaces.types import AUTHORITY_EFFECT, FactoryInterfaceError

_H = "a" * 64
_B = "b" * 64


def test_terminalizer_closed_requires_residuals() -> None:
    with pytest.raises(FactoryInterfaceError, match="residual"):
        TerminalReceipt(
            run_id="r1",
            status="CLOSED_WITH_RESIDUALS",
            residual_open_ids=(),
        )


def test_terminalizer_with_residuals() -> None:
    t = StaticTerminalizer().terminalize("r1", residual_open_ids=("OPEN-1",))
    assert t.status == "CLOSED_WITH_RESIDUALS"
    assert t.authority_effect == AUTHORITY_EFFECT
    assert t.promotes is False


def test_replayer_refuses_mutate() -> None:
    with pytest.raises(FactoryInterfaceError, match="mutate"):
        ReplayRequest(snapshot_id="s", tape_hash=_H, mutate=True)


def test_replayer_plan() -> None:
    r = StaticReplayer().plan(ReplayRequest(snapshot_id="s", tape_hash=_H))
    assert r.status == "PLANNED"
    assert r.authority_effect == AUTHORITY_EFFECT


def test_proposal_forbids_applied() -> None:
    with pytest.raises(FactoryInterfaceError, match="apply"):
        ProposalCarrier(
            proposal_id="p",
            proposal_hash=_H,
            status="DRAFT",
            body_digest=_B,
            applied=True,
        )


def test_proposal_draft() -> None:
    p = StaticProposal().draft("p1", _H, _B)
    assert p.applied is False
    assert p.status == "DRAFT"
    assert p.authority_effect == AUTHORITY_EFFECT


def test_engine_runtime_narrative_stubs() -> None:
    eng = StaticEngine().describe_slot()
    assert eng.authority_effect == AUTHORITY_EFFECT
    rt = StaticRuntime().bind("job-1", tape_id="tape-x")
    assert rt.job_id == "job-1"
    nav = StaticNarrative().emit("n1", "diagnostic text", residual_open_ids=("R",))
    assert nav.diagnostic_only is True
