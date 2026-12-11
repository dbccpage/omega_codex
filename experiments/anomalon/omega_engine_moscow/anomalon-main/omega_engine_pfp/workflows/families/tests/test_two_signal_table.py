"""PFP decide reads the one two-signal table. AuthorityEffect: None."""

from __future__ import annotations

from omega_engine_pfp.workflows.families import immunity


def test_pfp_decide_checks_independence_on_signal2_alone(monkeypatch):
    monkeypatch.setattr(immunity.immune_host, "is_available", lambda: False)
    d = immunity.decide([], immunity.host_danger("NOT_A_KIND", "host.ast_parse", "x"))
    assert d.disposition == immunity.HOLD
    assert d.refusal_code == "UNREGISTERED_DANGER_KIND"


def test_pfp_decide_holds_when_native_and_table_disagree(monkeypatch):
    monkeypatch.setattr(immunity.immune_host, "is_available", lambda: True)
    monkeypatch.setattr(
        immunity.immune_host,
        "decide",
        lambda *a: {"status": immunity.PASS, "disposition": "native says pass"},
    )
    d = immunity.decide([], immunity.host_danger("REPLAY_FAILURE", "host.ast_parse", "x"))
    assert (d.disposition, d.refusal_code) == (immunity.HOLD, "IMMUNE_TABLE_DIVERGENCE")
