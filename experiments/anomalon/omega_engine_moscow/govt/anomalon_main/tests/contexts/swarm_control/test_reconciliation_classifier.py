from __future__ import annotations


from omega_engine_governance.domain.swarm_control.reconciliation_classifier import (
    PathReconciliationDecision,
    ReconciliationDecisionClass,
    ReconciliationLedger,
    classify_path_conflict,
)


def test_classify_path_conflict_owned_by_active_actor() -> None:
    decision = classify_path_conflict(
        path="omega_engine/domain/foo.py",
        active_actor="agent_alpha",
        ownership_map={"omega_engine/domain/foo.py": "agent_alpha"},
        base_oid="111111",
        main_oid="222222",
        branch_oid="333333",
    )
    assert decision.decision == ReconciliationDecisionClass.OWNED
    assert decision.owner == "agent_alpha"
    assert "owned exclusively" in decision.reason


def test_classify_path_conflict_owned_by_foreign_actor() -> None:
    decision = classify_path_conflict(
        path="omega_engine/domain/bar.py",
        active_actor="agent_alpha",
        ownership_map={"omega_engine/domain/bar.py": "agent_beta"},
        base_oid="111111",
        main_oid="222222",
        branch_oid="333333",
    )
    assert decision.decision == ReconciliationDecisionClass.TAKE_MAIN_BLOB
    assert decision.owner == "agent_beta"
    assert "foreign actor" in decision.reason


def test_classify_path_conflict_unowned_unmodified_on_branch() -> None:
    decision = classify_path_conflict(
        path="omega_engine/domain/shared.py",
        active_actor="agent_alpha",
        ownership_map={},
        base_oid="111111",
        main_oid="222222",
        branch_oid="111111",
    )
    assert decision.decision == ReconciliationDecisionClass.TAKE_MAIN_BLOB
    assert decision.owner is None


def test_classify_path_conflict_unowned_concurrent_edits_unresolved() -> None:
    decision = classify_path_conflict(
        path="omega_engine/domain/shared.py",
        active_actor="agent_alpha",
        ownership_map={},
        base_oid="111111",
        main_oid="222222",
        branch_oid="333333",
    )
    assert decision.decision == ReconciliationDecisionClass.UNRESOLVED
    assert "concurrently modified" in decision.reason


def test_reconciliation_ledger_deterministic_digest() -> None:
    d1 = PathReconciliationDecision(path="b.py", decision=ReconciliationDecisionClass.OWNED, owner="agent_alpha")
    d2 = PathReconciliationDecision(path="a.py", decision=ReconciliationDecisionClass.TAKE_MAIN_BLOB)
    
    ledger1 = ReconciliationLedger.from_decisions([d1, d2])
    ledger2 = ReconciliationLedger.from_decisions([d2, d1])

    # Must sort by UTF-8 bytes and produce identical digest
    assert ledger1 == ledger2
    assert ledger1.decisions[0].path == "a.py"
    assert ledger1.decisions[1].path == "b.py"
    assert len(ledger1.ledger_digest) == 64
