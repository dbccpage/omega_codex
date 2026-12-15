from anomalon_councils import (
    Weekday,
    Weekly,
    MemberRef,
    forbidden_master_language,
    EscalationStep,
)


def test_detects_promaster_and_scrum_master():
    assert forbidden_master_language("promaster") is True
    assert forbidden_master_language("Scrum Master") is True
    assert forbidden_master_language("MASTER controller") is True


def test_allows_the_master():
    assert forbidden_master_language("the Master") is False
    assert forbidden_master_language("The Master works with Woland's Retinue") is False
    assert forbidden_master_language("procurator-sadc") is False
    assert forbidden_master_language("Secretary") is False


def test_empty_member_is_not_filled():
    m = MemberRef()
    assert m.is_filled() is False
    m2 = MemberRef(handle="TBD")
    assert m2.is_filled() is True


def test_escalation_chain_structure():
    step = EscalationStep(
        1, "blackrod", action="escalate", routes={"CodeChange": "Enforce"}
    )
    assert step.actor == "blackrod"
    assert step.routes["CodeChange"] == "Enforce"


def test_cadence_weeks():
    w = Weekly(Weekday.Wednesday, "14:00", "America/New_York")
    assert w.day == Weekday.Wednesday
