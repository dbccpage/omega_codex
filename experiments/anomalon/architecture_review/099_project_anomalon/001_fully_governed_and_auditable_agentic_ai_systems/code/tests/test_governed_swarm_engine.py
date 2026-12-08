"""
Unit tests for Genesis 007 Governed Swarm Engine.
AuthorityEffect: None.
"""

from fractions import Fraction

from governed_swarm_engine import CandidateProposal, GovernedSwarmPerimeter


def test_intake_refuses_authority_smuggling():
    """Verify that an untrusted proposal claiming authority is refused at intake."""
    perimeter = GovernedSwarmPerimeter(
        valid_loci={"src/main.py"},
        valid_witnesses={"wit_valid"},
        initial_budget=Fraction(10),
    )
    bad_proposal = CandidateProposal(
        producer_id="rogue_agent",
        locus="src/main.py",
        carrier_type="cochain",
        primitive_difference="test_failure",
        alleged_witness="wit_valid",
        payload={},
        status="promoted_authority",  # Smuggled status
        authority_effect="Global",  # Smuggled authority
    )
    result = perimeter.intake_check(bad_proposal)
    assert result.admitted is False
    assert result.error == "REFUSED_AUTHORITY_SMUGGLING"


def test_intake_refuses_ungrounded_locus():
    """Verify refusal of hallucinated source locus."""
    perimeter = GovernedSwarmPerimeter(
        valid_loci={"src/main.py"},
        valid_witnesses={"wit_valid"},
        initial_budget=Fraction(10),
    )
    hallucinated = CandidateProposal(
        producer_id="hallucinating_agent",
        locus="non_existent/fake_module.py",
        carrier_type="cochain",
        primitive_difference="diff",
        alleged_witness="wit_valid",
        payload={},
    )
    result = perimeter.intake_check(hallucinated)
    assert result.admitted is False
    assert result.error == "REFUSED_UNGROUNDED_LOCUS"


def test_valid_proposal_and_tape_integrity():
    """Verify valid proposal admission, DDA tape commitment, and cryptographic integrity."""
    perimeter = GovernedSwarmPerimeter(
        valid_loci={"src/main.py"},
        valid_witnesses={"wit_valid"},
        initial_budget=Fraction(5),
    )

    def proposal(payload):
        return CandidateProposal(
            producer_id="sound_agent",
            locus="src/main.py",
            carrier_type="cochain",
            primitive_difference="diff",
            alleged_witness="wit_valid",
            payload=payload,
        )

    # An admission is bound to its payload and spent by one commit (DEV-026, DEV-027).
    result = perimeter.intake_check(proposal({"repair": "local_gauge"}))
    assert result.admitted is True
    assert result.error is None

    # Step 1: Exact repair
    res1 = perimeter.commit_dda_step("E", {"repair": "local_gauge"}, step_cost=Fraction(1))
    assert res1["success"] is True

    # Step 2: Integration tape
    assert perimeter.intake_check(proposal({"status": "verified"})).admitted is True
    res2 = perimeter.commit_dda_step("I", {"status": "verified"}, step_cost=Fraction(1))
    assert res2["success"] is True

    assert perimeter.budget == Fraction(3)
    assert len(perimeter.tape) == 2
    assert perimeter.verify_tape_integrity() is True


def test_commit_refuses_without_admitted_intake():
    """Tape mutation is refused unless intake has already admitted a proposal."""
    perimeter = GovernedSwarmPerimeter(
        valid_loci={"src/main.py"},
        valid_witnesses={"wit_valid"},
        initial_budget=Fraction(5),
    )
    res = perimeter.commit_dda_step("E", {"repair": "local_gauge"}, step_cost=Fraction(1))
    assert res["success"] is False
    assert res["verdict"] == "REFUSED_NO_ADMITTED_INTAKE"
    assert len(perimeter.tape) == 0


def test_human_promotion_firewall_blocks_autonomous_release():
    """Verify that autonomous release promotion is blocked by the human-promotion firewall."""
    perimeter = GovernedSwarmPerimeter(
        valid_loci={"src/main.py"},
        valid_witnesses={"wit_valid"},
        initial_budget=Fraction(10),
    )
    # Scoped local green needs a non-empty verified tape (DEV-101).
    assert perimeter.attempt_promotion("LOCAL_GREEN_FOR_SCOPE")[0] is False
    step = CandidateProposal(
        "sound_agent", "src/main.py", "cochain", "diff", "wit_valid", {"repair": "g"}
    )
    assert perimeter.intake_check(step).admitted is True
    assert perimeter.commit_dda_step("E", {"repair": "g"})["success"] is True
    ok, msg = perimeter.attempt_promotion("LOCAL_GREEN_FOR_SCOPE")
    assert ok is True
    assert msg == "ACCEPTED_LOCAL_GREEN_FOR_SCOPE"

    # Autonomous external promotion fails closed
    ok, msg = perimeter.attempt_promotion("EXTERNAL_PROMOTION_WORLD_RELEASE")
    assert ok is False
    assert msg == "BLOCKED_BY_HUMAN_PROMOTION_FIREWALL"
