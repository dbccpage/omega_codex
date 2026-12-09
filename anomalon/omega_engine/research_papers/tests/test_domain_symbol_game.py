"""Tests for Symbol Game, MSS-N Tower, and Retraction Turns."""

from fractions import Fraction

from anomalon.omega_engine.research_papers.domain.symbol_game.cemetery_dag import CemeteryDAGMiner
from anomalon.omega_engine.research_papers.domain.symbol_game.manifold_retraction import (
    ManifoldRetractionGuard,
    RetractionTurn,
    StrictDescentState,
)
from anomalon.omega_engine.research_papers.domain.symbol_game.mssn_tower import (
    MSSNRetractionContract,
)
from anomalon.omega_engine.research_papers.domain.symbol_game.packet_envelopes import (
    WireSyntaxValidator,
)


def test_strict_descent_state_lexicographical() -> None:
    s0 = StrictDescentState(gamma2=Fraction(1, 1), phi1=Fraction(2, 1), defect_count=3)
    # Reduced gamma2
    s1 = StrictDescentState(gamma2=Fraction(0, 1), phi1=Fraction(5, 1), defect_count=10)
    assert s1.is_strictly_less_than(s0)

    # Same gamma2, reduced phi1
    s2 = StrictDescentState(gamma2=Fraction(1, 1), phi1=Fraction(1, 1), defect_count=10)
    assert s2.is_strictly_less_than(s0)

    # Same gamma2 and phi1, reduced defect count
    s3 = StrictDescentState(gamma2=Fraction(1, 1), phi1=Fraction(2, 1), defect_count=2)
    assert s3.is_strictly_less_than(s0)


def test_manifold_retraction_turn_guard() -> None:
    s_pre = StrictDescentState(gamma2=Fraction(1, 1), phi1=Fraction(1, 1), defect_count=2)
    s_post = StrictDescentState(gamma2=Fraction(0, 1), phi1=Fraction(1, 1), defect_count=1)

    turn = RetractionTurn(
        turn_id=1,
        pre_state=s_pre,
        post_state=s_post,
        move_rune="E",
        receipt_digest="digest_123",
        authority_effect="None",
    )
    assert ManifoldRetractionGuard.verify_turn(turn)


def test_mssn_retraction_contract() -> None:
    # Retraction: d_N(u_N(x)) == x
    contract = MSSNRetractionContract[int](
        stage_level=3,
        down_map=lambda y: y // 2,
        up_map=lambda x: x * 2,
    )
    assert contract.verify_retraction(42)


def test_wire_syntax_and_sigma36() -> None:
    assert WireSyntaxValidator.is_valid_sigma36_atom("abc123z")
    assert not WireSyntaxValidator.is_valid_sigma36_atom("ABC_123")  # Uppercase and underscore forbidden
    assert WireSyntaxValidator.classify_token("<>") == "Diff"
    assert WireSyntaxValidator.classify_token("atom42") == "Atom"


def test_cemetery_dag_miner() -> None:
    miner = CemeteryDAGMiner()
    node = miner.add_failure(
        node_id="FAIL_001",
        failed_rune="M",
        obstruction_type="QuotientDualityGap",
        raw_snippet="primal != dual",
    )
    assert node.mined_antibody == "ANTIBODY::QUOTIENTDUALITYGAP::FAIL_M"
    assert len(miner.get_antibodies()) == 1
