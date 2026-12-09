"""
Unit tests for DDA Tape Trajectory Validator (Sprint 026)
"""

from anomalon.omega_engine.operations.use_cases.cicd.ddc_tape_validator import (
    validate_dda_trajectory,
    validate_ddc_trajectory,
)


def test_valid_trajectory():
    seq = [
        {"state": "E", "authority_effect": "None"},
        {"state": "R", "authority_effect": "None"},
        {"state": "T", "authority_effect": "None"}
    ]
    ok, msg = validate_dda_trajectory(seq)
    assert ok is True
    assert msg == "VALID_DDA_TRAJECTORY"

    ok_ddc, msg_ddc = validate_ddc_trajectory(seq)
    assert ok_ddc is True
    assert msg_ddc == "VALID_DDC_TRAJECTORY"


def test_invalid_authority_effect():
    seq = [
        {"state": "E", "authority_effect": "None"},
        {"state": "R", "authority_effect": "granted"}
    ]
    ok, msg = validate_dda_trajectory(seq)
    assert ok is False
    assert "AuthorityEffect must be 'None'" in msg


def test_terminal_absorption():
    seq = [
        {"state": "T", "authority_effect": "None"},
        {"state": "T", "authority_effect": "None"},
        {"state": "T", "authority_effect": "None"}
    ]
    ok, msg = validate_dda_trajectory(seq)
    assert ok is True


def test_post_t_mutation():
    seq = [
        {"state": "T", "authority_effect": "None"},
        {"state": "E", "authority_effect": "None"}
    ]
    ok, msg = validate_dda_trajectory(seq)
    assert ok is False
    assert "Post-T state mutation detected" in msg


def test_post_t_payload_mutation():
    seq = [
        {"state": "T", "authority_effect": "None", "payload": "initial"},
        {"state": "T", "authority_effect": "None", "payload": "mutated"}
    ]
    ok, msg = validate_dda_trajectory(seq)
    assert ok is False
    assert "Post-T payload mutation detected" in msg


def test_intake_refusal_outside_trace():
    seq = [
        {"state": "E", "authority_effect": "None", "is_intake_refusal": True}
    ]
    ok, msg = validate_dda_trajectory(seq)
    assert ok is False
    assert "Intake refusal found in trace" in msg
