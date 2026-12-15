"""Tests for the 12 populated stub modules under python/."""

import pytest
import numpy as np
import omega_types

import constants
import omega_replay
import omega_search
import omega_measurement
import omega_trace
import omega_topology
import omega_certifiers
import omega_contracts
import omega_governance
import omega_operator_candidates
import omega_state
import anomalon_councils


def test_constants():
    assert constants.LAMBDA_WEIGHT == 1.0
    assert constants.MU_WEIGHT == 1.0
    assert constants.OMEGA_WEIGHT == 1.0

    sig1 = constants.POMUOrdinalSignature(1, 0.5)
    sig2 = constants.POMUOrdinalSignature(2, 0.5)
    sig3 = constants.POMUOrdinalSignature(1, 0.4)

    # sig3 has lower value => sig3 < sig1
    assert sig3 < sig1
    # sig2 has larger step at same value => sig2 < sig1 (descent)
    assert sig2 < sig1


def test_omega_replay():
    packet = omega_replay.ReplayTracePacket(
        paper_sha256="0" * 64,
        proposal_sha256="1" * 64,
        gate_receipt_sha256="2" * 64,
        loop_pass=1,
        step_index=1,
        status="BLOCKED@adversary",
    )
    witness = omega_replay.DescentWitness.from_verified_replay(
        packet, packet.replay_hash
    )
    assert witness.trace_or_packet is packet
    assert witness.replay_hash == packet.replay_hash

    with pytest.raises(TypeError, match="requires a ReplayTracePacket"):
        omega_replay.DescentWitness.from_verified_replay("trace_packet_123", "0" * 64)
    with pytest.raises(ValueError, match="mismatch"):
        omega_replay.DescentWitness.from_verified_replay(packet, "f" * 64)
    with pytest.raises(TypeError, match="sealed"):
        omega_replay.DescentWitness("direct", packet, packet.replay_hash)


def test_omega_search():
    class Candidate:
        def __init__(self, name, val):
            self.name = name
            self.residual_norm = val

    c1 = Candidate("op1", 0.5)
    c2 = Candidate("op2", 0.2)

    selector = omega_search.CT5Selector([c1, c2])
    matrix = omega_search.ObstructionMatrix([[1.0, 0.0], [0.0, 1.0]])

    best = selector.select_best(matrix)
    assert best.name == "op2"


def test_omega_measurement():
    tb = omega_measurement.XiTieBreaker(np.eye(2))
    cand1 = np.array([[1.0, 0.0], [0.0, 0.9]])
    cand2 = np.array([[1.0, 0.0], [0.0, 1.0]])

    best = tb.break_tie([cand1, cand2])
    assert np.allclose(best, cand2)

    val = omega_measurement.carrier_relative_norm([1.0, 2.0], [1.1, 1.9])
    assert abs(val - 0.2) < 1e-9


def test_omega_trace():
    ledger = omega_trace.ComparisonLossLedger()
    ledger.record_loss(0.1, 0, 1)
    ledger.record_loss(0.05, 1, 2)

    assert ledger.verify_order() is True
    h1 = ledger.deterministic_hash()
    assert isinstance(h1, str)

    with pytest.raises(ValueError, match="must be non-negative"):
        ledger.record_loss(-0.1, 2, 3)


def test_omega_topology():
    d0 = [[1.0], [1.0]]
    quotient = omega_topology.Q1SepBanachQuotient(d0)
    norm = quotient.quotient_norm([2.0, 3.0])
    assert norm >= 0.0

    pro = omega_topology.GTTCQProSystem([quotient])
    assert pro.check_limit_coherence() is True


def test_omega_certifiers():
    packet = omega_replay.ReplayTracePacket(
        paper_sha256="0" * 64,
        proposal_sha256="1" * 64,
        gate_receipt_sha256="2" * 64,
        loop_pass=1,
        step_index=1,
        status="BLOCKED@adversary",
    )
    witness = omega_replay.DescentWitness.from_verified_replay(
        packet, packet.replay_hash
    )
    cert = omega_certifiers.FOCRealCert(packet, witness)
    packet_gate = omega_certifiers.CheckedPacket(cert)
    assert packet_gate.packet is packet
    assert packet_gate.replay_hash == packet.replay_hash
    assert packet_gate.authority_effect.value == "none"

    with pytest.raises(TypeError, match="requires a ReplayTracePacket"):
        omega_certifiers.FOCRealCert("packet_data", "witness_data")


def test_omega_contracts():
    trait = omega_contracts.ContractTrait("non-empty", lambda x: len(x) > 0)
    assert trait.validate([1]) is True
    assert trait.validate([]) is False

    validator = omega_contracts.SchemaValidator(["id", "data"])
    assert validator.validate_schema({"id": 1, "data": "yes"}) is True
    assert isinstance(validator.validate_schema({"id": 1}), omega_types.refusal.Refusal)


def test_omega_governance():
    fw = omega_governance.FormalismFirewall(["algebra", "topology"])
    assert fw.check_access("algebra", "topology") is True
    assert isinstance(
        fw.check_access("algebra", "quantum"), omega_types.refusal.Refusal
    )


def test_omega_operator_candidates():
    registry = omega_operator_candidates.OperatorCandidateRegistry()
    registry.register_candidate("op1", [1.0])
    assert registry.get_candidate("op1") == [1.0]
    assert registry.list_candidates() == ["op1"]


def test_omega_state():
    rep = omega_state.StateRepresentation(1, {"x": 10})
    assert rep.get_var("x") == 10


def test_anomalon_councils():
    assert (
        anomalon_councils.CompositeTowerOrdering.verify_order(
            ["local_ground", "syntactic_cochain"]
        )
        is True
    )
    assert (
        anomalon_councils.CompositeTowerOrdering.verify_order(
            ["syntactic_cochain", "local_ground"]
        )
        is False
    )
