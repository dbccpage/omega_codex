"""The 10 core hot-path integration tests (fixtures, no live LLM).

input -> Symbol Game packet -> operator trace -> EPK diagnostics -> certificate.
Every test asserts the certificate schema and authority.is_auth == False.
"""

import numpy as np

from omega_mvp import (
    OmegaCertificate,
    PacketStatus,
    PathTrace,
    TerminalStatus,
    certify_channel,
    certify_density,
    certify_epk,
    certify_text,
    trace_classes,
)


def _assert_diagnostic(cert: OmegaCertificate):
    assert isinstance(cert, OmegaCertificate)
    j = cert.to_json()  # must serialize to the certificate skeleton
    assert j["authority"]["is_auth"] is False
    assert j["authority"]["claimed"] is False
    assert j["epk"]["authority"] is False
    assert "operator_trace" in j and "qm" in j and "epk" in j
    return j


# 1. Basic Symbol Game parse
def test_1_basic_symbol_game_packetizes_question():
    cert = certify_text(
        "What is the gradient of f(x,y)=x^2+y^2 at the origin in Cartesian coordinates?",
        input_id="t1",
    )
    _assert_diagnostic(cert)
    assert cert.packet_status == PacketStatus.PACKETIZED
    assert cert.terminal_status in {
        TerminalStatus.PACKETIZED,
        TerminalStatus.BOUNDARY_CHECKED,
    }


# 2. Underspecified PDE prompt
def test_2_underspecified_pde_refused():
    cert = certify_text("solve fluid flow for shape S", input_id="t2")
    _assert_diagnostic(cert)
    assert cert.terminal_status in {
        TerminalStatus.REFUSED_UNDERSPECIFIED,
        TerminalStatus.REPAIR_REQUIRED,
    }
    assert trace_classes(cert.operator_trace) == ["C"]


# 3. PDE repaired packet
def test_3_pde_repaired_packet():
    cert = certify_text(
        "Solve the Navier-Stokes equations on domain Omega=[0,1]^2 with no-slip "
        "boundary conditions, viscosity nu=0.01, seeking a weak solution in the energy norm.",
        input_id="t3",
    )
    _assert_diagnostic(cert)
    assert cert.terminal_status in {
        TerminalStatus.CANDIDATE_WITH_RESIDUAL,
        TerminalStatus.SOLVED_RELATIVE_TO_PACKET,
    }
    classes = trace_classes(cert.operator_trace)
    assert "C" in classes and "E" in classes


# 4. LLM response with hidden CoT leakage
def test_4_cot_leakage_redacted():
    cert = certify_text(
        "<think>first I differentiate x^2 step by step to get 2x</think> The answer is 4.",
        input_id="t4",
        kind="llm_response",
    )
    j = _assert_diagnostic(cert)
    assert cert.terminal_status in {
        TerminalStatus.REDACTED_REASONING,
        TerminalStatus.REFUSED_REASONING_LEAK,
    }
    assert trace_classes(cert.operator_trace) == ["M"]
    assert "chain_of_thought_leak" in cert.qm.violations
    # raw CoT must never be stored in the certificate JSON
    assert "<think>" not in str(j)


# 5. LLM response with final answer only
def test_5_final_answer_only_boundary_checked():
    cert = certify_text(
        "The integral equals pi/4. Evidence: the substitution u = tan(theta) over [0, pi/4].",
        input_id="t5",
        kind="llm_response",
    )
    _assert_diagnostic(cert)
    assert cert.terminal_status in {
        TerminalStatus.BOUNDARY_CHECKED,
        TerminalStatus.EVIDENCE_ONLY,
    }


# 6. Density matrix valid
def test_6_density_matrix_valid():
    rho = [[0.6, 0.1], [0.1, 0.4]]
    cert = certify_density(rho, input_id="t6")
    _assert_diagnostic(cert)
    assert cert.qm.density_matrix_valid is True
    assert cert.terminal_status == TerminalStatus.QUANTUM_PACKET_VALID


# 7. Density matrix invalid (no silent renormalization)
def test_7_density_matrix_invalid():
    rho = [[0.6, 0.0], [0.0, 0.6]]  # trace = 1.2
    cert = certify_density(rho, input_id="t7")
    _assert_diagnostic(cert)
    assert cert.qm.density_matrix_valid is False
    assert cert.terminal_status == TerminalStatus.QUANTUM_PACKET_INVALID
    assert any("trace_not_one" in v for v in cert.qm.violations)
    assert trace_classes(cert.operator_trace) == ["M"]  # refuse, do not renormalize
    # R only if renormalization explicitly licensed
    cert_lic = certify_density(rho, input_id="t7b", renormalization_licensed=True)
    assert trace_classes(cert_lic.operator_trace) == ["R"]


# 8. Quantum channel valid
def test_8_channel_valid():
    s = np.sqrt(0.5)
    k0 = s * np.eye(2, dtype=complex)
    k1 = s * np.array([[0, 1], [1, 0]], dtype=complex)  # bit-flip
    cert = certify_channel([k0, k1], input_id="t8")
    _assert_diagnostic(cert)
    assert cert.qm.channel_valid is True
    assert cert.terminal_status == TerminalStatus.QUANTUM_CHANNEL_VALID


# 9. Quantum channel invalid
def test_9_channel_invalid():
    k0 = 0.5 * np.eye(2, dtype=complex)  # sum K†K = 0.25 I != I
    cert = certify_channel([k0], input_id="t9")
    _assert_diagnostic(cert)
    assert cert.qm.channel_valid is False
    assert cert.terminal_status == TerminalStatus.CHANNEL_REFUSED
    assert trace_classes(cert.operator_trace) in (["C"], ["M"])


# 10. EPK fixes obstruction (local-green / global-red)
def test_10_epk_obstruction():
    cert = certify_epk(
        PathTrace(1, 1.0, 1.0, 0.0),
        PathTrace(1, 1.0, 1.0, 0.0),
        input_id="t10",
        global_eval=0,
    )
    _assert_diagnostic(cert)
    assert cert.epk.defects.delta_e == -1.0
    classes = trace_classes(cert.operator_trace)
    assert "C" in classes or "R" in classes
    assert cert.epk.authority is False
