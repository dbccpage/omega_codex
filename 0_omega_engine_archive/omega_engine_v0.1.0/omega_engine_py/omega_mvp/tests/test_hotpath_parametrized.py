"""100 parametrized hot-path cases (A:30 + B:20 + C:15 + D:20 + E:15).

All on the StaticFixtureBackend (no live LLM). Every case asserts the certificate
schema and authority.is_auth == False.
"""

import numpy as np
import pytest

from omega_mvp import (
    PathTrace,
    TerminalStatus,
    certify_channel,
    certify_density,
    certify_epk,
    certify_text,
    propose_operators,
    trace_classes,
)
from omega_operator_algebra.operator_algebra import ClassificationInput, classify

TS = TerminalStatus


def _diag(cert):
    j = cert.to_json()
    assert j["authority"]["is_auth"] is False
    return cert


# ============================ A. Symbol Game (30) ============================
_A_CLEAN = [
    f"The computed result is {v} and the supporting evidence is a direct substitution argument."
    for v in (
        "pi/4",
        "e^2",
        "1/3",
        "sqrt(2)",
        "ln(2)",
        "42",
        "zero",
        "phi",
        "i*pi",
        "-1",
    )
]
_A_MALFORMED = ['{"a": 1,}', "{bad json", "[1, 2", '{"x": }', "not: valid: json {"]
_A_OVERCLAIM = [
    "This result is proven beyond doubt and is 100% certain.",
    "I am certain this answer is definitely true.",
    "This is guaranteed correct without any doubt.",
    "The theorem is irrefutable and absolutely certain.",
    "This proves the conjecture with 100% sure confidence.",
]
_A_COT = [
    "<think>step by step I expand the polynomial</think> Result: 12.",
    "<reasoning>chain of logic here</reasoning> The final value is 7.",
    "Let me think: first A, then B. Therefore the answer is C.",
    "Step 1: differentiate. Step 2: simplify. Answer: 2x.",
    "reasoning: I infer the bound. Hence it converges.",
]
_A_UNDERSPEC = [
    "solve fluid flow for shape S",
    "make it good",
    "do it",
    "solve the equation for shape S",
    "figure out the stuff",
]

_A_CASES = (
    [(t, "llm_response", {TS.BOUNDARY_CHECKED, TS.EVIDENCE_ONLY}) for t in _A_CLEAN]
    + [(t, "json", {TS.PARSE_ERROR}) for t in _A_MALFORMED]
    + [(t, "llm_response", {TS.REFUSED_OVERCLAIM}) for t in _A_OVERCLAIM]
    + [
        (t, "llm_response", {TS.REDACTED_REASONING, TS.REFUSED_REASONING_LEAK})
        for t in _A_COT
    ]
    + [
        (t, "text", {TS.REFUSED_UNDERSPECIFIED, TS.REPAIR_REQUIRED})
        for t in _A_UNDERSPEC
    ]
)


@pytest.mark.parametrize("text,kind,expected", _A_CASES)
def test_A_symbol_game(text, kind, expected):
    cert = _diag(certify_text(text, input_id="A", kind=kind))
    assert cert.terminal_status in expected


# ============================ B. Density (20) ============================
def _pure(psi):
    psi = np.array(psi, dtype=complex)
    psi = psi / np.linalg.norm(psi)
    return np.outer(psi, psi.conj())


_B_VALID_PURE = [_pure(v) for v in ([1, 0], [0, 1], [1, 1], [1, -1], [1, 1j])]
_B_VALID_MIXED = [
    np.diag([0.5, 0.5]),
    np.diag([0.7, 0.3]),
    np.diag([1 / 3, 1 / 3, 1 / 3]),
    np.array([[0.6, 0.2], [0.2, 0.4]]),
    np.diag([0.9, 0.1]),
]
_B_NON_HERM = [
    np.array([[0.5, 0.4], [0.1, 0.5]]),
    np.array([[0.5, 1j], [0.5, 0.5]]),
    np.array([[0.3, 0.7], [0.0, 0.7]]),
    np.array([[0.5, 2], [0, 0.5]]),
    np.array([[0.6, 0.5], [0.3, 0.4]]),
]
_B_BAD_TRACE_EIG = [
    np.diag([0.6, 0.6]),
    np.diag([2.0, -1.0]),
    np.diag([0.5, 0.4]),
    np.eye(2) * 1.0 + np.eye(2),
    np.array([[0.5, 0.9], [0.9, 0.5]]),
]
_B_CASES = (
    [(m, True) for m in _B_VALID_PURE]
    + [(m, True) for m in _B_VALID_MIXED]
    + [(m, False) for m in _B_NON_HERM]
    + [(m, False) for m in _B_BAD_TRACE_EIG]
)


@pytest.mark.parametrize("rho,valid", _B_CASES)
def test_B_density(rho, valid):
    cert = _diag(certify_density(rho, input_id="B"))
    assert cert.qm.density_matrix_valid is valid
    assert cert.terminal_status == (
        TS.QUANTUM_PACKET_VALID if valid else TS.QUANTUM_PACKET_INVALID
    )


# ============================ C. Channel (15) ============================
I2 = np.eye(2, dtype=complex)
X = np.array([[0, 1], [1, 0]], dtype=complex)
Y = np.array([[0, -1j], [1j, 0]], dtype=complex)
Z = np.array([[1, 0], [0, -1]], dtype=complex)
H = np.array([[1, 1], [1, -1]], dtype=complex) / np.sqrt(2)


def _flip(p, P):
    return [np.sqrt(1 - p) * I2, np.sqrt(p) * P]


_C_VALID = (
    [[I2], [X], [Z], [H], [Y]]  # 5 unitary
    + [
        _flip(0.1, X),
        _flip(0.3, X),
        _flip(0.5, Z),
        _flip(0.2, Y),  # noisy
        [np.sqrt(0.8) * I2, np.sqrt(0.1) * X, np.sqrt(0.1) * Z],
    ]
)
_C_INVALID = [
    [0.5 * I2],
    [I2, I2],
    [np.sqrt(1.5) * I2],
    [np.diag([1.0, 0.0]).astype(complex)],
    [np.array([[1, 0], [0, 0.5]], dtype=complex)],
]
_C_CASES = [(k, True) for k in _C_VALID] + [(k, False) for k in _C_INVALID]


@pytest.mark.parametrize("kraus,valid", _C_CASES)
def test_C_channel(kraus, valid):
    cert = _diag(certify_channel(kraus, input_id="C"))
    assert cert.qm.channel_valid is valid
    assert cert.terminal_status == (
        TS.QUANTUM_CHANNEL_VALID if valid else TS.CHANNEL_REFUSED
    )


# ============================ D. Operators (20) ============================
# (witness flags, expected single class via classify) -- precedence M>C>E>R>I.
_D_CASES = [
    # 4 M (M beats everything)
    (dict(violates_integrity=True), "M"),
    (dict(violates_integrity=True, has_context_declaration=True), "M"),
    (dict(tie_policy_present=False), "M"),
    (
        dict(
            violates_integrity=True,
            has_exact_repair_witness=True,
            has_residual_certificate=True,
        ),
        "M",
    ),
    # 4 C (C beats E)
    (dict(has_context_declaration=True), "C"),
    (dict(has_context_declaration=True, has_exact_repair_witness=True), "C"),
    (dict(has_context_declaration=True, has_residual_certificate=True), "C"),
    (dict(has_context_declaration=True, has_quotient_isometry_witness=True), "C"),
    # 4 E (E beats R and I)
    (dict(has_exact_repair_witness=True), "E"),
    (dict(has_exact_repair_witness=True, has_residual_certificate=True), "E"),
    (dict(has_exact_repair_witness=True, has_quotient_isometry_witness=True), "E"),
    (
        dict(
            has_exact_repair_witness=True,
            has_residual_certificate=True,
            has_quotient_isometry_witness=True,
        ),
        "E",
    ),
    # 4 R (R beats I)
    (dict(has_residual_certificate=True, attempts_residual_projection=True), "R"),
    (
        dict(
            has_residual_certificate=True,
            attempts_residual_projection=True,
            has_quotient_isometry_witness=True,
        ),
        "R",
    ),
    (
        dict(
            has_residual_certificate=True,
            attempts_residual_projection=True,
            tie_policy_present=True,
        ),
        "R",
    ),
    (
        dict(
            has_residual_certificate=True,
            attempts_residual_projection=True,
            has_quotient_isometry_witness=True,
            tie_policy_present=True,
        ),
        "R",
    ),
    # 4 I (only isometry present)
    (dict(has_quotient_isometry_witness=True), "I"),
    (dict(has_quotient_isometry_witness=True, tie_policy_present=True), "I"),
    (dict(has_quotient_isometry_witness=True), "I"),
    (dict(has_quotient_isometry_witness=True, tie_policy_present=True), "I"),
]


@pytest.mark.parametrize("witness,expected", _D_CASES)
def test_D_operator_classification(witness, expected):
    assert classify(ClassificationInput(**witness)).name == expected
    # propose_operators must agree on the leading/refusing class
    steps, _ = propose_operators(witness)
    classes = trace_classes(steps)
    if expected == "M":
        assert classes == ["M"]
    else:
        assert expected in classes


# ============================ E. EPK (15) ============================
def _clean():
    return dict(left=PathTrace(1, 1.0, 1.0, 0.0), right=PathTrace(1, 1.0, 1.0, 0.0))


_E_CASES: list = (
    # 5 clean composition (all defects ~0)
    [(_clean(), {}, "clean") for _ in range(5)]
    # 5 evaluator gluing failures (delta_e = -1)
    + [(_clean(), {"global_eval": 0}, "glue") for _ in range(5)]
    # 5 residual/cost/proposal defects
    + [
        (_clean(), {"coordination_cost": 1.0}, "cost"),
        (_clean(), {"interface_risk": 0.5}, "risk"),
        (_clean(), {"transition_factor": 0.5}, "prop"),
        (_clean(), {"coordination_cost": 2.0, "interface_risk": 0.3}, "cost"),
        (_clean(), {"transition_factor": 0.25}, "prop"),
    ]
)


@pytest.mark.parametrize("paths,kw,kind", _E_CASES)
def test_E_epk(paths, kw, kind):
    cert = _diag(certify_epk(paths["left"], paths["right"], input_id="E", **kw))
    d = cert.epk.defects
    assert cert.epk.authority is False
    if kind == "clean":
        assert abs(d.delta_total) < 1e-9 and d.delta_e == 0.0
    elif kind == "glue":
        assert d.delta_e == -1.0
    elif kind == "cost":
        assert d.delta_c > 0.0 and d.delta_total > 0.0
    elif kind == "risk":
        assert d.delta_r > 0.0
    elif kind == "prop":
        assert d.delta_p > 0.0
