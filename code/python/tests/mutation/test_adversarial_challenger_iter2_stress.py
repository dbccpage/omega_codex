"""Milestone 5 Iteration 2 Adversarial Challenger Stress Harness.

Role: Empirical Challenger
Scope:
1. Adversarially stress test entanglement witness construction and verification in
   wdp.quantum_supplements.entanglement_witness:
   - All 4 Bell states (|phi+>, |phi->, |psi+>, |psi->) verifying negative eigenvalues
     in both Block A and Block B without false negatives.
   - Werner state parameter sweeps across p in [0, 1] verifying exact p = 1/3 boundary.
   - Separable and mixed states verifying zero false positives.
   - Witness operator properties: Hermitian, non-negative diagonals W_kk >= 0, Tr(W rho) < 0.
2. Adversarially stress test discrete packet routing and anti-cheat halting laws in
   wdp.standalone_calculi.prime_triad_router:
   - Immediate self-loops [('A', 'A')] return HALTED_LOOP / NOT_RETAINED.
   - k-cycle closures (2-cycles, 3-cycles, 5-cycles) return HALTED_LOOP / NOT_RETAINED.
   - Disconnected path jumps return INVALID_INPUT.
   - Float and non-rational inputs fail-closed with INVALID_INPUT without unhandled exceptions.

AuthorityEffect: None; exact rational arithmetic and claim hygiene.
"""

from __future__ import annotations

from fractions import Fraction
import numpy as np
import pytest

from wdp.core import (
    Accepted,
    GaussianRational,
    Outcome,
    RefusalCode,
    Refused,
)
from wdp.quantum_supplements import (
    construct_entanglement_witness,
    verify_entanglement_witness,
    partial_transpose_b,
)
from wdp.quantum_supplements.linalg_utils import (
    gmat_is_hermitian,
    gmat_mul,
    gmat_trace,
    gmat_zeros,
)
from wdp.standalone_calculi import (
    PrimeTriadRouter,
    route_packet,
    TerminalControlState,
)


# =====================================================================
# Helpers for Quantum State Construction
# =====================================================================

def _g(re, im=0) -> GaussianRational:
    return GaussianRational.from_parts(re if isinstance(re, Fraction) else Fraction(re, 1),
                                      im if isinstance(im, Fraction) else Fraction(im, 1))

def _zero() -> GaussianRational:
    return _g(0, 0)

def _pure_state_dm(amplitudes: tuple[GaussianRational, ...]) -> tuple[tuple[GaussianRational, ...], ...]:
    dim = len(amplitudes)
    mat = [[_zero()] * dim for _ in range(dim)]
    for i in range(dim):
        for j in range(dim):
            mat[i][j] = amplitudes[i] * amplitudes[j].conj()
    return tuple(tuple(r) for r in mat)

def _identity_dm(dim: int) -> tuple[tuple[GaussianRational, ...], ...]:
    inv_d = Fraction(1, dim)
    mat = [[_zero()] * dim for _ in range(dim)]
    for i in range(dim):
        mat[i][i] = _g(inv_d, 0)
    return tuple(tuple(r) for r in mat)

def _scale_dm(dm, factor: Fraction):
    f_g = _g(factor, 0)
    return tuple(tuple(cell * f_g for cell in row) for row in dm)

def _add_dm(dm1, dm2):
    dim = len(dm1)
    return tuple(tuple(dm1[i][j] + dm2[i][j] for j in range(dim)) for i in range(dim))


# =====================================================================
# 1. Quantum Entanglement Witness: All 4 Bell States
# =====================================================================

def test_adversarial_witness_all_four_bell_states():
    """Verify exact witness construction and detection across all 4 canonical Bell states.

    Block A states (coherence between |00> and |11> maps to (1, 2) under PT):
      - |phi+> = (|00> + |11>) / sqrt(2)
      - |phi-> = (|00> - |11>) / sqrt(2)

    Block B states (coherence between |01> and |10> maps to (0, 3) under PT):
      - |psi+> = (|01> + |10>) / sqrt(2)
      - |psi-> = (|01> - |10>) / sqrt(2)
    """
    zero = _zero()
    half = _g(Fraction(1, 2), 0)
    neg_half = _g(Fraction(-1, 2), 0)

    # 1. |phi+>
    rho_phi_plus = (
        (half, zero, zero, half),
        (zero, zero, zero, zero),
        (zero, zero, zero, zero),
        (half, zero, zero, half),
    )
    # 2. |phi->
    rho_phi_minus = (
        (half, zero, zero, neg_half),
        (zero, zero, zero, zero),
        (zero, zero, zero, zero),
        (neg_half, zero, zero, half),
    )
    # 3. |psi+>
    rho_psi_plus = (
        (zero, zero, zero, zero),
        (zero, half, half, zero),
        (zero, half, half, zero),
        (zero, zero, zero, zero),
    )
    # 4. |psi-> (Canonical Bell singlet)
    rho_psi_minus = (
        (zero, zero, zero, zero),
        (zero, half, neg_half, zero),
        (zero, neg_half, half, zero),
        (zero, zero, zero, zero),
    )

    bell_states = [
        ("|phi+> (Block A)", rho_phi_plus),
        ("|phi-> (Block A)", rho_phi_minus),
        ("|psi+> (Block B)", rho_psi_plus),
        ("|psi-> (Block B)", rho_psi_minus),
    ]

    for name, rho in bell_states:
        cert_out = construct_entanglement_witness(rho, 2, 2)
        assert cert_out.is_ok, f"{name}: construct_entanglement_witness refused"
        cert = cert_out.value

        # Invariant 1: Detected as entangled
        assert cert.is_entangled is True, f"{name}: False negative! is_entangled is False"

        # Invariant 2: Exact negative eigenvalue -1/2
        assert cert.entangled_value == Fraction(-1, 2), f"{name}: expected entangled_value -1/2, got {cert.entangled_value}"

        # Invariant 3: Witness operator is Hermitian
        w = cert.witness_w
        assert gmat_is_hermitian(w), f"{name}: witness operator W is not Hermitian"

        # Invariant 4: Non-negative diagonals W_kk >= 0 (Separable state non-negativity)
        for k in range(4):
            diag = w[k][k].re
            assert diag >= 0, f"{name}: negative diagonal W[{k}][{k}] = {diag}"
            assert w[k][k].im == 0, f"{name}: non-real diagonal W[{k}][{k}]"

        # Invariant 5: Trace with rho is strictly negative
        tr_w_rho = gmat_trace(gmat_mul(w, rho)).re
        assert tr_w_rho == Fraction(-1, 2), f"{name}: expected Tr(W rho) == -1/2, got {tr_w_rho}"

        # Invariant 6: Passes formal verification check
        v_out = verify_entanglement_witness(rho, w, 2, 2)
        assert v_out.is_ok and v_out.value is True, f"{name}: verify_entanglement_witness failed"


# =====================================================================
# 2. Quantum Entanglement Witness: Werner State Boundary Sweep
# =====================================================================

def test_adversarial_witness_werner_state_exact_boundary():
    """Verify Werner state entanglement threshold at p = 1/3:
    rho_W(p) = p |psi-><psi-| + (1-p)/4 I_4
    - For p <= 1/3: separable, lambda_- >= 0 -> is_entangled=False.
    - For p > 1/3: entangled, lambda_- = (1 - 3p)/4 < 0 -> is_entangled=True.
    """
    zero = _zero()
    half = _g(Fraction(1, 2), 0)
    neg_half = _g(Fraction(-1, 2), 0)

    # Singlet projector
    p_singlet = (
        (zero, zero, zero, zero),
        (zero, half, neg_half, zero),
        (zero, neg_half, half, zero),
        (zero, zero, zero, zero),
    )
    i4 = _identity_dm(4)

    # 1. Separable regime: p in [0, 1/3]
    separable_ps = [
        Fraction(0, 1),
        Fraction(1, 10),
        Fraction(1, 5),
        Fraction(1, 4),
        Fraction(3, 10),
        Fraction(1, 3),  # Exact boundary
    ]
    for p in separable_ps:
        rho_w = _add_dm(_scale_dm(p_singlet, p), _scale_dm(i4, Fraction(1, 1) - p))
        cert_out = construct_entanglement_witness(rho_w, 2, 2)
        assert cert_out.is_ok, f"Werner p={p}: construct refused"
        cert = cert_out.value
        assert cert.is_entangled is False, f"Werner p={p} <= 1/3 falsely reported as entangled! val={cert.entangled_value}"
        assert cert.entangled_value == Fraction(0, 1), f"Werner p={p} separable value should be 0"

    # 2. Entangled regime: p in (1/3, 1]
    entangled_ps = [
        Fraction(7, 20),   # 0.35 > 1/3
        Fraction(2, 5),    # 0.40 > 1/3
        Fraction(1, 2),    # 0.50 > 1/3
        Fraction(3, 5),    # 0.60 > 1/3
        Fraction(3, 4),    # 0.75 > 1/3
        Fraction(9, 10),   # 0.90 > 1/3
        Fraction(1, 1),    # 1.00 (pure singlet)
    ]
    for p in entangled_ps:
        rho_w = _add_dm(_scale_dm(p_singlet, p), _scale_dm(i4, Fraction(1, 1) - p))
        cert_out = construct_entanglement_witness(rho_w, 2, 2)
        assert cert_out.is_ok, f"Werner p={p}: construct refused"
        cert = cert_out.value
        assert cert.is_entangled is True, f"Werner p={p} > 1/3 failed to be detected as entangled!"

        expected_lambda = (Fraction(1, 1) - 3 * p) / 4
        assert cert.entangled_value == expected_lambda, f"Werner p={p}: expected {expected_lambda}, got {cert.entangled_value}"

        w = cert.witness_w
        assert gmat_is_hermitian(w), f"Werner p={p}: witness not Hermitian"
        for k in range(4):
            assert w[k][k].re >= 0, f"Werner p={p}: witness diagonal negative at {k}"

        v_out = verify_entanglement_witness(rho_w, w, 2, 2)
        assert v_out.is_ok and v_out.value is True, f"Werner p={p}: verification failed"


def test_adversarial_witness_phi_plus_werner_state():
    """Verify Werner state based on |phi+> (Block A coherence) also respects p = 1/3 boundary."""
    zero = _zero()
    half = _g(Fraction(1, 2), 0)
    p_phi_plus = (
        (half, zero, zero, half),
        (zero, zero, zero, zero),
        (zero, zero, zero, zero),
        (half, zero, zero, half),
    )
    i4 = _identity_dm(4)

    # Sub-boundary
    rho_sep = _add_dm(_scale_dm(p_phi_plus, Fraction(1, 4)), _scale_dm(i4, Fraction(3, 4)))
    cert_sep = construct_entanglement_witness(rho_sep, 2, 2)
    assert cert_sep.is_ok
    assert cert_sep.value.is_entangled is False

    # Super-boundary
    rho_ent = _add_dm(_scale_dm(p_phi_plus, Fraction(3, 5)), _scale_dm(i4, Fraction(2, 5)))
    cert_ent = construct_entanglement_witness(rho_ent, 2, 2)
    assert cert_ent.is_ok
    assert cert_ent.value.is_entangled is True
    assert cert_ent.value.entangled_value == (Fraction(1, 1) - 3 * Fraction(3, 5)) / 4  # -1/5


# =====================================================================
# 3. Quantum Entanglement Witness: Separable States Zero False Positives
# =====================================================================

def test_adversarial_witness_separable_states_zero_false_positives():
    """Verify zero false positives across wide class of separable and product states."""
    zero = _zero()
    one = _g(1, 0)
    half = _g(Fraction(1, 2), 0)

    # Computational basis states
    e00 = _pure_state_dm((one, zero, zero, zero))
    e01 = _pure_state_dm((zero, one, zero, zero))
    e10 = _pure_state_dm((zero, zero, one, zero))
    e11 = _pure_state_dm((zero, zero, zero, one))

    # Superposition product states: |+> x |+>, |+> x |->, etc.
    # |+> = (|0> + |1>)/sqrt(2), |-> = (|0> - |1>)/sqrt(2)
    # |++> = 1/2 (|00> + |01> + |10> + |11>)
    plus_plus = (
        (half * half, half * half, half * half, half * half),
        (half * half, half * half, half * half, half * half),
        (half * half, half * half, half * half, half * half),
        (half * half, half * half, half * half, half * half),
    )
    # |+-> = 1/2 (|00> - |01> + |10> - |11>)
    plus_minus = (
        (half * half, -half * half, half * half, -half * half),
        (-half * half, half * half, -half * half, half * half),
        (half * half, -half * half, half * half, -half * half),
        (-half * half, half * half, -half * half, half * half),
    )

    # Diagonal classical mixtures (separable)
    mix_diag1 = _add_dm(_scale_dm(e00, Fraction(1, 2)), _scale_dm(e11, Fraction(1, 2)))
    mix_diag2 = _add_dm(_scale_dm(e01, Fraction(3, 4)), _scale_dm(e10, Fraction(1, 4)))
    maximally_mixed = _identity_dm(4)

    test_states = [
        ("|00>", e00),
        ("|01>", e01),
        ("|10>", e10),
        ("|11>", e11),
        ("|++>", plus_plus),
        ("|+->", plus_minus),
        ("1/2 |00><00| + 1/2 |11><11|", mix_diag1),
        ("3/4 |01><01| + 1/4 |10><10|", mix_diag2),
        ("1/4 I_4", maximally_mixed),
    ]

    for name, rho in test_states:
        cert_out = construct_entanglement_witness(rho, 2, 2)
        assert cert_out.is_ok, f"{name}: construct refused"
        cert = cert_out.value
        assert cert.is_entangled is False, f"{name}: False positive! Reported as entangled with value {cert.entangled_value}"


# =====================================================================
# 4. Quantum Entanglement Witness: Verification Oracle & Tampering Stress
# =====================================================================

def test_adversarial_witness_tampering_rejection():
    """Verify that verify_entanglement_witness strictly catches and rejects invalid/tampered witnesses."""
    zero = _zero()
    half = _g(Fraction(1, 2), 0)
    neg_half = _g(Fraction(-1, 2), 0)

    rho_singlet = (
        (zero, zero, zero, zero),
        (zero, half, neg_half, zero),
        (zero, neg_half, half, zero),
        (zero, zero, zero, zero),
    )

    cert = construct_entanglement_witness(rho_singlet, 2, 2).value
    valid_w = cert.witness_w

    # Valid witness passes
    assert verify_entanglement_witness(rho_singlet, valid_w, 2, 2).is_ok

    # Tamper 1: Non-Hermitian witness
    bad_herm = list(list(r) for r in valid_w)
    bad_herm[0][3] = _g(1, 1)  # Break Hermiticity
    v_herm = verify_entanglement_witness(rho_singlet, tuple(tuple(r) for r in bad_herm), 2, 2)
    assert not v_herm.is_ok
    assert v_herm.code == RefusalCode.CERTIFICATE_MISMATCH
    assert "Witness W must be Hermitian" in v_herm.message

    # Tamper 2: Non-negative trace on target state
    negated_w = tuple(tuple(-cell for cell in row) for row in valid_w)
    v_pos = verify_entanglement_witness(rho_singlet, negated_w, 2, 2)
    assert not v_pos.is_ok
    assert v_pos.code == RefusalCode.CERTIFICATE_MISMATCH
    assert "is not strictly negative" in v_pos.message

    # Tamper 3: Negative diagonal element (violates non-negativity on product states)
    bad_diag = list(list(r) for r in valid_w)
    bad_diag[0][0] = _g(-1, 0)
    v_diag = verify_entanglement_witness(rho_singlet, tuple(tuple(r) for r in bad_diag), 2, 2)
    assert not v_diag.is_ok
    assert v_diag.code == RefusalCode.CERTIFICATE_MISMATCH
    assert "negative on separable state" in v_diag.message


# =====================================================================
# 5. Prime Triad Router: Immediate Self-Loops
# =====================================================================

def test_adversarial_router_immediate_self_loops():
    """Verify that immediate self-loops [('A', 'A')] return HALTED_LOOP and Refused(NOT_RETAINED)."""
    packet = {"authority_effect": "None", "step_curvature": Fraction(1, 10)}
    budgets = {"max_fuel": 100, "max_curvature": Fraction(10, 1), "max_loss": 50}

    # 1. Single edge self-loop
    res_single = route_packet(packet, [("A", "A")], budgets)
    assert not res_single.is_ok
    assert res_single.code == RefusalCode.NOT_RETAINED
    assert "Loop trap detected at node 'A'" in res_single.message

    # 2. Self-loop in middle of route
    res_mid = route_packet(packet, [("A", "B"), ("B", "B"), ("B", "C")], budgets)
    assert not res_mid.is_ok
    assert res_mid.code == RefusalCode.NOT_RETAINED
    assert "Loop trap detected at node 'B'" in res_mid.message

    # 3. Self-loop at final edge
    res_fin = route_packet(packet, [("A", "B"), ("B", "C"), ("C", "C")], budgets)
    assert not res_fin.is_ok
    assert res_fin.code == RefusalCode.NOT_RETAINED
    assert "Loop trap detected at node 'C'" in res_fin.message


# =====================================================================
# 6. Prime Triad Router: k-Cycle Halting Invariants
# =====================================================================

def test_adversarial_router_k_cycles_halting():
    """Verify that cycle-closing final edges across 2-cycles, 3-cycles, 5-cycles halt with HALTED_LOOP."""
    packet = {"authority_effect": "None", "step_curvature": Fraction(1, 10)}
    budgets = {"max_fuel": 100, "max_curvature": Fraction(10, 1), "max_loss": 50}

    # 2-cycle: A -> B -> A
    cycle_2 = [("A", "B"), ("B", "A")]
    res_2 = route_packet(packet, cycle_2, budgets)
    assert not res_2.is_ok
    assert res_2.code == RefusalCode.NOT_RETAINED
    assert "Loop trap detected at node 'A'" in res_2.message

    # 3-cycle: A -> B -> C -> A
    cycle_3 = [("A", "B"), ("B", "C"), ("C", "A")]
    res_3 = route_packet(packet, cycle_3, budgets)
    assert not res_3.is_ok
    assert res_3.code == RefusalCode.NOT_RETAINED
    assert "Loop trap detected at node 'A'" in res_3.message

    # 4-cycle: A -> B -> C -> D -> A
    cycle_4 = [("A", "B"), ("B", "C"), ("C", "D"), ("D", "A")]
    res_4 = route_packet(packet, cycle_4, budgets)
    assert not res_4.is_ok
    assert res_4.code == RefusalCode.NOT_RETAINED
    assert "Loop trap detected at node 'A'" in res_4.message

    # 5-cycle: A -> B -> C -> D -> E -> A
    cycle_5 = [("A", "B"), ("B", "C"), ("C", "D"), ("D", "E"), ("E", "A")]
    res_5 = route_packet(packet, cycle_5, budgets)
    assert not res_5.is_ok
    assert res_5.code == RefusalCode.NOT_RETAINED
    assert "Loop trap detected at node 'A'" in res_5.message

    # Non-origin cycle closure: A -> B -> C -> D -> B (closes back to intermediate node B)
    cycle_mid = [("A", "B"), ("B", "C"), ("C", "D"), ("D", "B")]
    res_mid = route_packet(packet, cycle_mid, budgets)
    assert not res_mid.is_ok
    assert res_mid.code == RefusalCode.NOT_RETAINED
    assert "Loop trap detected at node 'B'" in res_mid.message

    # Cycle with continuation: A -> B -> C -> A -> D (caught at edge 3)
    cycle_cont = [("A", "B"), ("B", "C"), ("C", "A"), ("A", "D")]
    res_cont = route_packet(packet, cycle_cont, budgets)
    assert not res_cont.is_ok
    assert res_cont.code == RefusalCode.NOT_RETAINED
    assert "Loop trap detected at node 'A'" in res_cont.message


# =====================================================================
# 7. Prime Triad Router: Disconnected Transitions
# =====================================================================

def test_adversarial_router_disconnected_transitions():
    """Verify that disconnected path transitions are refused with INVALID_INPUT."""
    packet = {"authority_effect": "None", "step_curvature": Fraction(1, 10)}
    budgets = {"max_fuel": 100, "max_curvature": Fraction(10, 1), "max_loss": 50}

    # 1. Immediate jump: ('A', 'B') followed by ('C', 'D')
    jump_1 = [("A", "B"), ("C", "D")]
    res_1 = route_packet(packet, jump_1, budgets)
    assert not res_1.is_ok
    assert res_1.code == RefusalCode.INVALID_INPUT
    assert "Disconnected path transition from 'B' to 'C'" in res_1.message

    # 2. Later jump: A -> B -> C then jump to X -> Y
    jump_2 = [("A", "B"), ("B", "C"), ("X", "Y")]
    res_2 = route_packet(packet, jump_2, budgets)
    assert not res_2.is_ok
    assert res_2.code == RefusalCode.INVALID_INPUT
    assert "Disconnected path transition from 'C' to 'X'" in res_2.message

    # 3. Malformed edge structures
    malformed_edges = [
        [("A", "B"), ("C",)],             # 1-tuple
        [("A", "B"), ("C", "D", "E")],     # 3-tuple
        [("A", "B"), "CD"],                # string instead of tuple
        [("A", "B"), 123],                 # integer instead of tuple
    ]
    for bad_path in malformed_edges:
        res_bad = route_packet(packet, bad_path, budgets)
        assert not res_bad.is_ok
        assert res_bad.code == RefusalCode.INVALID_INPUT


# =====================================================================
# 8. Prime Triad Router: Float Rejection & Firewall Shielding
# =====================================================================

def test_adversarial_router_float_and_non_rational_firewall():
    """Verify that float inputs across budgets and packet fail-closed with INVALID_INPUT without unhandled exceptions."""
    packet_valid = {"authority_effect": "None", "step_curvature": Fraction(1, 10)}
    budgets_valid = {"max_fuel": 100, "max_curvature": Fraction(10, 1), "max_loss": 50}
    path_valid = [("A", "B"), ("B", "C")]

    # Adversarial floats to test across all numeric roles
    adversarial_floats = [
        0.5,
        1.0,
        -3.14,
        1e-10,
        float("inf"),
        float("-inf"),
        float("nan"),
        np.float64(10.0),
        np.float32(0.5),
    ]

    # 1. Float in budgets: max_fuel
    for f in adversarial_floats:
        res = route_packet(packet_valid, path_valid, {"max_fuel": f, "max_curvature": Fraction(10, 1), "max_loss": 50})
        assert not res.is_ok
        assert res.code == RefusalCode.INVALID_INPUT

    # 2. Float in budgets: max_curvature
    for f in adversarial_floats:
        res = route_packet(packet_valid, path_valid, {"max_fuel": 100, "max_curvature": f, "max_loss": 50})
        assert not res.is_ok
        assert res.code == RefusalCode.INVALID_INPUT

    # 3. Float in budgets: max_loss
    for f in adversarial_floats:
        res = route_packet(packet_valid, path_valid, {"max_fuel": 100, "max_curvature": Fraction(10, 1), "max_loss": f})
        assert not res.is_ok
        assert res.code == RefusalCode.INVALID_INPUT

    # 4. Float in packet: step_curvature
    for f in adversarial_floats:
        res = route_packet({"authority_effect": "None", "step_curvature": f}, path_valid, budgets_valid)
        assert not res.is_ok
        assert res.code == RefusalCode.INVALID_INPUT

    # 5. Float in packet: step_loss_dim
    for f in adversarial_floats:
        res = route_packet({"authority_effect": "None", "step_curvature": Fraction(1, 10), "step_loss_dim": f}, path_valid, budgets_valid)
        assert not res.is_ok
        assert res.code == RefusalCode.INVALID_INPUT

    # 6. Booleans in integer/rational roles
    for b in [True, False, np.bool_(True), np.bool_(False)]:
        res_b_fuel = route_packet(packet_valid, path_valid, {"max_fuel": b})
        assert not res_b_fuel.is_ok
        assert res_b_fuel.code == RefusalCode.INVALID_INPUT

        res_b_curv = route_packet(packet_valid, path_valid, {"max_curvature": b})
        assert not res_b_curv.is_ok
        assert res_b_curv.code == RefusalCode.INVALID_INPUT

    # 7. Non-dict packet or non-sequence path
    for bad_packet in [0.5, "not_a_dict", [1, 2, 3], None]:
        res_p = route_packet(bad_packet, path_valid, budgets_valid)
        assert not res_p.is_ok
        assert res_p.code == RefusalCode.INVALID_INPUT

    for bad_path in [0.5, "not_a_sequence", 123, None]:
        res_seq = route_packet(packet_valid, bad_path, budgets_valid)
        assert not res_seq.is_ok
        assert res_seq.code == RefusalCode.INVALID_INPUT


# =====================================================================
# 9. Quantum Entanglement Witness: Complex Phase & Rational Rotated States
# =====================================================================

def test_adversarial_witness_complex_phase_bell_states():
    """Verify witness construction on Bell states with complex phases in Gaussian rationals.

    |phi+_i> = (|00> + i|11>) / sqrt(2)
    |psi+_i> = (|01> + i|10>) / sqrt(2)
    """
    zero = _zero()
    half = _g(Fraction(1, 2), 0)
    i_half = _g(0, Fraction(1, 2))
    neg_i_half = _g(0, Fraction(-1, 2))

    # |phi+_i>: coherences at (0, 3) = -i/2, (3, 0) = +i/2
    rho_phi_i = (
        (half, zero, zero, neg_i_half),
        (zero, zero, zero, zero),
        (zero, zero, zero, zero),
        (neg_i_half.conj(), zero, zero, half),
    )
    cert_phi = construct_entanglement_witness(rho_phi_i, 2, 2)
    assert cert_phi.is_ok
    assert cert_phi.value.is_entangled is True
    assert cert_phi.value.entangled_value == Fraction(-1, 2)
    assert verify_entanglement_witness(rho_phi_i, cert_phi.value.witness_w, 2, 2).is_ok

    # |psi+_i>: coherences at (1, 2) = -i/2, (2, 1) = +i/2
    rho_psi_i = (
        (zero, zero, zero, zero),
        (zero, half, neg_i_half, zero),
        (zero, neg_i_half.conj(), half, zero),
        (zero, zero, zero, zero),
    )
    cert_psi = construct_entanglement_witness(rho_psi_i, 2, 2)
    assert cert_psi.is_ok
    assert cert_psi.value.is_entangled is True
    assert cert_psi.value.entangled_value == Fraction(-1, 2)
    assert verify_entanglement_witness(rho_psi_i, cert_psi.value.witness_w, 2, 2).is_ok


def test_adversarial_witness_arbitrary_rational_entangled_states():
    """Verify witness on non-maximally entangled pure states with Pythagorean coefficients.

    |psi> = 3/5 |00> + 4/5 |11>
    Coherence = 12/25 at (0, 3) and (3, 0).
    Partial transpose puts 12/25 at (1, 2) and (2, 1) with diagonal elements 0.
    lambda_- = -12/25 < 0.
    """
    zero = _zero()
    p00 = _g(Fraction(9, 25), 0)
    p11 = _g(Fraction(16, 25), 0)
    coh = _g(Fraction(12, 25), 0)

    rho_pyth = (
        (p00, zero, zero, coh),
        (zero, zero, zero, zero),
        (zero, zero, zero, zero),
        (coh, zero, zero, p11),
    )
    cert = construct_entanglement_witness(rho_pyth, 2, 2)
    assert cert.is_ok
    assert cert.value.is_entangled is True
    assert cert.value.entangled_value == Fraction(-12, 25)
    w = cert.value.witness_w
    assert gmat_is_hermitian(w)
    for k in range(4):
        assert w[k][k].re >= 0
    assert verify_entanglement_witness(rho_pyth, w, 2, 2).is_ok


def test_adversarial_witness_infinitesimal_boundary_epsilon():
    """Verify sharp resolution around p = 1/3 at epsilon = 1/300."""
    p_singlet = (
        (_zero(), _zero(), _zero(), _zero()),
        (_zero(), _g(Fraction(1, 2), 0), _g(Fraction(-1, 2), 0), _zero()),
        (_zero(), _g(Fraction(-1, 2), 0), _g(Fraction(1, 2), 0), _zero()),
        (_zero(), _zero(), _zero(), _zero()),
    )
    i4 = _identity_dm(4)

    # 1. p = 1/3 - 1/300 = 99/300 = 33/100 (Separable)
    p_below = Fraction(33, 100)
    rho_below = _add_dm(_scale_dm(p_singlet, p_below), _scale_dm(i4, Fraction(1, 1) - p_below))
    cert_below = construct_entanglement_witness(rho_below, 2, 2)
    assert cert_below.is_ok
    assert cert_below.value.is_entangled is False

    # 2. p = 1/3 + 1/300 = 101/300 (Entangled)
    p_above = Fraction(101, 300)
    rho_above = _add_dm(_scale_dm(p_singlet, p_above), _scale_dm(i4, Fraction(1, 1) - p_above))
    cert_above = construct_entanglement_witness(rho_above, 2, 2)
    assert cert_above.is_ok
    assert cert_above.value.is_entangled is True
    assert cert_above.value.entangled_value == (Fraction(1, 1) - 3 * p_above) / 4  # -1/400


# =====================================================================
# 10. Prime Triad Router: Six Anti-Cheat Laws Comprehensive Coverage
# =====================================================================

def test_adversarial_router_all_six_laws():
    """Verify that all 6 Anti-Cheat Laws of Prime 002 are enforced correctly and consistently."""
    # Law 1: Curvature Budget Depletion
    p_curv = {"authority_effect": "None", "step_curvature": Fraction(6, 1)}
    b_curv = {"max_fuel": 100, "max_curvature": Fraction(5, 1), "max_loss": 50}
    res_l1 = route_packet(p_curv, [("A", "B")], b_curv)
    assert not res_l1.is_ok
    assert res_l1.code == RefusalCode.BUDGET_EXHAUSTED
    assert "Curvature budget depleted" in res_l1.message

    # Law 2: Fuel Exhaustion
    p_fuel = {"authority_effect": "None", "step_curvature": Fraction(1, 10)}
    b_fuel = {"max_fuel": 1, "max_curvature": Fraction(10, 1), "max_loss": 50}
    res_l2 = route_packet(p_fuel, [("A", "B"), ("B", "C")], b_fuel)
    assert not res_l2.is_ok
    assert res_l2.code == RefusalCode.BUDGET_EXHAUSTED
    assert "Energy / fuel budget exhausted" in res_l2.message

    # Law 3: Loop Trap / Stuttering Detection
    p_loop = {"authority_effect": "None", "step_curvature": Fraction(1, 10)}
    b_loop = {"max_fuel": 100, "max_curvature": Fraction(10, 1), "max_loss": 50}
    res_l3 = route_packet(p_loop, [("A", "B"), ("B", "A")], b_loop)
    assert not res_l3.is_ok
    assert res_l3.code == RefusalCode.NOT_RETAINED
    assert "Loop trap detected" in res_l3.message

    # Law 4: Loss Ledger Overflow
    p_loss = {"authority_effect": "None", "step_curvature": Fraction(1, 10), "step_loss_dim": 20}
    b_loss = {"max_fuel": 100, "max_curvature": Fraction(10, 1), "max_loss": 10}
    res_l4 = route_packet(p_loss, [("A", "B")], b_loss)
    assert not res_l4.is_ok
    assert res_l4.code == RefusalCode.BUDGET_EXHAUSTED
    assert "Loss ledger overflow" in res_l4.message

    # Law 5: Authority Laundering Rejection
    p_auth = {"authority_effect": "CosmicAuthority", "step_curvature": Fraction(1, 10)}
    res_l5 = route_packet(p_auth, [("A", "B")], b_loop)
    assert not res_l5.is_ok
    assert res_l5.code == RefusalCode.SCOPE_VIOLATION
    assert "Authority laundering rejected" in res_l5.message

    # Law 6: Unpaid Interface Halt
    p_unpaid = {"authority_effect": "None", "unpaid_interface": True, "step_curvature": Fraction(1, 10)}
    res_l6 = route_packet(p_unpaid, [("A", "B")], b_loop)
    assert not res_l6.is_ok
    assert res_l6.code == RefusalCode.CERTIFICATE_MISMATCH
    assert "Unpaid interface" in res_l6.message

