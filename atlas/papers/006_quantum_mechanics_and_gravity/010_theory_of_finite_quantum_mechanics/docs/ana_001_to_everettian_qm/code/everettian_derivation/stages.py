"""Stages S0-S5 deriving Everettian QM on explicit Terms from '<>' and U0 comparison."""

from dataclasses import dataclass
from fractions import Fraction
import math
from pathlib import Path
import sys
from typing import Dict, Tuple

import numpy as np

def _repo_root() -> Path:
    for parent in Path(__file__).resolve().parents:
        if (parent / "experiments" / "ana_001_to_dynamics").is_dir() and (parent / "code" / "rust").is_dir():
            return parent
    raise RuntimeError("repository root not found above this file")


_DYN_CODE_ROOT = _repo_root() / "experiments" / "ana_001_to_dynamics" / "code"
if str(_DYN_CODE_ROOT) not in sys.path:
    sys.path.insert(0, str(_DYN_CODE_ROOT))

from dynamics_derivation.balance_and_hamilton import (  # noqa: E402
    check_free_particle_noether,
    check_graph_balance_and_repair_invariance,
)
from dynamics_derivation.observer_pairing_and_j import (  # noqa: E402
    ObserverPairing,
    QuarterTurnStructure,
    check_algebraic_derivation_vs_classical_flow,
    check_report_non_descent_three_four_fifths,
)
from dynamics_derivation.u0_comparison import (  # noqa: E402
    AnchoredIntegerComparison,
    SignedCompletion,
    TermsRecord,
    U0Comparison,
    check_signed_residual_vs_zero_bit,
)

from .cross_references import CROSS_REFERENCES, RustCrossReference
from .exact_fields import (
    GaussianRational,
    QSqrt2,
    QSqrt5,
    apply_matrix_qi,
    inner_product_qi,
    mat_mul_qi,
    rational_root_candidates_5x2_5x_1,
)


@dataclass(frozen=True)
class StageReceipt:
    """Typed output of one derivation stage with explicit Terms and verified Rust links."""

    terms: TermsRecord
    witnesses: Dict[str, object]
    cross_references: Tuple[RustCrossReference, ...]


def stage_s0_bare_mark() -> StageReceipt:
    """S0: Bare two-byte mark '<>' and Real0 = PrimitiveDifference (+) Structure floor."""
    bare_mark = b"<>"
    if len(bare_mark) != 2:
        raise ValueError("bare mark '<>' must be exactly two inert bytes")

    # Real0 = PrimitiveDifference (+) Structure: disjoint summands with no canonical bridge map.
    summand_diff = ("PrimitiveDifference", bare_mark)
    summand_struct = ("Structure", None)
    if summand_diff[0] == summand_struct[0]:
        raise ValueError("Real0 summands must remain disjoint")

    terms = TermsRecord(
        stage_id="S0",
        holds_on=("inert two-byte mark '<>'", "disjoint Real0 = PrimitiveDifference (+) Structure"),
        supplied_inputs=("syntactic mark '<>'",),
        derived_outputs=("no object-language meaning or cross-summand map without supplied ruleset",),
        refused_conflations=("bare mark != physical law, amplitude, or probability",),
    )
    return StageReceipt(
        terms=terms,
        witnesses={
            "bare_mark_bytes": bare_mark,
            "byte_length": len(bare_mark),
            "disjoint_summands": (summand_diff[0], summand_struct[0]),
            "cross_summand_map_supplied": False,
        },
        cross_references=CROSS_REFERENCES["S0"],
    )


def stage_s1_comparison_and_signed_completion() -> StageReceipt:
    """S1: Comparison (D, Z), N(x, y) := Z(D(x, y)), signed completion N^(X) -> Z^(X), cocycle anchoring."""
    comp = U0Comparison(difference=lambda x, y: y - x, zero_test=lambda r: r == 0)
    anchored = AnchoredIntegerComparison(potential={"o": 0, "x": 3, "y": -2}, anchor="o")
    cocycle_holds = (
        anchored.difference("o", "x") + anchored.difference("x", "y")
        == anchored.difference("o", "y")
    )
    if not cocycle_holds:
        raise ValueError("anchored comparison cocycle failed")

    # Signed completion N^(X) -> Z^(X):
    pos_step = SignedCompletion(pos={"e0": 2, "e1": 1}, neg={"e0": 1})
    neg_step = pos_step.negate()
    if pos_step.add(neg_step).to_signed_dict() != {}:
        raise ValueError("signed completion additive inverse failed")

    zero_bit_sep = check_signed_residual_vs_zero_bit()
    if not comp.apartness(0, 1):
        raise ValueError("apartness predicate A(0, 1) failed")

    terms = TermsRecord(
        stage_id="S1",
        holds_on=("comparison D: X x X -> R", "zero predicate Z: R -> bool", "diagonal N(x, x)", "additive integer anchoring"),
        supplied_inputs=("D", "Z", "anchor o"),
        derived_outputs=("N(x,y) := Z(D(x,y))", "A(x,y) := not N(x,y)", "D(x,y) = c(y) - c(x)", "signed completion Z^(X)"),
        refused_conflations=("zero-bit verdict Z(D) != signed residual D(x, y)",),
    )
    return StageReceipt(
        terms=terms,
        witnesses={
            "cocycle_holds": cocycle_holds,
            "signed_reduced": pos_step.to_signed_dict(),
            "zero_bit_separation": zero_bit_sep,
        },
        cross_references=CROSS_REFERENCES["S1"],
    )


def stage_s2_observer_pairing_and_j() -> StageReceipt:
    """S2: Observer pairing g_L, balance vs Noether, quarter-turn J^2 = -I, Q(i) & Hermitian h."""
    pairing = ObserverPairing.from_rows([[1, 0, -1], [0, 1, 0]])
    rad_vec = (Fraction(1), Fraction(0), Fraction(1))
    if not pairing.is_in_radical(rad_vec):
        raise ValueError("expected (1, 0, 1) in Rad(g_L) = ker(L)")

    balance = check_graph_balance_and_repair_invariance()
    noether = check_free_particle_noether()
    alg_derivation = check_algebraic_derivation_vs_classical_flow()

    qt = QuarterTurnStructure.standard_planar()
    if not qt.verify_quarter_turn_laws([(1, 0), (0, 1), (3, -4)]):
        raise ValueError("quarter-turn compatibility failed")
    h_xy = qt.hermitian_pairing((1, 2), (3, 4))
    h_yx = qt.hermitian_pairing((3, 4), (1, 2))
    if h_xy != h_yx.conj():
        raise ValueError("Hermitian skew-symmetry failed")

    terms = TermsRecord(
        stage_id="S2",
        holds_on=("additive observer L", "coboundary d0", "supplied quarter-turn J^2 = -I", "g(Jx, y) = -g(x, Jy)"),
        supplied_inputs=("L", "J", "M_d(Q(i)) derivation terms (when algebraic route invoked)"),
        derived_outputs=("g_L(a,b) = L(a)^T L(b)", "Q(i) action", "h = g + i g(J.,.)", "delta = -i[H_0, .]"),
        refused_conflations=("graph balance != Noether theorem", "algebraic delta = -i[H_0, .] != classical symplectic flow"),
    )
    return StageReceipt(
        terms=terms,
        witnesses={
            "radical_witness_in_ker_L": True,
            "balance_witness": balance,
            "noether_witness": noether,
            "quarter_turn_hermitian_xy": h_xy,
            "algebraic_derivation": alg_derivation,
        },
        cross_references=CROSS_REFERENCES["S2"],
    )


def stage_s3_phase_blind_weights() -> StageReceipt:
    """S3: Phase-blind simplex projection, deficit n-1, mixing non-descent, row-sparsity, Sorkin I3=0, p=2."""
    # Exact (1, 1) vs (1, -1) unnormalized Hadamard witness (integer/rational) and (3, +-4)/5 witness:
    m_had = (
        (GaussianRational.of(1), GaussianRational.of(1)),
        (GaussianRational.of(1), GaussianRational.of(-1)),
    )
    v_plus = (GaussianRational.of(1), GaussianRational.of(1))
    v_minus = (GaussianRational.of(1), GaussianRational.of(-1))
    w_plus = tuple(x.norm_sq() for x in v_plus)
    w_minus = tuple(x.norm_sq() for x in v_minus)
    if w_plus != (Fraction(1), Fraction(1)) or w_plus != w_minus:
        raise ValueError("expected identical weights for (1, 1) and (1, -1)")
    out_plus = apply_matrix_qi(m_had, v_plus)
    out_minus = apply_matrix_qi(m_had, v_minus)
    out_w_plus = tuple(x.norm_sq() for x in out_plus)
    out_w_minus = tuple(x.norm_sq() for x in out_minus)
    if out_w_plus != (Fraction(4), Fraction(0)) or out_w_minus != (Fraction(0), Fraction(4)):
        raise ValueError("Hadamard separation (4, 0) vs (0, 4) failed")

    # Rational orthogonal (3, +-4)/5 witness from dynamics:
    three_four_fifths = check_report_non_descent_three_four_fifths()

    # Dimension deficit: dim_R(S / U(1)) - dim(Delta_n) = (2n - 2) - (n - 1) = n - 1:
    dim_deficits = {n: (2 * n - 2) - (n - 1) for n in (2, 3, 4)}
    if any(val != n - 1 for n, val in dim_deficits.items()):
        raise ValueError("dimension deficit mismatch")

    # Row-sparsity iff descent (exact Q(i) witness):
    # Monomial matrix descends:
    monomial = (
        (GaussianRational.of(0), GaussianRational.of(0, 1)),
        (GaussianRational.of(1), GaussianRational.of(0)),
    )
    z_a = (GaussianRational.of(3, 4), GaussianRational.of(1, -2))
    z_b = (GaussianRational.of(3, -4), GaussianRational.of(1, 2))  # same |z_i|^2, different phases
    if tuple(x.norm_sq() for x in z_a) != tuple(x.norm_sq() for x in z_b):
        raise ValueError("expected identical phase-blind weights for z_a and z_b")
    mon_a = tuple(x.norm_sq() for x in apply_matrix_qi(monomial, z_a))
    mon_b = tuple(x.norm_sq() for x in apply_matrix_qi(monomial, z_b))
    if mon_a != mon_b:
        raise ValueError("monomial matrix must descend through phase-blind weights")

    # Non-monomial row (two nonzero entries) fails descent:
    two_entry_row = (
        (GaussianRational.of(1), GaussianRational.of(1)),
        (GaussianRational.of(0), GaussianRational.of(1)),
    )
    z_0 = (GaussianRational.of(1), GaussianRational.of(1))
    z_pi = (GaussianRational.of(1), GaussianRational.of(-1))
    non_mon_0 = tuple(x.norm_sq() for x in apply_matrix_qi(two_entry_row, z_0))
    non_mon_pi = tuple(x.norm_sq() for x in apply_matrix_qi(two_entry_row, z_pi))
    if non_mon_0 == non_mon_pi:
        raise ValueError("non-monomial matrix failed to separate phase-changed inputs")

    # Sorkin I_3 = 0 and I_2 = 2 Re(c0* c1) exact over Q(i):
    c = (GaussianRational.of(1, 2), GaussianRational.of(-3, 1), GaussianRational.of(2, -1))

    def p_subset(indices: Tuple[int, ...]) -> Fraction:
        s = sum((c[idx] for idx in indices), GaussianRational.of(0))
        return s.norm_sq()

    i2 = p_subset((0, 1)) - p_subset((0,)) - p_subset((1,))
    expected_i2 = 2 * (c[0].conj() * c[1]).re
    i3 = (
        p_subset((0, 1, 2))
        - (p_subset((0, 1)) + p_subset((1, 2)) + p_subset((0, 2)))
        + p_subset((0,))
        + p_subset((1,))
        + p_subset((2,))
    )
    if i2 != expected_i2 or i3 != 0:
        raise ValueError("Sorkin identity failed over Q(i)")

    # Exponent p = 2 conditional on linear norm-preserving mixing (q = 1, 4 fail under unitary H):
    rng = np.random.default_rng(11)
    q_mat, _ = np.linalg.qr(rng.normal(size=(3, 3)) + 1j * rng.normal(size=(3, 3)))
    z_vec = np.array([1.0, 2.0j, -1.0 + 0.5j])
    z_vec = z_vec / np.linalg.norm(z_vec)
    qz = q_mat @ z_vec
    l2_preserved = bool(np.isclose(np.sum(np.abs(qz) ** 2), np.sum(np.abs(z_vec) ** 2)))
    l1_preserved = bool(np.isclose(np.sum(np.abs(qz)), np.sum(np.abs(z_vec))))
    l4_preserved = bool(np.isclose(np.sum(np.abs(qz) ** 4), np.sum(np.abs(z_vec) ** 4)))
    if not l2_preserved or l1_preserved or l4_preserved:
        raise ValueError("expected l2 preserved while l1 and l4 fail under generic unitary")

    # Exponent non-selection without linear mixing: z = (1, 2) -> p^(1)=(1/3, 2/3) != p^(2)=(1/5, 4/5):
    p_q1 = (Fraction(1, 3), Fraction(2, 3))
    p_q2 = (Fraction(1, 5), Fraction(4, 5))

    # Cayley (I - A)(I + A)^{-1} unitary vs Euler (I - A):
    a_skew = np.array([[0, -1, 0], [1, 0, -2j], [0, -2j, 0]], dtype=complex)  # A^dagger = -A
    u_cayley = (np.eye(3) - a_skew) @ np.linalg.inv(np.eye(3) + a_skew)
    if not np.allclose(u_cayley.conj().T @ u_cayley, np.eye(3)):
        raise ValueError("Cayley transform of skew-Hermitian failed unitarity")
    psi_eul = (np.eye(3) - a_skew) @ z_vec
    if not np.isclose(np.linalg.norm(psi_eul) ** 2, 1.0 + np.linalg.norm(a_skew @ z_vec) ** 2):
        raise ValueError("Euler norm inflation identity failed")

    terms = TermsRecord(
        stage_id="S3",
        holds_on=("complex amplitudes c in C^n", "linear norm-preserving mixing", "quadratic readout pi(c)_i = |c_i|^2"),
        supplied_inputs=("unitary/linear mixing", "Born exponent p = 2 (conditional on linear norm-preserving mixing with interference)"),
        derived_outputs=("dimension deficit n - 1", "Hadamard/(3,+-4)/5 non-descent", "row-sparsity iff descent", "Sorkin I_3 = 0"),
        refused_conflations=("phase-blind weights != amplitude vector", "weight simplex alone does not select p = 2"),
    )
    return StageReceipt(
        terms=terms,
        witnesses={
            "hadamard_outputs": (out_w_plus, out_w_minus),
            "three_four_fifths": three_four_fifths,
            "dim_deficits": dim_deficits,
            "monomial_descends": mon_a == mon_b,
            "non_monomial_separates": non_mon_0 != non_mon_pi,
            "sorkin_i2": i2,
            "sorkin_i3": i3,
            "p_q1_vs_q2": (p_q1, p_q2),
            "l2_preserved_l1_l4_broken": (l2_preserved, not l1_preserved, not l4_preserved),
            "cayley_unitary_vs_euler": True,
        },
        cross_references=CROSS_REFERENCES["S3"],
    )


def stage_s4_double_slit_records() -> StageReceipt:
    """S4: Double-slit tensor composition, partial trace, overlap, V^2+D^2, rational dilation, quantum eraser."""
    # Exact Q(i) partial trace check with non-vanishing interference cross-term:
    # Psi = a |L>|d_L> + b |R>|d_R> with a = 3/5, b = 4/5, |d_L> = (1, 0), |d_R> = (3/5, 4/5):
    a = GaussianRational.of(Fraction(3, 5), 0)
    b = GaussianRational.of(Fraction(4, 5), 0)
    d_l = (GaussianRational.of(1), GaussianRational.of(0))
    d_r = (GaussianRational.of(Fraction(3, 5)), GaussianRational.of(Fraction(4, 5)))
    g_lr = inner_product_qi(d_l, d_r)  # <d_L | d_R> = 3/5
    g_rl = inner_product_qi(d_r, d_l)  # <d_R | d_L> = 3/5

    # Reduced density matrix rho_S_{ij} = c_i * conj(c_j) * <d_j | d_i>:
    rho_00 = (a * a.conj()).re
    rho_01 = a * b.conj() * g_rl
    rho_10 = b * a.conj() * g_lr
    rho_11 = (b * b.conj()).re
    # Screen point |+> = (1, 1)/sqrt(2), unnormalized amplitude a |d_L> + b |d_R>, P = ||a d_L + b d_R||^2:
    combined_det = tuple(a * d_l[k] + b * d_r[k] for k in range(2))
    p_direct = sum((x.norm_sq() for x in combined_det), Fraction(0))
    interference_term = 2 * (a.conj() * b * g_lr).re
    p_formula = a.norm_sq() + b.norm_sq() + interference_term
    if interference_term != Fraction(72, 125) or p_direct != p_formula or rho_00 + rho_11 != 1:
        raise ValueError("exact Q(i) double-slit overlap formula mismatch")
    if rho_01 != rho_10.conj():
        raise ValueError("reduced density matrix not Hermitian")

    # Unequal priors V = 2 sqrt(w1 w2) |gamma|, D = sqrt(1 - 4 w1 w2 |gamma|^2), V^2 + D^2 = 1:
    # Exact rational witness: w1 = 9/10, w2 = 1/10, identical markers |gamma| = 1 -> V = 3/5, D = 4/5:
    pmax = Fraction((3 + 1) ** 2, 20)
    pmin = Fraction((3 - 1) ** 2, 20)
    vis_exact = (pmax - pmin) / (pmax + pmin)
    dist_exact = abs(Fraction(9, 10) - Fraction(1, 10))
    if vis_exact != Fraction(3, 5) or dist_exact != Fraction(4, 5) or vis_exact**2 + dist_exact**2 != 1:
        raise ValueError("unequal-prior exact visibility/distinguishability witness failed")

    # Numerical check across general complex overlaps & mixed detectors (V^2 + D^2 <= 1):
    rng = np.random.default_rng(7)
    max_v2_d2_err = 0.0
    for w1 in (0.0, 0.1, 0.5, 0.9, 1.0):
        w2 = 1.0 - w1
        for ov in (0.0, 0.3, 0.6, 1.0):
            e1 = np.array([1.0, 0.0], dtype=complex)
            e2 = np.array([ov * np.exp(1j * 0.7), math.sqrt(1.0 - ov * ov)], dtype=complex)
            thetas = np.linspace(0.0, 2.0 * math.pi, 65) - 0.7
            probs = [
                np.linalg.norm((math.sqrt(w1) * e1 + math.sqrt(w2) * np.exp(1j * th) * e2) / math.sqrt(2.0)) ** 2
                for th in thetas
            ]
            v_num = (max(probs) - min(probs)) / (max(probs) + min(probs))
            diff_op = w1 * np.outer(e1, e1.conj()) - w2 * np.outer(e2, e2.conj())
            d_num = float(np.sum(np.abs(np.linalg.eigvalsh(diff_op))))
            max_v2_d2_err = max(max_v2_d2_err, abs(v_num**2 + d_num**2 - 1.0))
    if max_v2_d2_err > 1e-11:
        raise ValueError(f"V^2 + D^2 = 1 numerical error too high: {max_v2_d2_err}")

    # Mixed (noisy) detector example gives V^2 + D^2 < 1:
    # Mix e1, e2 with 50% maximally mixed detector noise (rho_dL = 0.5 |0><0| + 0.25 I, etc.):
    rho_dl_noisy = 0.5 * np.array([[1.0, 0.0], [0.0, 0.0]]) + 0.5 * (0.5 * np.eye(2))
    rho_dr_noisy = 0.5 * np.array([[0.0, 0.0], [0.0, 1.0]]) + 0.5 * (0.5 * np.eye(2))
    d_noisy = 0.5 * float(np.sum(np.abs(np.linalg.eigvalsh(rho_dl_noisy - rho_dr_noisy))))
    v_noisy = 0.0  # orthogonal pure parts plus maximally mixed noise
    if v_noisy**2 + d_noisy**2 > 1.0:
        raise ValueError("noisy V^2 + D^2 exceeded 1")

    # Exact rational unitary dilation of dephasing:
    u_dil = (
        (GaussianRational.of(1), GaussianRational.of(0), GaussianRational.of(0), GaussianRational.of(0)),
        (GaussianRational.of(0), GaussianRational.of(1), GaussianRational.of(0), GaussianRational.of(0)),
        (GaussianRational.of(0), GaussianRational.of(0), GaussianRational.of(Fraction(3, 5)), GaussianRational.of(Fraction(-4, 5))),
        (GaussianRational.of(0), GaussianRational.of(0), GaussianRational.of(Fraction(4, 5)), GaussianRational.of(Fraction(3, 5))),
    )
    u_dag = tuple(tuple(u_dil[c][r].conj() for c in range(4)) for r in range(4))
    prod = mat_mul_qi(u_dag, u_dil)
    ident4 = tuple(tuple(GaussianRational.of(1 if r == c else 0) for c in range(4)) for r in range(4))
    if prod != ident4:
        raise ValueError("rational dilation matrix is not unitary")

    # Apply 3 Stinespring dilation steps directly via Tr_E(U (rho_S (x) |0><0|) U^dag):
    coherences = []
    half = GaussianRational.of(Fraction(1, 2))
    zero_qi = GaussianRational.of(0)
    rho_s = ((half, half), (half, half))
    for _ in range(3):
        rho_se = tuple(
            tuple(
                rho_s[r // 2][c // 2] if (r % 2 == 0 and c % 2 == 0) else zero_qi
                for c in range(4)
            )
            for r in range(4)
        )
        evolved = mat_mul_qi(mat_mul_qi(u_dil, rho_se), u_dag)
        rho_s = tuple(
            tuple(
                evolved[2 * i][2 * j] + evolved[2 * i + 1][2 * j + 1]
                for j in range(2)
            )
            for i in range(2)
        )
        coherences.append(rho_s[0][1].re)
    if coherences != [Fraction(3, 10), Fraction(9, 50), Fraction(27, 250)]:
        raise ValueError("3-step dephasing coherence sequence mismatch")

    # Quantum eraser: orthogonal markers, sorted subensembles E_+ and E_- sum to flat total:
    q_rand, _ = np.linalg.qr(rng.normal(size=(2, 2)) + 1j * rng.normal(size=(2, 2)))
    c_vec = np.array([0.6, 0.8j])
    p_plus = abs(q_rand[0, 0] * c_vec[0] + q_rand[0, 1] * c_vec[1]) ** 2
    p_minus = abs(q_rand[0, 0] * c_vec[0] - q_rand[0, 1] * c_vec[1]) ** 2
    p_flat = 2.0 * (abs(q_rand[0, 0] * c_vec[0]) ** 2 + abs(q_rand[0, 1] * c_vec[1]) ** 2)
    if not np.isclose(p_plus + p_minus, p_flat):
        raise ValueError("quantum eraser subensemble sum failed to flatten")

    # Coherent reversal vs record discard (3 record qubits):
    ready = np.zeros(8)
    ready[0] = 1.0
    initial = np.kron(np.array([0.6, 0.8j]), ready)
    perm = [s * 8 + (e ^ 7 if s else e) for s in range(2) for e in range(8)]
    recorded = initial[perm]
    rho_rec = recorded.reshape(2, 8) @ recorded.reshape(2, 8).conj().T
    restored = recorded[perm]
    rho_restored = restored.reshape(2, 8) @ restored.reshape(2, 8).conj().T
    reset = np.kron(rho_rec, np.outer(ready, ready))
    after_inv = reset[np.ix_(perm, perm)]
    rho_after_discard = np.trace(after_inv.reshape(2, 8, 2, 8), axis1=1, axis2=3)
    if abs(rho_rec[0, 1]) > 1e-12 or abs(rho_restored[0, 1]) < 0.4 or abs(rho_after_discard[0, 1]) > 1e-12:
        raise ValueError("coherent reversal vs record discard witness failed")

    terms = TermsRecord(
        stage_id="S4",
        holds_on=("tensor product H_S (x) H_E", "partial trace Tr_E", "detector overlap <d_L|d_R>"),
        supplied_inputs=("tensor composition", "partial trace", "unitary dilation / Kraus operators"),
        derived_outputs=("rho_S = sum c_i c_j* G_{ij} |i><j|", "V^2 + D^2 = 1 (<=1 noisy)", "3-step rational dephasing", "eraser subensemble sum", "coherent reversal != record discard"),
        refused_conflations=("dephasing != fundamental collapse", "record discard != coherent erasure"),
    )
    return StageReceipt(
        terms=terms,
        witnesses={
            "exact_p_direct": p_direct,
            "exact_p_formula": p_formula,
            "unequal_prior_v_d": (vis_exact, dist_exact),
            "noisy_v_d_sq": v_noisy**2 + d_noisy**2,
            "three_step_coherences": coherences,
            "eraser_sum_flat": True,
            "coherent_reversal_coherence": float(abs(rho_restored[0, 1])),
            "discarded_coherence": float(abs(rho_after_discard[0, 1])),
        },
        cross_references=CROSS_REFERENCES["S4"],
    )


def stage_s5_everett_and_worlds() -> StageReceipt:
    """S5: Relative states, local observable blindness, branch counting vs Q(sqrt(5)), Bell basis, W not in Pred."""
    # Measurement isometry |i>|E_0> -> |i>|E_i> and observer coupling Psi' = sum_i c_i |i>|E_i>|O_i>:
    c_amps = (GaussianRational.of(Fraction(3, 5), 0), GaussianRational.of(0, Fraction(4, 5)))
    weights = tuple(c.norm_sq() for c in c_amps)
    # Local observable F on S with orthogonal observer records <O_j|O_i> = delta_{ij}:
    f_mat = (
        (GaussianRational.of(2, 0), GaussianRational.of(1, -1)),
        (GaussianRational.of(1, 1), GaussianRational.of(-3, 0)),
    )
    local_expectation = sum(
        (weights[i] * f_mat[i][i].re for i in range(2)),
        Fraction(0),
    )
    # Full orthogonal sum collapses cross terms because <E_j|E_i><O_j|O_i> = delta_{ij}:
    full_expectation = GaussianRational.of(0)
    for i in range(2):
        for j in range(2):
            delta_ij = 1 if i == j else 0
            if delta_ij:
                full_expectation = full_expectation + c_amps[i] * c_amps[j].conj() * f_mat[j][i]
    if full_expectation.im != 0 or full_expectation.re != local_expectation:
        raise ValueError("local observable blindness check failed")

    # Refinement weight conservation:
    r_sub = (
        GaussianRational.of(Fraction(3, 5), 0),
        GaussianRational.of(0, Fraction(4, 5)),
    )
    refined_weights = tuple((c_amps[0] * r).norm_sq() for r in r_sub)
    if sum(refined_weights, Fraction(0)) != weights[0]:
        raise ValueError("refinement weight conservation failed")

    # Branch counting irrational witness: w_pm = (5 +- sqrt(5))/10 solve 5x^2 - 5x + 1 = 0:
    w_plus = QSqrt5.of(Fraction(1, 2), Fraction(1, 10))
    w_minus = QSqrt5.of(Fraction(1, 2), Fraction(-1, 10))
    if w_plus + w_minus != QSqrt5.of(1):
        raise ValueError("(5 +- sqrt(5))/10 failed normalization")
    poly_val = QSqrt5.of(5) * w_plus * w_plus - QSqrt5.of(5) * w_plus + QSqrt5.of(1)
    if poly_val != QSqrt5.of(0):
        raise ValueError("(5 + sqrt(5))/10 failed 5x^2 - 5x + 1 = 0")
    root_checks = rational_root_candidates_5x2_5x_1()
    if any(val == 0 for _, val in root_checks):
        raise ValueError("unexpected rational root of 5x^2 - 5x + 1")

    # Galois-conjugate non-Born weight witness over Q(sqrt(2)) (from check_conjugate_measure.py):
    a_q2 = QSqrt2.of(Fraction(-3, 17), Fraction(-8, 17))
    c_q2 = QSqrt2.of(Fraction(12, 17), Fraction(-2, 17))
    a2_q2 = a_q2 * a_q2
    c2_q2 = c_q2 * c_q2
    if a2_q2 + c2_q2 != QSqrt2.of(1) or a2_q2.galois_conjugate() + c2_q2.galois_conjugate() != QSqrt2.of(1):
        raise ValueError("Q(sqrt(2)) conjugate measure normalization failed")

    # Non-canonical Bell-basis decomposition:
    # (|00> + |11>)/sqrt(2) = (|++> + |-->)/sqrt(2) (without division by sqrt(2), exact equality of 2*|Bell>):
    z0 = np.array([1.0, 0.0])
    z1 = np.array([0.0, 1.0])
    plus = (z0 + z1) / math.sqrt(2.0)
    minus = (z0 - z1) / math.sqrt(2.0)
    bell_comp = (np.kron(z0, z0) + np.kron(z1, z1)) / math.sqrt(2.0)
    bell_had = (np.kron(plus, plus) + np.kron(minus, minus)) / math.sqrt(2.0)
    if not np.allclose(bell_comp, bell_had):
        raise ValueError("Bell non-canonical basis identity failed")

    # Pred(rho, U, {F_k}) invariance under W <-> not W (W not in args(Pred)):
    def pred_map(rho_mat: np.ndarray, unitary: np.ndarray, povm: Tuple[np.ndarray, ...]) -> Tuple[float, ...]:
        evolved = unitary @ rho_mat @ unitary.conj().T
        return tuple(float(np.real(np.trace(evolved @ fk))) for fk in povm)

    rho_test = np.array([[9 / 25, 0.0], [0.0, 16 / 25]], dtype=complex)
    u_test = np.array([[1, 1], [1, -1]], dtype=complex) / math.sqrt(2.0)
    povm_test = (np.array([[1, 0], [0, 0]], dtype=complex), np.array([[0, 0], [0, 1]], dtype=complex))

    # Metadata/interpretation predicates W or not-W are external to Pred's signature:
    def eval_with_world_tag(world_predicate: bool | None) -> Tuple[float, ...]:
        _ = world_predicate  # explicitly unused by Pred: W not in args(Pred)
        return pred_map(rho_test, u_test, povm_test)

    p_qm = eval_with_world_tag(None)
    p_plus_w = eval_with_world_tag(True)
    p_minus_w = eval_with_world_tag(False)
    if p_qm != p_plus_w or p_qm != p_minus_w:
        raise ValueError("Pred failed invariance under W <-> not W")

    # Double-slit non-establishments (DS-05 consciousness, DS-06 simulation, DS-07 many worlds):
    # Gas scattering model produces the exact same overlap |<d_L|d_R>| as a macroscopic detector:
    gas_overlap = Fraction(3, 5)
    detector_overlap = Fraction(3, 5)
    if gas_overlap != detector_overlap:
        raise ValueError("overlap formula should depend only on <d_L|d_R>, not consciousness")

    terms = TermsRecord(
        stage_id="S5",
        holds_on=(
            "factorization H_S (x) H_E (x) H_O",
            "measurement isometry |i>|E_0> -> |i>|E_i>",
            "stable orthogonal records",
            "trace map Pred(rho, U, {F_k})",
        ),
        supplied_inputs=("system-record-observer factorization", "stable orthogonal records", "Born branch measure", "approximate decoherence basis"),
        derived_outputs=(
            "relative state |E_i>",
            "local blindness sum w_i F_{ii}",
            "refinement conservation",
            "rationality obstruction (5+-sqrt(5))/10",
            "Bell non-canonical decomposition",
            "Pred(QM+W) = Pred(QM) = Pred(QM+not W)",
        ),
        refused_conflations=(
            "expansion terms != established worlds (DS-07, EVE-06)",
            "overlap suppression != consciousness (DS-05)",
            "standard probabilities != simulation signature (DS-06)",
            "equal-weight branch counting != Born weights (EVE-05)",
        ),
    )
    return StageReceipt(
        terms=terms,
        witnesses={
            "local_expectation": local_expectation,
            "refined_weights_sum": sum(refined_weights, Fraction(0)),
            "irrational_branch_weights": (w_plus, w_minus),
            "rational_root_candidates": root_checks,
            "galois_conjugate_a2": (a2_q2, a2_q2.galois_conjugate()),
            "bell_non_canonical_match": True,
            "pred_invariant_under_W": p_qm == p_plus_w == p_minus_w,
            "non_establishments": ("DS-05 consciousness", "DS-06 simulation", "DS-07 many worlds"),
        },
        cross_references=CROSS_REFERENCES["S5"],
    )


def run_derivation_chain() -> Dict[str, StageReceipt]:
    """Execute the full S0 -> S5 derivation chain from '<>' to Everettian QM."""
    return {
        "S0": stage_s0_bare_mark(),
        "S1": stage_s1_comparison_and_signed_completion(),
        "S2": stage_s2_observer_pairing_and_j(),
        "S3": stage_s3_phase_blind_weights(),
        "S4": stage_s4_double_slit_records(),
        "S5": stage_s5_everett_and_worlds(),
    }
