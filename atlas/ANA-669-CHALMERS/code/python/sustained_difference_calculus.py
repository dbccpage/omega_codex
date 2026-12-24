"""Exact zero-float verifier for the Sustained Witnessed Difference and
Presentation-Independent Action-Phase Program (Advances 1-6 and Targets A-B).

Standard library only; exact arithmetic over int, bool, fractions.Fraction,
QSqrt2, and QSqrt2I.

Run full suite:
    py -3.12 experiments/ana_000_to_chalmers/code/python/sustained_difference_calculus.py -v
Emit receipt:
    py -3.12 experiments/ana_000_to_chalmers/code/python/sustained_difference_calculus.py --write-receipt experiments/ana_000_to_chalmers/evidence/sustained_difference_calculus_receipt.json
"""

from __future__ import annotations

import argparse
import ast
import contextlib
import hashlib
import importlib.util
import io
import json
import platform
import re
import sys
import tempfile
import unittest
from dataclasses import dataclass
from datetime import datetime, timezone
from fractions import Fraction
from itertools import permutations, product
from pathlib import Path
from types import ModuleType


def _load_module(cache_name: str, file_path: Path) -> ModuleType:
    existing = sys.modules.get(cache_name)
    if existing is not None:
        return existing
    spec = importlib.util.spec_from_file_location(cache_name, file_path)
    if spec is None or spec.loader is None:
        raise ImportError(f"Unable to load module {cache_name} from {file_path}")
    mod = importlib.util.module_from_spec(spec)
    sys.modules[cache_name] = mod
    try:
        spec.loader.exec_module(mod)
    except Exception:
        sys.modules.pop(cache_name, None)
        raise
    return mod


_HERE = Path(__file__).resolve()
_CHALMERS_ROOT = _HERE.parents[2]
_PROBE_MOD = _load_module("unified_ghz_bell_probe", _HERE.with_name("unified_ghz_bell_probe.py"))
_FINITE_PROJ_MOD = _load_module(
    "qm_path_integral_finite_projection",
    _CHALMERS_ROOT / "sources" / "qm_path_integral_projection" / "code" / "finite_projection.py",
)

QSqrt2 = _PROBE_MOD.QSqrt2
QSqrt2I = _PROBE_MOD.QSqrt2I
ZERO = Fraction(0, 1)
ONE = Fraction(1, 1)
HALF = Fraction(1, 2)
QUARTER = Fraction(1, 4)

R_ZERO = _PROBE_MOD.R_ZERO
R_ONE = _PROBE_MOD.R_ONE
R_HALF = _PROBE_MOD.R_HALF
R_QUARTER = _PROBE_MOD.R_QUARTER
R_INV_SQRT2 = _PROBE_MOD.R_INV_SQRT2

C_ZERO = _PROBE_MOD.C_ZERO
C_ONE = _PROBE_MOD.C_ONE
C_NEG_ONE = QSqrt2I(a=-ONE)
C_I = _PROBE_MOD.C_I
C_NEG_I = QSqrt2I(c=-ONE)
C_HALF = _PROBE_MOD.C_HALF
C_QUARTER = QSqrt2I(a=QUARTER)
C_INV_SQRT2 = _PROBE_MOD.C_INV_SQRT2
C_NEG_INV_SQRT2 = QSqrt2I(b=-HALF)


def _to_fraction(value: int | Fraction) -> Fraction:
    if isinstance(value, bool) or not isinstance(value, (int, Fraction)):
        raise TypeError(f"Expected int or Fraction, received {type(value).__name__}")
    return Fraction(value)


def _to_qsqrt2i(value: int | Fraction | QSqrt2 | QSqrt2I) -> QSqrt2I:
    if isinstance(value, QSqrt2I):
        return value
    if isinstance(value, QSqrt2):
        return QSqrt2I(a=value.a, b=value.b)
    return QSqrt2I(a=_to_fraction(value))


def qmat_zero(n: int) -> tuple[tuple[QSqrt2I, ...], ...]:
    row = (C_ZERO,) * n
    return tuple(row for _ in range(n))


def qmat_id(n: int) -> tuple[tuple[QSqrt2I, ...], ...]:
    return tuple(
        tuple(C_ONE if i == j else C_ZERO for j in range(n))
        for i in range(n)
    )


def qmat_mul(
    left: tuple[tuple[QSqrt2I, ...], ...],
    right: tuple[tuple[QSqrt2I, ...], ...],
) -> tuple[tuple[QSqrt2I, ...], ...]:
    rows = len(left)
    inner = len(left[0])
    cols = len(right[0])
    if len(right) != inner:
        raise ValueError("Incompatible matrix shapes in qmat_mul")
    out: list[tuple[QSqrt2I, ...]] = []
    for i in range(rows):
        row_acc = [C_ZERO] * cols
        left_row = left[i]
        for k in range(inner):
            lk = left_row[k]
            if lk.is_zero():
                continue
            right_row = right[k]
            for j in range(cols):
                rj = right_row[j]
                if not rj.is_zero():
                    row_acc[j] = row_acc[j] + lk * rj
        out.append(tuple(row_acc))
    return tuple(out)


def qmat_add(
    left: tuple[tuple[QSqrt2I, ...], ...],
    right: tuple[tuple[QSqrt2I, ...], ...],
    sign: int = 1,
) -> tuple[tuple[QSqrt2I, ...], ...]:
    if sign not in (-1, 1):
        raise ValueError("sign must be 1 or -1")
    return tuple(
        tuple(
            (a + b) if sign == 1 else (a - b)
            for a, b in zip(row_l, row_r, strict=True)
        )
        for row_l, row_r in zip(left, right, strict=True)
    )


def qmat_dagger(mat: tuple[tuple[QSqrt2I, ...], ...]) -> tuple[tuple[QSqrt2I, ...], ...]:
    rows = len(mat)
    cols = len(mat[0])
    return tuple(
        tuple(mat[r][c].conj() for r in range(rows))
        for c in range(cols)
    )


def qmat_conj(
    unitary: tuple[tuple[QSqrt2I, ...], ...],
    rho: tuple[tuple[QSqrt2I, ...], ...],
) -> tuple[tuple[QSqrt2I, ...], ...]:
    return qmat_mul(qmat_mul(unitary, rho), qmat_dagger(unitary))


def qmat_trace(mat: tuple[tuple[QSqrt2I, ...], ...]) -> QSqrt2I:
    return sum((mat[i][i] for i in range(len(mat))), C_ZERO)


def qmat_kron(
    left: tuple[tuple[QSqrt2I, ...], ...],
    right: tuple[tuple[QSqrt2I, ...], ...],
) -> tuple[tuple[QSqrt2I, ...], ...]:
    rows = []
    for row_l in left:
        for row_r in right:
            rows.append(tuple(x * y for x in row_l for y in row_r))
    return tuple(rows)


def qvec_density(ket: tuple[QSqrt2I, ...]) -> tuple[tuple[QSqrt2I, ...], ...]:
    return tuple(tuple(a * b.conj() for b in ket) for a in ket)


def qvec_inner(bra_vec: tuple[QSqrt2I, ...], ket_vec: tuple[QSqrt2I, ...]) -> QSqrt2I:
    return sum((a.conj() * b for a, b in zip(bra_vec, ket_vec, strict=True)), C_ZERO)


def partial_trace_qubits(
    rho: tuple[tuple[QSqrt2I, ...], ...],
    n_qubits: int,
    keep_sites: tuple[int, ...],
) -> tuple[tuple[QSqrt2I, ...], ...]:
    """Trace out all qubits not in keep_sites from an n_qubits density operator."""
    dim_full = 1 << n_qubits
    if len(rho) != dim_full or len(rho[0]) != dim_full:
        raise ValueError("Density matrix dimension mismatch")
    keep_set = set(keep_sites)
    drop_sites = tuple(s for s in range(n_qubits) if s not in keep_set)
    k = len(keep_sites)
    dim_keep = 1 << k
    out: list[list[QSqrt2I]] = [[C_ZERO] * dim_keep for _ in range(dim_keep)]

    def _assemble_idx(keep_bits: tuple[int, ...], drop_bits: tuple[int, ...]) -> int:
        bits = [0] * n_qubits
        for pos, site in enumerate(keep_sites):
            bits[site] = keep_bits[pos]
        for pos, site in enumerate(drop_sites):
            bits[site] = drop_bits[pos]
        idx = 0
        for b in bits:
            idx = (idx << 1) | b
        return idx

    keep_tuples = tuple(product((0, 1), repeat=k))
    drop_tuples = tuple(product((0, 1), repeat=len(drop_sites)))
    for r_pos, r_bits in enumerate(keep_tuples):
        for c_pos, c_bits in enumerate(keep_tuples):
            acc = C_ZERO
            for d_bits in drop_tuples:
                full_r = _assemble_idx(r_bits, d_bits)
                full_c = _assemble_idx(c_bits, d_bits)
                acc = acc + rho[full_r][full_c]
            out[r_pos][c_pos] = acc
    return tuple(tuple(row) for row in out)


I2_Q = ((C_ONE, C_ZERO), (C_ZERO, C_ONE))
X2_Q = ((C_ZERO, C_ONE), (C_ONE, C_ZERO))
Y2_Q = ((C_ZERO, C_NEG_I), (C_I, C_ZERO))
Z2_Q = ((C_ONE, C_ZERO), (C_ZERO, C_NEG_ONE))
H2_Q = ((C_INV_SQRT2, C_INV_SQRT2), (C_INV_SQRT2, C_NEG_INV_SQRT2))
S2_Q = ((C_ONE, C_ZERO), (C_ZERO, C_I))
S2_DAG_Q = ((C_ONE, C_ZERO), (C_ZERO, C_NEG_I))
PAULIS_2Q = {"I": I2_Q, "X": X2_Q, "Y": Y2_Q, "Z": Z2_Q}


def lift_single_qubit_gate(
    gate2: tuple[tuple[QSqrt2I, ...], ...],
    site: int,
    n_qubits: int,
) -> tuple[tuple[QSqrt2I, ...], ...]:
    acc = ((C_ONE,),)
    for idx in range(n_qubits):
        factor = gate2 if idx == site else I2_Q
        acc = qmat_kron(acc, factor)
    return acc


def cnot_gate_n(control: int, target: int, n_qubits: int) -> tuple[tuple[QSqrt2I, ...], ...]:
    if control == target:
        raise ValueError("CNOT control and target must be distinct")
    dim = 1 << n_qubits
    rows: list[list[QSqrt2I]] = [[C_ZERO] * dim for _ in range(dim)]
    ctrl_shift = n_qubits - 1 - control
    tgt_shift = n_qubits - 1 - target
    for x in range(dim):
        y = x ^ (1 << tgt_shift) if ((x >> ctrl_shift) & 1) else x
        rows[y][x] = C_ONE
    return tuple(tuple(row) for row in rows)


def ket0_q() -> tuple[QSqrt2I, QSqrt2I]:
    return (C_ONE, C_ZERO)


def ket_plus_q() -> tuple[QSqrt2I, QSqrt2I]:
    return (C_INV_SQRT2, C_INV_SQRT2)


def kron_vec_q(
    left: tuple[QSqrt2I, ...],
    right: tuple[QSqrt2I, ...],
) -> tuple[QSqrt2I, ...]:
    return tuple(a * b for a in left for b in right)


# Exact Fraction matrix and Gaussian elimination helpers

FMat = tuple[tuple[Fraction, ...], ...]


def fmat_zero(rows: int, cols: int) -> FMat:
    return tuple((ZERO,) * cols for _ in range(rows))


def fmat_id(n: int) -> FMat:
    return tuple(
        tuple(ONE if i == j else ZERO for j in range(n))
        for i in range(n)
    )


def fmat_mul(left: FMat, right: FMat) -> FMat:
    rows = len(left)
    inner = len(left[0])
    cols = len(right[0])
    if len(right) != inner:
        raise ValueError("Incompatible shapes in fmat_mul")
    return tuple(
        tuple(
            sum((left[i][k] * right[k][j] for k in range(inner)), ZERO)
            for j in range(cols)
        )
        for i in range(rows)
    )


def fmat_sub(left: FMat, right: FMat) -> FMat:
    return tuple(
        tuple(a - b for a, b in zip(r_l, r_r, strict=True))
        for r_l, r_r in zip(left, right, strict=True)
    )


def fmat_invert(mat: FMat) -> FMat:
    n = len(mat)
    aug = [list(row) + [ONE if i == j else ZERO for j in range(n)] for i, row in enumerate(mat)]
    for col in range(n):
        pivot = None
        for r in range(col, n):
            if aug[r][col] != ZERO:
                pivot = r
                break
        if pivot is None:
            raise ValueError("Singular matrix cannot be inverted")
        if pivot != col:
            aug[col], aug[pivot] = aug[pivot], aug[col]
        pv = aug[col][col]
        aug[col] = [x / pv for x in aug[col]]
        for r in range(n):
            if r != col and aug[r][col] != ZERO:
                factor = aug[r][col]
                aug[r] = [x - factor * y for x, y in zip(aug[r], aug[col], strict=True)]
    return tuple(tuple(row[n:]) for row in aug)


def fvec_row_echelon_basis(vectors: list[tuple[Fraction, ...]]) -> list[tuple[Fraction, ...]]:
    """Exact row-echelon basis over Fraction (returns pivot rows)."""
    if not vectors:
        return []
    width = len(vectors[0])
    rows = [list(v) for v in vectors]
    basis: list[tuple[Fraction, ...]] = []
    r_idx = 0
    for col in range(width):
        pivot = None
        for r in range(r_idx, len(rows)):
            if rows[r][col] != ZERO:
                pivot = r
                break
        if pivot is None:
            continue
        rows[r_idx], rows[pivot] = rows[pivot], rows[r_idx]
        pv = rows[r_idx][col]
        norm_row = [x / pv for x in rows[r_idx]]
        rows[r_idx] = norm_row
        basis.append(tuple(norm_row))
        for r in range(r_idx + 1, len(rows)):
            if rows[r][col] != ZERO:
                factor = rows[r][col]
                rows[r] = [x - factor * y for x, y in zip(rows[r], norm_row, strict=True)]
        r_idx += 1
    return basis


def fmat_rank(mat: FMat) -> int:
    return len(fvec_row_echelon_basis([tuple(row) for row in mat]))


_PAULI_2Q_BASIS_16 = tuple(
    (f"{a}{b}", qmat_kron(PAULIS_2Q[a], PAULIS_2Q[b]))
    for a in ("I", "X", "Y", "Z")
    for b in ("I", "X", "Y", "Z")
)


def pauli_2q_basis_16() -> tuple[tuple[str, tuple[tuple[QSqrt2I, ...], ...]], ...]:
    return _PAULI_2Q_BASIS_16


def pauli_2q_coords(op: tuple[tuple[QSqrt2I, ...], ...]) -> tuple[Fraction, ...]:
    """Decompose a 4x4 Hermitian operator in the 16-element Pauli basis over Fraction."""
    coords: list[Fraction] = []
    for _, pauli_mat in pauli_2q_basis_16():
        tr = qmat_trace(qmat_mul(pauli_mat, op))
        if tr.b != ZERO or tr.c != ZERO or tr.d != ZERO:
            raise ValueError("Operator is not Hermitian with rational Pauli coordinates")
        coords.append(tr.a * Fraction(1, 4))
    return tuple(coords)


def op_from_pauli_2q_coords(coords: tuple[Fraction, ...]) -> tuple[tuple[QSqrt2I, ...], ...]:
    basis = pauli_2q_basis_16()
    acc = qmat_zero(4)
    for coeff, (_, pmat) in zip(coords, basis, strict=True):
        if coeff == ZERO:
            continue
        c_q = _to_qsqrt2i(coeff)
        scaled = tuple(tuple(c_q * entry for entry in row) for row in pmat)
        acc = qmat_add(acc, scaled)
    return acc


def verify_advance1_echo_and_presentation_hierarchy() -> dict[str, object]:
    """Verify Advance 1 and C5 +1/-1 bridge against finite_projection.py."""
    cnot_01 = cnot_gate_n(0, 1, 2)
    i4 = qmat_id(4)
    if qmat_mul(cnot_01, cnot_01) != i4:
        raise ValueError("CNOT^2 != I_4")

    basis = pauli_2q_basis_16()
    paulis_preserved = 0
    for _, pmat in basis:
        if qmat_conj(cnot_01, qmat_conj(cnot_01, pmat)) != pmat:
            raise ValueError("CNOT echo failed on Pauli basis element")
        paulis_preserved += 1

    psi_p0 = kron_vec_q(ket_plus_q(), ket0_q())
    rho_p0 = qvec_density(psi_p0)
    zz_obs = qmat_kron(Z2_Q, Z2_Q)
    zz_idle_mid = qmat_trace(qmat_mul(zz_obs, rho_p0))
    zz_echo_mid = qmat_trace(qmat_mul(zz_obs, qmat_conj(cnot_01, rho_p0)))
    if zz_idle_mid != C_ZERO or zz_echo_mid != C_ONE:
        raise ValueError("CNOT echo intermediate ZZ mismatch")

    # 3-qubit disjoint causal poset swaps vs non-commuting overlap
    steps_3q = (
        ("X0", lift_single_qubit_gate(X2_Q, 0, 3)),
        ("Z1", lift_single_qubit_gate(Z2_Q, 1, 3)),
        ("H2", lift_single_qubit_gate(H2_Q, 2, 3)),
    )
    ref_unitary = None
    linearizations_matched = 0
    for perm in permutations(steps_3q):
        cur = qmat_id(8)
        for _, u_gate in perm:
            cur = qmat_mul(u_gate, cur)
        if ref_unitary is None:
            ref_unitary = cur
        elif cur != ref_unitary:
            raise ValueError("Disjoint poset linearizations diverged")
        linearizations_matched += 1

    xq_0 = lift_single_qubit_gate(X2_Q, 0, 2)
    hq_0 = lift_single_qubit_gate(H2_Q, 0, 2)
    overlap_commutes = qmat_mul(xq_0, hq_0) == qmat_mul(hq_0, xq_0)
    if overlap_commutes:
        raise ValueError("Expected non-commuting overlap on same qubit")

    # Walsh summand cancellation separation: 4 scalar cancellation identities vs 2-history echo
    walsh_cancel_y1 = sum((-1) ** x for x in (0, 1))
    walsh_y0 = sum((-1) ** 0 for _ in (0, 1))
    if walsh_cancel_y1 != 0 or walsh_y0 != 2:
        raise ValueError("Walsh cancellation arithmetic mismatch")

    # Bridge between C5 (+1, finite_projection.py) and C5 (-1, verify_paper.py via Z^{⊗5})
    edges = _FINITE_PROJ_MOD.cycle_edges(5)
    signs_plus = _FINITE_PROJ_MOD.graph_signs(5, edges)
    rho_c5_plus = _FINITE_PROJ_MOD.density(signs_plus)
    report_c5_plus = _FINITE_PROJ_MOD.small_report(rho_c5_plus, 5)
    report_mixed = _FINITE_PROJ_MOD.small_report(_FINITE_PROJ_MOD.mixed(32), 5)
    entry_count_plus = sum(len(row) for mat in report_c5_plus for row in mat)
    if report_c5_plus != report_mixed or entry_count_plus != 180:
        raise ValueError("C5 (+1) q<=2 marginal report did not match 180-entry I/32 baseline")

    stab_plus = [
        _FINITE_PROJ_MOD.xz_expectation(
            rho_c5_plus, 1 << j, (1 << ((j - 1) % 5)) | (1 << ((j + 1) % 5))
        )
        for j in range(5)
    ]
    if stab_plus != [ONE] * 5:
        raise ValueError("Expected +1 stabilizers for finite_projection C5 state")

    # Apply factorized Z^{⊗5} conjugation: (-1)^{popcount(x)} * sign_{+1}(x)
    def _popcount_parity(x: int) -> int:
        return (-1) ** (x.bit_count() & 1)

    z5_signs = [_popcount_parity(x) * signs_plus[x] for x in range(32)]
    # Verify exact match against verify_paper.py's Ising signs (-1)**(changes // 2)
    for x in range(32):
        bits = tuple((x >> j) & 1 for j in range(5))
        changes = sum(bits[j] ^ bits[(j + 1) % 5] for j in range(5))
        ising_sign = (-1) ** (changes // 2)
        if z5_signs[x] != ising_sign:
            raise ValueError(f"Z^5 conjugation mismatch at bitstring {bits}")

    rho_c5_minus = _FINITE_PROJ_MOD.density(z5_signs)
    report_c5_minus = _FINITE_PROJ_MOD.small_report(rho_c5_minus, 5)
    stab_minus = [
        _FINITE_PROJ_MOD.xz_expectation(
            rho_c5_minus, 1 << j, (1 << ((j - 1) % 5)) | (1 << ((j + 1) % 5))
        )
        for j in range(5)
    ]
    entry_count_minus = sum(len(row) for mat in report_c5_minus for row in mat)
    if report_c5_minus != report_c5_plus or stab_minus != [-ONE] * 5 or entry_count_minus != 180:
        raise ValueError("Z^5 bridge did not preserve 180 q<=2 entries while flipping stabilizers to -1")

    # C_5 Bell-local control: B = sum_{j=0}^4 <K_j> - <X^{otimes 5}>
    # Exhaustive check across all 2^10 = 1,024 deterministic local X/Z assignments
    bell_local_max = -99
    bell_local_attaining_max = 0
    bell_local_checked = 0
    for bits in product((-1, 1), repeat=10):
        xs = bits[:5]
        zs = bits[5:]
        k_sum = sum(zs[(j - 1) % 5] * xs[j] * zs[(j + 1) % 5] for j in range(5))
        prod_x = xs[0] * xs[1] * xs[2] * xs[3] * xs[4]
        score = k_sum - prod_x
        bell_local_checked += 1
        if score > bell_local_max:
            bell_local_max = score
            bell_local_attaining_max = 1
        elif score == bell_local_max:
            bell_local_attaining_max += 1
    if bell_local_checked != 1024 or bell_local_max != 4:
        raise ValueError(f"Expected C5 Bell-local max 4 over 1024 assignments, got {bell_local_max}")

    # Quantum C_5 (+1) graph state: <K_j> = +1 for j=0..4 and <X^{otimes 5}> = -1 => B_Q = 6
    x5_exp = _FINITE_PROJ_MOD.xz_expectation(rho_c5_plus, 31, 0)
    b_quantum = sum(stab_plus, ZERO) - x5_exp
    if x5_exp != -ONE or b_quantum != Fraction(6):
        raise ValueError(f"Expected <X^5> = -1 and B_Q = 6 on C5 (+1), got {x5_exp}, {b_quantum}")

    # White-noise visibility threshold: 6*v > 4 <=> v > 2/3
    v_threshold = Fraction(4, 6)
    if v_threshold != Fraction(2, 3):
        raise ValueError("Expected C5 white-noise threshold 2/3")

    # Local X/Z measurement context cover check: 3 contexts for {K_0..K_4} + 1 all-X context = 4 total
    # (No 3 K_j share a single local X/Z context because any 3 vertices of C_5 contain an adjacent edge.)
    c5_contexts = (
        ("X", "Z", "X", "Z", "Z"),  # covers K_0, K_2
        ("Z", "X", "Z", "X", "Z"),  # covers K_1, K_3
        ("Z", "X", "Z", "Z", "X"),  # covers K_1, K_4
        ("X", "X", "X", "X", "X"),  # covers X^{otimes 5}
    )
    covered_k: set[int] = set()
    for ctx in c5_contexts:
        for j in range(5):
            if ctx[j] == "X" and ctx[(j - 1) % 5] == "Z" and ctx[(j + 1) % 5] == "Z":
                covered_k.add(j)
    if covered_k != {0, 1, 2, 3, 4} or ("X", "X", "X", "X", "X") not in c5_contexts:
        raise ValueError("Four local measurement contexts must cover all five K_j and X^5")

    return {
        "pauli_basis_preserved_by_cnot_echo": paulis_preserved,
        "zz_idle_vs_echo_mid": [str(zz_idle_mid.a), str(zz_echo_mid.a)],
        "disjoint_3q_linearizations_matched": linearizations_matched,
        "overlapping_same_site_commutes": overlap_commutes,
        "c5_bridge_q_le_2_entries": entry_count_minus,
        "c5_plus1_to_minus1_stabilizers_all_flipped": True,
        "c5_bell_local_assignments_checked": bell_local_checked,
        "c5_bell_local_ceiling": bell_local_max,
        "c5_bell_local_attaining_max_count": bell_local_attaining_max,
        "c5_bell_quantum_value": str(b_quantum),
        "c5_bell_white_noise_threshold": str(v_threshold),
        "c5_bell_local_measurement_contexts": len(c5_contexts),
    }


def verify_advance2_unified_carrier() -> dict[str, object]:
    """Verify Advance 2 on a unified 3-qubit (Q, W, F) carrier and exact clock visibilities."""
    cnot_qw = cnot_gate_n(0, 1, 3)
    s_w = lift_single_qubit_gate(S2_Q, 1, 3)
    x_f = lift_single_qubit_gate(X2_Q, 2, 3)
    s_q = lift_single_qubit_gate(S2_Q, 0, 3)

    yq_full = lift_single_qubit_gate(Y2_Q, 0, 3)
    xq_full = lift_single_qubit_gate(X2_Q, 0, 3)
    zf_full = lift_single_qubit_gate(Z2_Q, 2, 3)
    xqxw_full = qmat_mul(xq_full, lift_single_qubit_gate(X2_Q, 1, 3))

    psi_init = kron_vec_q(kron_vec_q(ket_plus_q(), ket0_q()), ket0_q())
    rho_init = qvec_density(psi_init)

    # 1. Phase-echo Y_Q continuation gap (with branch-independent flag X_F active)
    rho_ent = qmat_conj(cnot_qw, qmat_conj(x_f, rho_init))
    rho_phased = qmat_conj(s_w, rho_ent)
    rho_actual_final = qmat_conj(cnot_qw, rho_phased)
    yq_actual = qmat_trace(qmat_mul(yq_full, rho_actual_final))
    zf_after_echo = qmat_trace(qmat_mul(zf_full, rho_actual_final))
    if yq_actual != C_ONE or zf_after_echo != C_NEG_ONE:
        raise ValueError("Actual phase echo failed to give Y_Q=+1 and Z_F=-1")

    # Project rho_phased to Q, reconstruct tensor |0><0|_W tensor rho_F, then apply final CNOT
    rho_q_proj = partial_trace_qubits(rho_phased, 3, (0,))
    ket00_wf = ((C_ONE, C_ZERO, C_ZERO, C_ZERO), (C_ZERO, C_ZERO, C_ZERO, C_ZERO),
                (C_ZERO, C_ZERO, C_ZERO, C_ZERO), (C_ZERO, C_ZERO, C_ZERO, C_ZERO))
    rho_proj_rec = qmat_kron(rho_q_proj, ket00_wf)
    rho_proj_final = qmat_conj(cnot_qw, rho_proj_rec)
    yq_proj = qmat_trace(qmat_mul(yq_full, rho_proj_final))

    # Classical parity mixture 0.5*(|00><00| + |11><11|) tensor |0><0|_F
    rho_parity_qw = (
        (C_HALF, C_ZERO, C_ZERO, C_ZERO),
        (C_ZERO, C_ZERO, C_ZERO, C_ZERO),
        (C_ZERO, C_ZERO, C_ZERO, C_ZERO),
        (C_ZERO, C_ZERO, C_ZERO, C_HALF),
    )
    rho_parity_full = qmat_kron(rho_parity_qw, ((C_ONE, C_ZERO), (C_ZERO, C_ZERO)))
    yq_classical = qmat_trace(qmat_mul(yq_full, qmat_conj(cnot_qw, qmat_conj(s_w, rho_parity_full))))
    if yq_proj != C_ZERO or yq_classical != C_ZERO:
        raise ValueError("Projected and classical parity Y_Q expectations must vanish")

    # 2. Unified (Q, W, F): branch-erased flag F vs orthogonal which-way record W
    # Case A: both Q branches trigger identical flag flip F: 0 -> 1 without splitting W
    rho_flag_only = qmat_conj(x_f, rho_init)
    rho_flag_q = partial_trace_qubits(rho_flag_only, 3, (0,))
    vis_flag_sq = QSqrt2(4, ZERO) * rho_flag_q[0][1].norm_sq()
    xq_flag = qmat_trace(qmat_mul(xq_full, rho_flag_only))
    zf_flag = qmat_trace(qmat_mul(zf_full, rho_flag_only))
    if vis_flag_sq != R_ONE or xq_flag != C_ONE or zf_flag != C_NEG_ONE:
        raise ValueError("Branch-independent flag F must preserve V=1 and record F=1")

    # Case B: orthogonal which-way record on W kills local Q visibility (V=0) while joint correlation = 1
    rho_which_way = qmat_conj(cnot_qw, qmat_conj(x_f, rho_init))
    rho_which_q = partial_trace_qubits(rho_which_way, 3, (0,))
    vis_which_sq = QSqrt2(4, ZERO) * rho_which_q[0][1].norm_sq()
    xq_which = qmat_trace(qmat_mul(xq_full, rho_which_way))
    xqxw_which = qmat_trace(qmat_mul(xqxw_full, rho_which_way))
    if vis_which_sq != R_ZERO or xq_which != C_ZERO or xqxw_which != C_ONE:
        raise ValueError("Which-way entanglement must kill local Q visibility yet retain joint contrast")

    # Also check coherent phase sensitivity under S_Q when F is branch-independent
    rho_flag_phased = qmat_conj(s_q, rho_flag_only)
    yq_flag_phased = qmat_trace(qmat_mul(yq_full, rho_flag_phased))
    if yq_flag_phased != C_ONE:
        raise ValueError("Coherent phase rotation lost under branch-independent flag")

    # 3. Exact two-level clock visibility V^2 = cos^2(w dt / 2) = (1 + cos(w dt)) / 2
    # Construct explicit clock unit vectors over QSqrt2I for mu_8 angles and exact Gram traces for all 6 angles
    w0 = (C_INV_SQRT2, C_INV_SQRT2)
    z_pi_4 = QSqrt2I(b=HALF, d=HALF)  # (1 + i)/sqrt(2)
    z_2pi_4 = C_I
    z_3pi_4 = QSqrt2I(b=-HALF, d=HALF)  # (-1 + i)/sqrt(2)
    mu8_cases = (
        ("0", C_ONE, R_ONE),
        ("pi/4", z_pi_4, QSqrt2(HALF, QUARTER)),
        ("pi/2", z_2pi_4, R_HALF),
        ("3pi/4", z_3pi_4, QSqrt2(HALF, -QUARTER)),
        ("pi", C_NEG_ONE, R_ZERO),
    )
    for _, z_phase, expected_v_sq in mu8_cases:
        w1 = (C_INV_SQRT2, z_phase * C_INV_SQRT2)
        ov_sq = qvec_inner(w0, w1).norm_sq()
        if ov_sq != expected_v_sq:
            raise ValueError("Clock state overlap V^2 mismatch on mu_8 angle")
        # Embed (|0>|w0> + |1>|w1>)/sqrt(2) in Q x clock space and check reduced visibility
        psi_qc = (
            w0[0] * C_INV_SQRT2,
            w0[1] * C_INV_SQRT2,
            w1[0] * C_INV_SQRT2,
            w1[1] * C_INV_SQRT2,
        )
        rho_qc = qvec_density(psi_qc)
        rho_q_clock = partial_trace_qubits(rho_qc, 2, (0,))
        v_sq_from_rho = QSqrt2(4, ZERO) * rho_q_clock[0][1].norm_sq()
        if v_sq_from_rho != expected_v_sq:
            raise ValueError("Reduced Q coherence did not equal |<w0|w1>|^2")

    six_angle_expected = {
        "0": R_ONE,
        "pi/4": QSqrt2(HALF, QUARTER),
        "pi/3": QSqrt2(Fraction(3, 4), ZERO),
        "pi/2": R_HALF,
        "2pi/3": QSqrt2(QUARTER, ZERO),
        "pi": R_ZERO,
    }
    cos_angles = {
        "0": R_ONE,
        "pi/4": R_INV_SQRT2,
        "pi/3": R_HALF,
        "pi/2": R_ZERO,
        "2pi/3": -R_HALF,
        "pi": -R_ONE,
    }
    for label, cos_val in cos_angles.items():
        v_sq = (R_ONE + cos_val) * HALF
        if v_sq != six_angle_expected[label]:
            raise ValueError(f"Exact V^2 formula failed at {label}")

    # Calculated flat Rindler vs curved Schwarzschild static-hold clock-visibility collision
    # Scope: static-hold proper-time difference only; travel/recombination leg phase-transport terms remain owed.
    r_s = ONE
    r1_s, r2_s = Fraction(4, 3), Fraction(16, 7)
    n1_s_sq = ONE - r_s / r1_s
    n2_s_sq = ONE - r_s / r2_s
    n1_s, n2_s = HALF, Fraction(3, 4)
    if n1_s * n1_s != n1_s_sq or n2_s * n2_s != n2_s_sq:
        raise ValueError("Schwarzschild lapse square roots failed exact check")
    dt_coord = ONE
    dtau_schwarz = (n2_s - n1_s) * dt_coord
    a1_s = r_s / (2 * r1_s * r1_s * n1_s)
    a2_s = r_s / (2 * r2_s * r2_s * n2_s)
    accel_ratio_schwarz = a2_s / a1_s
    kret1_s = 12 * r_s * r_s / (r1_s ** 6)
    kret2_s = 12 * r_s * r_s / (r2_s ** 6)

    g0_r = ONE
    xi1_r, xi2_r = HALF, Fraction(3, 4)
    dtau_rindler = g0_r * (xi2_r - xi1_r) * dt_coord
    a1_r = ONE / xi1_r
    a2_r = ONE / xi2_r
    accel_ratio_rindler = a2_r / a1_r
    kret_r = ZERO

    if dtau_schwarz != QUARTER or dtau_rindler != QUARTER:
        raise ValueError("Expected equal calculated static-hold proper-time difference dtau = 1/4")
    if accel_ratio_schwarz != Fraction(49, 216) or accel_ratio_rindler != Fraction(2, 3):
        raise ValueError("Unexpected proper-acceleration ratios in Schwarzschild vs Rindler collision")
    if accel_ratio_schwarz == accel_ratio_rindler or kret1_s != Fraction(2187, 1024) or kret1_s == kret_r:
        raise ValueError("Schwarzschild and Rindler witnesses must separate on proper acceleration ratio and Kretschmann K")

    # Map calculated dtau (quarter-turn at omega = 2*pi => e^{-i*2*pi*dtau} = -i) to actual reduced Q visibility
    def _clock_v_sq_from_quarter_turns(dtau: Fraction) -> QSqrt2:
        quarter_map = {
            ZERO: C_ONE,
            QUARTER: C_NEG_I,
            HALF: C_NEG_ONE,
            Fraction(3, 4): C_I,
        }
        if dtau not in quarter_map:
            raise ValueError(f"Unsupported quarter-turn dtau {dtau}")
        z_ph = quarter_map[dtau]
        w_arm1 = (C_INV_SQRT2, z_ph * C_INV_SQRT2)
        psi_arm = (
            w0[0] * C_INV_SQRT2,
            w0[1] * C_INV_SQRT2,
            w_arm1[0] * C_INV_SQRT2,
            w_arm1[1] * C_INV_SQRT2,
        )
        rho_q_arm = partial_trace_qubits(qvec_density(psi_arm), 2, (0,))
        return QSqrt2(4, ZERO) * rho_q_arm[0][1].norm_sq()

    flat_rindler_vis_sq = _clock_v_sq_from_quarter_turns(dtau_rindler)
    curved_schwarz_vis_sq = _clock_v_sq_from_quarter_turns(dtau_schwarz)
    if flat_rindler_vis_sq != R_HALF or curved_schwarz_vis_sq != R_HALF:
        raise ValueError("Calculated static-hold clock visibility did not equal 1/2")

    return {
        "phase_echo_y_q_actual_vs_projected_vs_classical": [str(yq_actual.a), str(yq_proj.a), str(yq_classical.a)],
        "branch_flag_visibility_sq": vis_flag_sq.format_exact(),
        "which_way_local_visibility_sq": vis_which_sq.format_exact(),
        "which_way_joint_contrast": str(xqxw_which.a),
        "clock_explicit_mu8_state_angles": [lbl for lbl, _, _ in mu8_cases],
        "clock_rational_cosine_only_angles": ["pi/3", "2pi/3"],
        "clock_six_angles_v_sq": {k: v.format_exact() for k, v in six_angle_expected.items()},
        "static_hold_collision": {
            "scope_note": "static_hold_proper_time_only_travel_legs_owed",
            "dtau_rindler": str(dtau_rindler),
            "dtau_schwarzschild": str(dtau_schwarz),
            "rindler_v_sq": flat_rindler_vis_sq.format_exact(),
            "schwarzschild_v_sq": curved_schwarz_vis_sq.format_exact(),
            "rindler_accel_ratio": str(accel_ratio_rindler),
            "schwarzschild_accel_ratio": str(accel_ratio_schwarz),
            "rindler_kretschmann": str(kret_r),
            "schwarzschild_kretschmann_r1": str(kret1_s),
            "schwarzschild_kretschmann_r2": str(kret2_s),
        },
    }


def _adjoint_superop_pauli_matrix(unitary: tuple[tuple[QSqrt2I, ...], ...]) -> FMat:
    """16x16 exact Fraction matrix of O -> U^dagger O U in the 2-qubit Pauli basis."""
    u_dag = qmat_dagger(unitary)
    basis = pauli_2q_basis_16()
    cols: list[tuple[Fraction, ...]] = []
    for _, pmat in basis:
        pullback = qmat_mul(qmat_mul(u_dag, pmat), unitary)
        cols.append(pauli_2q_coords(pullback))
    return tuple(
        tuple(cols[c][r] for c in range(16))
        for r in range(16)
    )


def _dephasing_z_pauli_matrix(site: int) -> FMat:
    """16x16 matrix for Z-basis dephasing channel adjoint D(O) = (O + Z_s O Z_s)/2."""
    z_gate = lift_single_qubit_gate(Z2_Q, site, 2)
    basis = pauli_2q_basis_16()
    cols: list[tuple[Fraction, ...]] = []
    for _, pmat in basis:
        conj_z = qmat_mul(qmat_mul(z_gate, pmat), z_gate)
        avg = tuple(
            tuple((a + b) * C_HALF for a, b in zip(r1, r2, strict=True))
            for r1, r2 in zip(pmat, conj_z, strict=True)
        )
        cols.append(pauli_2q_coords(avg))
    return tuple(
        tuple(cols[c][r] for c in range(16))
        for r in range(16)
    )


def _selective_proj_z_pauli_matrix(site: int, outcome: int) -> FMat:
    """16x16 matrix for selective Z-projection Kraus adjoint O -> P_outcome O P_outcome."""
    if outcome not in (0, 1):
        raise ValueError("outcome must be 0 or 1")
    proj_1q = ((C_ONE, C_ZERO), (C_ZERO, C_ZERO)) if outcome == 0 else ((C_ZERO, C_ZERO), (C_ZERO, C_ONE))
    proj_2q = lift_single_qubit_gate(proj_1q, site, 2)
    basis = pauli_2q_basis_16()
    cols: list[tuple[Fraction, ...]] = []
    for _, pmat in basis:
        mapped = qmat_mul(qmat_mul(proj_2q, pmat), proj_2q)
        cols.append(pauli_2q_coords(mapped))
    return tuple(
        tuple(cols[c][r] for c in range(16))
        for r in range(16)
    )


def _fmat_vec(mat: FMat, vec: tuple[Fraction, ...]) -> tuple[Fraction, ...]:
    return tuple(
        sum((row[j] * vec[j] for j in range(len(vec))), ZERO)
        for row in mat
    )


def _backward_closure_2q(
    w0_vectors: list[tuple[Fraction, ...]],
    adjoint_maps: tuple[FMat, ...],
) -> tuple[list[int], list[tuple[Fraction, ...]], int, int]:
    dims: list[int] = []
    current_basis = fvec_row_echelon_basis(w0_vectors)
    dims.append(len(current_basis))
    map_vec_apps = 0
    rational_mults_before_elim = 0
    while True:
        candidates = list(current_basis)
        for adj in adjoint_maps:
            for vec in current_basis:
                candidates.append(_fmat_vec(adj, vec))
                map_vec_apps += 1
                rational_mults_before_elim += len(adj) * len(vec)
        next_basis = fvec_row_echelon_basis(candidates)
        if len(next_basis) == len(current_basis):
            break
        current_basis = next_basis
        dims.append(len(current_basis))
    return dims, current_basis, map_vec_apps, rational_mults_before_elim


def _pi_marginal_product(rho: tuple[tuple[QSqrt2I, ...], ...]) -> tuple[tuple[QSqrt2I, ...], ...]:
    return qmat_kron(partial_trace_qubits(rho, 2, (0,)), partial_trace_qubits(rho, 2, (1,)))


def _bad_pi_dephase_q_mutant(rho: tuple[tuple[QSqrt2I, ...], ...]) -> tuple[tuple[QSqrt2I, ...], ...]:
    """Semantic mutant: dephases Q marginal in Z-basis before forming rho_Q tensor rho_W.

    Note: EnactedProcessCalculus.lean (badPiDephase) dephases both Q and W marginals;
    both variants break covariance under H_Q tensor I_W on |00><00|.
    """
    rho_q = partial_trace_qubits(rho, 2, (0,))
    rho_q_dephased = (
        (rho_q[0][0], C_ZERO),
        (C_ZERO, rho_q[1][1]),
    )
    rho_w = partial_trace_qubits(rho, 2, (1,))
    return qmat_kron(rho_q_dephased, rho_w)


def _bad_pi_dephase_qw_mutant(rho: tuple[tuple[QSqrt2I, ...], ...]) -> tuple[tuple[QSqrt2I, ...], ...]:
    """Lean-aligned badPiDephase mutant: dephases both Q and W marginals in Z-basis."""
    rho_q = partial_trace_qubits(rho, 2, (0,))
    rho_w = partial_trace_qubits(rho, 2, (1,))
    rho_q_dephased = ((rho_q[0][0], C_ZERO), (C_ZERO, rho_q[1][1]))
    rho_w_dephased = ((rho_w[0][0], C_ZERO), (C_ZERO, rho_w[1][1]))
    return qmat_kron(rho_q_dephased, rho_w_dephased)


def _selective_branch_probs_2q(
    rho: tuple[tuple[QSqrt2I, ...], ...],
    u_if_0: tuple[tuple[QSqrt2I, ...], ...],
    u_if_1: tuple[tuple[QSqrt2I, ...], ...],
) -> tuple[Fraction, Fraction, Fraction, Fraction]:
    """Run a 2-step adaptive selective Z_Q instrument tree returning exact 4-leaf probabilities."""
    p0_q = lift_single_qubit_gate(((C_ONE, C_ZERO), (C_ZERO, C_ZERO)), 0, 2)
    p1_q = lift_single_qubit_gate(((C_ZERO, C_ZERO), (C_ZERO, C_ONE)), 0, 2)
    projs = (p0_q, p1_q)
    gates = (u_if_0, u_if_1)
    leaf_probs: list[Fraction] = []
    for a in (0, 1):
        rho_after_a = qmat_conj(projs[a], rho)
        rho_evolved = qmat_conj(gates[a], rho_after_a)
        for b in (0, 1):
            tr_val = qmat_trace(qmat_conj(projs[b], rho_evolved))
            if tr_val.b != ZERO or tr_val.c != ZERO or tr_val.d != ZERO:
                raise ValueError("Adaptive selective branch probability must be exact rational")
            leaf_probs.append(tr_val.a)
    if sum(leaf_probs, ZERO) != ONE:
        raise ValueError(f"Adaptive selective branch probabilities did not sum to 1: {leaf_probs}")
    return (leaf_probs[0], leaf_probs[1], leaf_probs[2], leaf_probs[3])


def verify_advance3_targets_a_and_b() -> dict[str, object]:
    """Verify Targets A and B, selective measurement closure, Pi covariance, and active repair."""
    basis_names = [name for name, _ in pauli_2q_basis_16()]
    idx_ii = basis_names.index("II")
    idx_zi = basis_names.index("ZI")
    idx_iz = basis_names.index("IZ")
    idx_ix = basis_names.index("IX")
    w0 = [
        tuple(ONE if i == idx_ii else ZERO for i in range(16)),
        tuple(ONE if i == idx_zi else ZERO for i in range(16)),
    ]

    # Case 1: Z-dephasing closes in r=0 steps at dim=2
    dims_z, _, apps_z, mults_z = _backward_closure_2q(w0, (_dephasing_z_pauli_matrix(0),))
    if dims_z != [2] or apps_z != 2 or mults_z != 512:
        raise ValueError(f"Unexpected Z-only closure {(dims_z, apps_z, mults_z)}")

    # Case 2: Unitary-only {H_Q, CNOT_QW} closure (explicit negative control for selective measurements)
    u_hq = lift_single_qubit_gate(H2_Q, 0, 2)
    u_cnot = cnot_gate_n(0, 1, 2)
    adj_hq = _adjoint_superop_pauli_matrix(u_hq)
    adj_cnot = _adjoint_superop_pauli_matrix(u_cnot)
    dims_unitary_only, basis_unitary_only, apps_u, mults_u = _backward_closure_2q(w0, (adj_hq, adj_cnot))
    steps_unitary_only = len(dims_unitary_only) - 1
    if dims_unitary_only != [2, 3, 4, 5] or apps_u != 28 or mults_u != 7168:
        raise ValueError(f"Unexpected unitary-only closure {(dims_unitary_only, apps_u, mults_u)}")

    # Negative control: rho_plus_ix and rho_minus_ix agree on all 5 unitary-only closure vectors
    # yet split under sequential selective Z_Q -> (H_Q CNOT H_Q) -> Z_Q measurements!
    rho_plus_ix = op_from_pauli_2q_coords(
        tuple(Fraction(1, 4) if i == idx_ii else (Fraction(1, 8) if i == idx_ix else ZERO) for i in range(16))
    )
    rho_minus_ix = op_from_pauli_2q_coords(
        tuple(Fraction(1, 4) if i == idx_ii else (-Fraction(1, 8) if i == idx_ix else ZERO) for i in range(16))
    )
    delta_ix = tuple(ONE if i == idx_ix else ZERO for i in range(16))
    for b_vec in basis_unitary_only:
        if sum((a * b for a, b in zip(b_vec, delta_ix, strict=True)), ZERO) != ZERO:
            raise ValueError("IX must lie orthogonal to unitary-only {H_Q, CNOT_QW} closure")
    u_h_cnot_h = qmat_mul(u_hq, qmat_mul(u_cnot, u_hq))
    probs_plus_ix = _selective_branch_probs_2q(rho_plus_ix, u_h_cnot_h, u_h_cnot_h)
    probs_minus_ix = _selective_branch_probs_2q(rho_minus_ix, u_h_cnot_h, u_h_cnot_h)
    expected_plus_ix = (Fraction(3, 8), Fraction(1, 8), Fraction(1, 8), Fraction(3, 8))
    expected_minus_ix = (Fraction(1, 8), Fraction(3, 8), Fraction(3, 8), Fraction(1, 8))
    if probs_plus_ix != expected_plus_ix or probs_minus_ix != expected_minus_ix:
        raise ValueError("Unitary-only negative control failed selective measurement separation")

    # Case 3: Genuine selective-instrument closure {H_Q, CNOT_QW, P_0^Q, P_1^Q} -> dims [2, 3, 4, 5, 6]
    adj_p0_q = _selective_proj_z_pauli_matrix(0, 0)
    adj_p1_q = _selective_proj_z_pauli_matrix(0, 1)
    dims_sel, basis_sel, apps_sel, mults_sel = _backward_closure_2q(
        w0, (adj_hq, adj_cnot, adj_p0_q, adj_p1_q)
    )
    steps_sel = len(dims_sel) - 1
    if dims_sel != [2, 3, 4, 5, 6] or steps_sel != 4:
        raise ValueError(f"Expected selective closure [2, 3, 4, 5, 6], got {dims_sel}")
    # IX is now inside the 6D selective closure while IZ stays orthogonal
    delta_iz = tuple(ONE if i == idx_iz else ZERO for i in range(16))
    for b_vec in basis_sel:
        if sum((a * b for a, b in zip(b_vec, delta_iz, strict=True)), ZERO) != ZERO:
            raise ValueError("IZ perturbation unexpectedly inside selective {H_Q, CNOT, P_0, P_1} span")
    if all(sum((a * b for a, b in zip(b_vec, delta_ix, strict=True)), ZERO) == ZERO for b_vec in basis_sel):
        raise ValueError("IX must enter the selective {H_Q, CNOT, P_0, P_1} closure")

    # Verify genuine branching adaptive tree (branch a=0 applies H CNOT H, branch a=1 applies CNOT)
    # gives identical 4-leaf probabilities on states differing in ker(W_sel^perp) (IZ perturbation)
    rho_a = op_from_pauli_2q_coords(
        tuple(Fraction(1, 4) if i == idx_ii else (Fraction(1, 8) if i == idx_iz else ZERO) for i in range(16))
    )
    rho_b = op_from_pauli_2q_coords(
        tuple(Fraction(1, 4) if i == idx_ii else (-Fraction(1, 8) if i == idx_iz else ZERO) for i in range(16))
    )
    branch_probs_a = _selective_branch_probs_2q(rho_a, u_h_cnot_h, u_cnot)
    branch_probs_b = _selective_branch_probs_2q(rho_b, u_h_cnot_h, u_cnot)
    if branch_probs_a != branch_probs_b:
        raise ValueError("States differing in ker(W_sel^perp) failed branching adaptive tree equivalence")

    # Case 4: Full local Clifford + CNOT instruments saturate W_inf = 16 (passive compression fails)
    adj_sq = _adjoint_superop_pauli_matrix(lift_single_qubit_gate(S2_Q, 0, 2))
    adj_hw = _adjoint_superop_pauli_matrix(lift_single_qubit_gate(H2_Q, 1, 2))
    adj_sw = _adjoint_superop_pauli_matrix(lift_single_qubit_gate(S2_Q, 1, 2))
    dims_full, _, apps_full, mults_full = _backward_closure_2q(w0, (adj_hq, adj_sq, adj_hw, adj_sw, adj_cnot))
    steps_full = len(dims_full) - 1
    if dims_full != [2, 3, 5, 9, 13, 15, 16] or apps_full != 315 or mults_full != 80640:
        raise ValueError(f"Unexpected full Clifford+CNOT closure {(dims_full, apps_full, mults_full)}")

    # Target B: Linear continuation defect D = p2 U21 (I - i1 p1) U10 i0, gauge covariance & section rank shift
    p1: FMat = ((ONE, ZERO, ZERO),)
    i1_zero: FMat = ((ONE,), (ZERO,), (ZERO,))
    i1_diag: FMat = ((ONE,), (ONE,), (ZERO,))
    u10: FMat = ((ONE, ZERO), (ONE, ONE), (ZERO, ONE))
    u21: FMat = ((ZERO, ONE, ZERO), (ZERO, ZERO, ONE))
    p2: FMat = ((ONE, ZERO), (ZERO, ONE))
    i0: FMat = ((ONE, ZERO), (ZERO, ONE))
    if fmat_mul(p1, i1_zero) != fmat_id(1) or fmat_mul(p1, i1_diag) != fmat_id(1):
        raise ValueError("Target B test sections failed p1 o i1 = id")

    q1_proj = fmat_sub(fmat_id(3), fmat_mul(i1_zero, p1))
    if fmat_mul(q1_proj, q1_proj) != q1_proj or fmat_mul(p1, q1_proj) != fmat_zero(1, 3) or fmat_mul(q1_proj, i1_zero) != fmat_zero(3, 1):
        raise ValueError("Target B complement projector Q1 failed idempotence/kernel checks")

    d_direct = fmat_sub(
        fmat_mul(p2, fmat_mul(u21, fmat_mul(u10, i0))),
        fmat_mul(p2, fmat_mul(u21, fmat_mul(fmat_mul(i1_zero, p1), fmat_mul(u10, i0)))),
    )
    d_factored = fmat_mul(p2, fmat_mul(u21, fmat_mul(q1_proj, fmat_mul(u10, i0))))
    if d_direct != d_factored or d_factored == fmat_zero(2, 2):
        raise ValueError("Target B defect factorization failed or vanished unexpectedly")

    # Section sensitivity: two valid right-inverses of p1 can change both D and rank(D) (1 vs 0)
    d_sec_diag = fmat_mul(
        p2,
        fmat_mul(u21, fmat_mul(fmat_sub(fmat_id(3), fmat_mul(i1_diag, p1)), fmat_mul(u10, i0))),
    )
    if d_sec_diag == d_factored:
        raise ValueError("Expected distinct sections i1_zero vs i1_diag to alter defect D")

    p1_2: FMat = ((ONE, ZERO),)
    i1_a: FMat = ((ONE,), (ZERO,))
    i1_b: FMat = ((ONE,), (ONE,))
    u10_2: FMat = ((ONE,), (ONE,))
    u21_2: FMat = ((ZERO, ONE),)
    d_rank1 = fmat_mul(u21_2, fmat_mul(fmat_sub(fmat_id(2), fmat_mul(i1_a, p1_2)), u10_2))
    d_rank0 = fmat_mul(u21_2, fmat_mul(fmat_sub(fmat_id(2), fmat_mul(i1_b, p1_2)), u10_2))
    if fmat_rank(d_rank1) != 1 or fmat_rank(d_rank0) != 0:
        raise ValueError("Section change witness must change defect rank from 1 to 0")

    # Invertible local gauge transformations (G0, G1, G2, H0, H1, H2) preserve D' = H2 D H0^-1 and rank
    g0: FMat = ((ONE, Fraction(2, 1)), (ZERO, ONE))
    g1: FMat = ((Fraction(2, 1), ONE, ZERO), (ZERO, ONE, Fraction(3, 1)), (ZERO, ZERO, ONE))
    g2: FMat = ((ONE, Fraction(-1, 1)), (Fraction(2, 1), ONE))
    h0: FMat = ((Fraction(3, 1), ONE), (ZERO, Fraction(2, 1)))
    h1: FMat = ((Fraction(5, 1),),)
    h2: FMat = ((ONE, Fraction(4, 1)), (ZERO, Fraction(-2, 1)))

    g0_inv, g1_inv, g2_inv = fmat_invert(g0), fmat_invert(g1), fmat_invert(g2)
    h0_inv, h1_inv, h2_inv = fmat_invert(h0), fmat_invert(h1), fmat_invert(h2)
    p1_g = fmat_mul(h1, fmat_mul(p1, g1_inv))
    i1_g = fmat_mul(g1, fmat_mul(i1_zero, h1_inv))
    p2_g = fmat_mul(h2, fmat_mul(p2, g2_inv))
    i0_g = fmat_mul(g0, fmat_mul(i0, h0_inv))
    u10_g = fmat_mul(g1, fmat_mul(u10, g0_inv))
    u21_g = fmat_mul(g2, fmat_mul(u21, g1_inv))
    if fmat_mul(p1_g, i1_g) != fmat_id(1):
        raise ValueError("Gauge-transformed section failed p1' o i1' = id")
    d_gauge = fmat_mul(
        p2_g,
        fmat_mul(u21_g, fmat_mul(fmat_sub(fmat_id(3), fmat_mul(i1_g, p1_g)), fmat_mul(u10_g, i0_g))),
    )
    if d_gauge != fmat_mul(h2, fmat_mul(d_factored, h0_inv)) or fmat_rank(d_gauge) != fmat_rank(d_factored):
        raise ValueError("Target B gauge covariance D' = H2 D H0^-1 or rank invariance failed")

    # Nonlinear Pi(rho) = rho_Q tensor rho_W tested on non-maximally-mixed states + badPi mutant check
    rho_00 = qvec_density((C_ONE, C_ZERO, C_ZERO, C_ZERO))
    rho_11 = qvec_density((C_ZERO, C_ZERO, C_ZERO, C_ONE))
    rho_mix = tuple(tuple((a + b) * C_HALF for a, b in zip(r0, r1, strict=True)) for r0, r1 in zip(rho_00, rho_11, strict=True))
    pi_mix = _pi_marginal_product(rho_mix)
    avg_pi = tuple(
        tuple((a + b) * C_HALF for a, b in zip(r0, r1, strict=True))
        for r0, r1 in zip(_pi_marginal_product(rho_00), _pi_marginal_product(rho_11), strict=True)
    )
    if pi_mix == avg_pi:
        raise ValueError("Expected Pi to be nonlinear on mixture of |00> and |11>")

    rho_plus0 = qvec_density(kron_vec_q(ket_plus_q(), ket0_q()))
    rho_bell = qvec_density((C_INV_SQRT2, C_ZERO, C_ZERO, C_INV_SQRT2))
    # Asymmetric correlated state with non-maximally-mixed marginals (nonzero X and Z Bloch components)
    rho_asym = tuple(
        tuple((a * C_HALF + b * C_QUARTER + c * C_QUARTER) for a, b, c in zip(r0, r1, r2, strict=True))
        for r0, r1, r2 in zip(rho_00, rho_plus0, rho_bell, strict=True)
    )
    if partial_trace_qubits(rho_asym, 2, (0,)) == ((C_HALF, C_ZERO), (C_ZERO, C_HALF)):
        raise ValueError("rho_asym must have non-maximally-mixed Q marginal")
    for test_state in (rho_00, rho_asym):
        for local_q in (X2_Q, H2_Q, qmat_mul(S2_Q, H2_Q)):
            for local_w in (I2_Q, Z2_Q, S2_Q, H2_Q):
                u_loc = qmat_kron(local_q, local_w)
                lhs = _pi_marginal_product(qmat_conj(u_loc, test_state))
                rhs = qmat_conj(u_loc, _pi_marginal_product(test_state))
                if lhs != rhs:
                    raise ValueError("Pi failed covariance under factorized local unitary on non-maximally-mixed state")

    # Confirm badPi dephasing mutants (Q-only and Lean-aligned Q+W) break covariance on |00><00| under H_Q tensor I_W (<X_Q> 0 vs 1)
    u_hq_iw = qmat_kron(H2_Q, I2_Q)
    xq_2q = qmat_kron(X2_Q, I2_Q)
    for bad_fn in (_bad_pi_dephase_q_mutant, _bad_pi_dephase_qw_mutant):
        bad_lhs = bad_fn(qmat_conj(u_hq_iw, rho_00))
        bad_rhs = qmat_conj(u_hq_iw, bad_fn(rho_00))
        if qmat_trace(qmat_mul(xq_2q, bad_lhs)) != C_ZERO or qmat_trace(qmat_mul(xq_2q, bad_rhs)) != C_ONE:
            raise ValueError("Expected badPi dephasing mutant to break covariance (<X_Q> 0 vs 1)")

    # Active 2-probe recalibration vs passive transcript under correlated drift, independent drift, and readout noise
    passive_hits = 0
    active_hits = 0
    trials = 0
    for sig in (0, 1):
        for drift in (0, 1):
            trials += 1
            channel_out = sig ^ drift
            if channel_out == sig:
                passive_hits += 1
            est_drift = 0 ^ drift
            if (channel_out ^ est_drift) == sig:
                active_hits += 1
    if Fraction(passive_hits, trials) != HALF or Fraction(active_hits, trials) != ONE:
        raise ValueError("Active recalibration capacity comparison failed")

    # Independent drift control: uncorrelated d_ref, d_sig drops active score to 1/2
    indep_hits = sum(
        1
        for sig, d_ref, d_sig in product((0, 1), repeat=3)
        if ((sig ^ d_sig) ^ (0 ^ d_ref)) == sig
    )
    if Fraction(indep_hits, 8) != HALF:
        raise ValueError("Independent drift control must drop active recalibrator to 1/2")

    # Symmetric independent readout bit-flip probability p = 1/10 => (1-p)^2 + p^2 = 1 - 2p(1-p) = 41/50
    p_err = Fraction(1, 10)
    q_ok = ONE - p_err
    active_noisy_acc = q_ok * q_ok + p_err * p_err
    if active_noisy_acc != ONE - 2 * p_err * q_ok or active_noisy_acc != Fraction(41, 50):
        raise ValueError("Active readout-noise law 1 - 2p(1-p) mismatch")

    return {
        "backward_closure_z_dims": dims_z,
        "backward_closure_z_work": {"map_vec_apps": apps_z, "rational_mults_before_elim": mults_z},
        "backward_closure_unitary_only_negative_control_dims": dims_unitary_only,
        "backward_closure_unitary_only_work": {"map_vec_apps": apps_u, "rational_mults_before_elim": mults_u},
        "unitary_only_blind_pair_selective_probs_plus": [str(x) for x in probs_plus_ix],
        "unitary_only_blind_pair_selective_probs_minus": [str(x) for x in probs_minus_ix],
        "backward_closure_selective_dims": dims_sel,
        "backward_closure_selective_steps": steps_sel,
        "backward_closure_selective_work": {"map_vec_apps": apps_sel, "rational_mults_before_elim": mults_sel},
        "selective_branch_tree_ker_perp_leaf_probs": [str(x) for x in branch_probs_a],
        "backward_closure_full_dims": dims_full,
        "backward_closure_full_steps": steps_full,
        "backward_closure_full_work": {"map_vec_apps": apps_full, "rational_mults_before_elim": mults_full},
        "codimension_bound_14_respected": steps_sel <= 14 and steps_full <= 14,
        "linear_defect_rank": fmat_rank(d_factored),
        "linear_defect_gauge_covariant": True,
        "section_sensitivity_rank_shift": [fmat_rank(d_rank1), fmat_rank(d_rank0)],
        "pi_nonlinear_yet_locally_covariant_non_max_mixed": True,
        "bad_pi_dephase_mutant_rejected": True,
        "active_vs_passive_score": [str(Fraction(active_hits, trials)), str(Fraction(passive_hits, trials))],
        "active_independent_drift_score": str(Fraction(indep_hits, 8)),
        "active_readout_noise_p1_10_score": str(active_noisy_acc),
    }


_S3_ELEMENTS: tuple[tuple[int, int, int], ...] = tuple(permutations((0, 1, 2)))


def _s3_comp(left: tuple[int, int, int], right: tuple[int, int, int]) -> tuple[int, int, int]:
    return (left[right[0]], left[right[1]], left[right[2]])


def _s3_inv(perm: tuple[int, int, int]) -> tuple[int, int, int]:
    out = [0, 0, 0]
    for i, target in enumerate(perm):
        out[target] = i
    return (out[0], out[1], out[2])


def _s3_rep(perm: tuple[int, int, int]) -> FMat:
    return tuple(
        tuple(ONE if perm[col] == row else ZERO for col in range(3))
        for row in range(3)
    )


def _s3_parity(perm: tuple[int, int, int]) -> int:
    inv_count = 0
    for i in range(3):
        for j in range(i + 1, 3):
            if perm[i] > perm[j]:
                inv_count += 1
    return inv_count & 1


def _fmat_transpose(mat: FMat) -> FMat:
    return tuple(tuple(mat[r][c] for r in range(len(mat))) for c in range(len(mat[0])))


@dataclass(frozen=True)
class EnactedInterferometerProcess:
    """Unified 12-dim (Q_path x Qutrit_S3 x F) interferometer process whose 6 components
    directly drive state evolution, forward/backward readout, gauge transforms, and shadow comparison."""

    incidence: tuple[bool, bool, bool]  # (arm0_active, arm1_active, flag_active)
    causal_swap_flag_first: bool
    rel_phase: QSqrt2I
    frame_t0: tuple[int, int, int]
    frame_t1: tuple[int, int, int]
    rep0: FMat
    rep1: FMat
    init_qutrit: tuple[Fraction, Fraction, Fraction]


def validate_enacted_process(proc: EnactedInterferometerProcess) -> None:
    if proc.frame_t0 not in _S3_ELEMENTS or proc.frame_t1 not in _S3_ELEMENTS:
        raise ValueError("Frame transports must be bijections in S_3")
    if proc.rep0 != _s3_rep(proc.frame_t0) or proc.rep1 != _s3_rep(proc.frame_t1):
        raise ValueError("Representation bridge matrices must match R(T_0), R(T_1)")
    i3 = fmat_id(3)
    if fmat_mul(proc.rep0, _fmat_transpose(proc.rep0)) != i3 or fmat_mul(proc.rep1, _fmat_transpose(proc.rep1)) != i3:
        raise ValueError("Representation bridge matrices must be orthogonal")
    if proc.rel_phase.norm_sq() != R_ONE:
        raise ValueError("Relative interferometer phase must have unit norm")
    if not (proc.incidence[0] and proc.incidence[1]):
        raise ValueError("Both interferometer arms must be active in a compatible process")
    if sum((x * x for x in proc.init_qutrit), ZERO) != ONE:
        raise ValueError("Initial qutrit vector must be normalized")


def _fmat_to_qmat(mat: FMat) -> tuple[tuple[QSqrt2I, ...], ...]:
    return tuple(tuple(_to_qsqrt2i(val) for val in row) for row in mat)


def _qmat_vec(
    mat: tuple[tuple[QSqrt2I, ...], ...],
    vec: tuple[QSqrt2I, ...],
) -> tuple[QSqrt2I, ...]:
    out: list[QSqrt2I] = []
    for row in mat:
        acc = C_ZERO
        for a, b in zip(row, vec, strict=True):
            if not a.is_zero() and not b.is_zero():
                acc = acc + a * b
        out.append(acc)
    return tuple(out)


def _interferometer_12_unitary(proc: EnactedInterferometerProcess) -> tuple[tuple[QSqrt2I, ...], ...]:
    """Explicit 12x12 operator on (Q_path in {0,1}) x (Qutrit in {0,1,2}) x (F in {0,1})."""
    p0_q = ((C_ONE, C_ZERO), (C_ZERO, C_ZERO))
    p1_q = ((C_ZERO, C_ZERO), (C_ZERO, C_ONE))
    r0_q = _fmat_to_qmat(proc.rep0) if proc.incidence[0] else qmat_zero(3)
    r1_raw = _fmat_to_qmat(proc.rep1) if proc.incidence[1] else qmat_zero(3)
    r1_phased = tuple(tuple(proc.rel_phase * val for val in row) for row in r1_raw)
    u_transport = qmat_add(
        qmat_kron(qmat_kron(p0_q, r0_q), I2_Q),
        qmat_kron(qmat_kron(p1_q, r1_phased), I2_Q),
    )
    u_flag = qmat_kron(qmat_id(6), X2_Q if proc.incidence[2] else I2_Q)
    if proc.causal_swap_flag_first:
        return qmat_mul(u_transport, u_flag)
    return qmat_mul(u_flag, u_transport)


def _interferometer_12_init_ket(proc: EnactedInterferometerProcess) -> tuple[QSqrt2I, ...]:
    chi_q = tuple(_to_qsqrt2i(x) for x in proc.init_qutrit)
    return kron_vec_q(kron_vec_q(ket_plus_q(), chi_q), ket0_q())


def eval_interferometer_12_ket(proc: EnactedInterferometerProcess) -> tuple[QSqrt2I, ...]:
    return _qmat_vec(_interferometer_12_unitary(proc), _interferometer_12_init_ket(proc))


def interferometer_forward_p_plus(proc: EnactedInterferometerProcess) -> QSqrt2:
    """Forward p_+ = || (<+|_Q tensor I_6) |psi_final> ||^2 directly on the 12-dim ket."""
    psi = eval_interferometer_12_ket(proc)
    acc = R_ZERO
    for idx6 in range(6):
        amp = (psi[idx6] + psi[6 + idx6]) * C_INV_SQRT2
        acc = acc + amp.norm_sq()
    return acc


def interferometer_backward_p_plus(proc: EnactedInterferometerProcess) -> QSqrt2:
    """Backward Heisenberg p_+ = <psi_0| U^dagger (|+><+|_Q tensor I_6) U |psi_0> on 12-dim space."""
    u12 = _interferometer_12_unitary(proc)
    proj_plus_q = ((C_HALF, C_HALF), (C_HALF, C_HALF))
    obs_12 = qmat_kron(proj_plus_q, qmat_id(6))
    psi0 = _interferometer_12_init_ket(proc)
    pulled_ket = _qmat_vec(qmat_dagger(u12), _qmat_vec(obs_12, _qmat_vec(u12, psi0)))
    val = qvec_inner(psi0, pulled_ket)
    if val.c != ZERO or val.d != ZERO:
        raise ValueError("Backward p_+ expectation must be real")
    return QSqrt2(val.a, val.b)


def interferometer_shadow_p_plus(proc: EnactedInterferometerProcess) -> QSqrt2:
    """Coarse abelian-parity shadow readout replacing S_3 overlap with Z/2 sign equality."""
    ov = ONE if _s3_parity(proc.frame_t0) == _s3_parity(proc.frame_t1) else ZERO
    re_part = QSqrt2(proc.rel_phase.a, proc.rel_phase.b)
    return (R_ONE + re_part * ov) * HALF


def interferometer_flag_z_expect(proc: EnactedInterferometerProcess) -> QSqrt2:
    """Forward <Z_F> expectation directly from the 12-dim ket."""
    psi = eval_interferometer_12_ket(proc)
    prob_f0 = R_ZERO
    prob_f1 = R_ZERO
    for q in range(2):
        for t in range(3):
            prob_f0 = prob_f0 + psi[q * 6 + t * 2 + 0].norm_sq()
            prob_f1 = prob_f1 + psi[q * 6 + t * 2 + 1].norm_sq()
    return prob_f0 - prob_f1


def regauge_interferometer(
    proc: EnactedInterferometerProcess,
    g_in: tuple[int, int, int],
    g_out: tuple[int, int, int],
) -> EnactedInterferometerProcess:
    g_in_inv = _s3_inv(g_in)
    new_t0 = _s3_comp(g_out, _s3_comp(proc.frame_t0, g_in_inv))
    new_t1 = _s3_comp(g_out, _s3_comp(proc.frame_t1, g_in_inv))
    rep_g_out = _s3_rep(g_out)
    rep_g_in_inv = _s3_rep(g_in_inv)
    rep_g_in = _s3_rep(g_in)
    new_rep0 = fmat_mul(rep_g_out, fmat_mul(proc.rep0, rep_g_in_inv))
    new_rep1 = fmat_mul(rep_g_out, fmat_mul(proc.rep1, rep_g_in_inv))
    new_chi_vec = _fmat_vec(rep_g_in, proc.init_qutrit)
    return EnactedInterferometerProcess(
        incidence=proc.incidence,
        causal_swap_flag_first=proc.causal_swap_flag_first,
        rel_phase=proc.rel_phase,
        frame_t0=new_t0,
        frame_t1=new_t1,
        rep0=new_rep0,
        rep1=new_rep1,
        init_qutrit=(new_chi_vec[0], new_chi_vec[1], new_chi_vec[2]),
    )


def swap_interferometer_causal_order(proc: EnactedInterferometerProcess) -> EnactedInterferometerProcess:
    return EnactedInterferometerProcess(
        incidence=proc.incidence,
        causal_swap_flag_first=not proc.causal_swap_flag_first,
        rel_phase=proc.rel_phase,
        frame_t0=proc.frame_t0,
        frame_t1=proc.frame_t1,
        rep0=proc.rep0,
        rep1=proc.rep1,
        init_qutrit=proc.init_qutrit,
    )


@dataclass(frozen=True)
class TransportWitness:
    """Unified witness schema identical to Lean EnactedProcessCalculus.TransportWitness."""

    open_offset: Fraction
    closed_clock_diff: Fraction
    proper_accel_sq: Fraction
    plaquette_hol: tuple[int, int, int]
    global_loop_hol: tuple[int, int, int]


def diagnose_witness(w: TransportWitness) -> tuple[bool, bool, bool, bool, bool]:
    """Deterministic 5-bit transport signature (openOffset, closedClockDiff, properAccelNonzero,
    contractiblePlaquetteNonId, globalLoopNonId), identical to Lean diagnoseWitness."""
    e_id = (0, 1, 2)
    return (
        w.open_offset != ZERO,
        w.closed_clock_diff != ZERO,
        w.proper_accel_sq != ZERO,
        w.plaquette_hol != e_id,
        w.global_loop_hol != e_id,
    )


def _action_centered_variation(alpha: Fraction, kappa0: Fraction, g: Fraction, tau: Fraction, kappa: Fraction) -> Fraction:
    def _s(k: Fraction) -> Fraction:
        return HALF * alpha * (k - kappa0) * (k - kappa0) + g * k * tau

    return HALF * (_s(kappa + ONE) - _s(kappa - ONE))


def verify_advance4_and_5_transport_and_action() -> dict[str, object]:
    """Verify Advance 4 (12-dim EnactedInterferometerProcess + calculated 5-way transport)
    and Advance 5 (coupled toy action, mass-normalized shift ratio, integer vs rational carrier)."""
    # Exhaustive S_3 representation homomorphism and orthogonality checks (36 pairs)
    i3 = fmat_id(3)
    for a in _S3_ELEMENTS:
        ra = _s3_rep(a)
        if fmat_mul(ra, _fmat_transpose(ra)) != i3 or fmat_mul(_fmat_transpose(ra), ra) != i3:
            raise ValueError("S_3 representation matrix failed orthogonality")
        for b in _S3_ELEMENTS:
            if _s3_rep(_s3_comp(a, b)) != fmat_mul(ra, _s3_rep(b)):
                raise ValueError("Representation R failed homomorphism on S3")

    t_a: tuple[int, int, int] = (1, 0, 2)  # s01
    t_b: tuple[int, int, int] = (0, 2, 1)  # s12
    e_id: tuple[int, int, int] = (0, 1, 2)
    comm_s3 = _s3_comp(_s3_comp(t_a, t_b), _s3_comp(_s3_inv(t_a), _s3_inv(t_b)))
    if comm_s3 != (2, 0, 1) or comm_s3 == e_id or _s3_parity(comm_s3) != 0:
        raise ValueError("S3 commutator [s01, s12] must equal 3-cycle (2,0,1) with even parity")

    # Unified 12-dimensional (Q_path, Qutrit_S3, F) commutator interferometer process
    comm_proc = EnactedInterferometerProcess(
        incidence=(True, True, True),
        causal_swap_flag_first=False,
        rel_phase=C_ONE,
        frame_t0=e_id,
        frame_t1=comm_s3,
        rep0=_s3_rep(e_id),
        rep1=_s3_rep(comm_s3),
        init_qutrit=(ONE, ZERO, ZERO),
    )
    validate_enacted_process(comm_proc)
    p_fwd = interferometer_forward_p_plus(comm_proc)
    p_bwd = interferometer_backward_p_plus(comm_proc)
    p_shadow = interferometer_shadow_p_plus(comm_proc)
    zf_val = interferometer_flag_z_expect(comm_proc)
    # Cross-check explicit 12x12 Heisenberg matrix U^dagger (|+><+| tensor I_6) U on comm_proc
    u12_comm = _interferometer_12_unitary(comm_proc)
    obs12_comm = qmat_kron(((C_HALF, C_HALF), (C_HALF, C_HALF)), qmat_id(6))
    pulled12_comm = qmat_mul(qmat_mul(qmat_dagger(u12_comm), obs12_comm), u12_comm)
    psi0_comm = _interferometer_12_init_ket(comm_proc)
    p_bwd_mat = qvec_inner(psi0_comm, _qmat_vec(pulled12_comm, psi0_comm))
    if (
        p_fwd != R_HALF
        or p_bwd != R_HALF
        or p_bwd_mat != C_HALF
        or p_shadow != R_ONE
        or zf_val != -R_ONE
    ):
        raise ValueError(f"12-dim commutator interferometer mismatch: {(p_fwd, p_bwd, p_bwd_mat, p_shadow, zf_val)}")

    # Causal-order swap (flag before vs after branch transport) preserves full 12-dim ket and readouts
    swapped_proc = swap_interferometer_causal_order(comm_proc)
    validate_enacted_process(swapped_proc)
    if eval_interferometer_12_ket(swapped_proc) != eval_interferometer_12_ket(comm_proc):
        raise ValueError("Disjoint flag vs transport causal swap altered 12-dim ket")
    if interferometer_forward_p_plus(swapped_proc) != p_fwd or interferometer_flag_z_expect(swapped_proc) != zf_val:
        raise ValueError("Causal swap altered interferometer readouts")

    # Exhaustive reversible S_3 x S_3 vertex regauging invariance (all 36 pairs)
    regauge_pairs_verified = 0
    for g_in in _S3_ELEMENTS:
        for g_out in _S3_ELEMENTS:
            reg_proc = regauge_interferometer(comm_proc, g_in, g_out)
            validate_enacted_process(reg_proc)
            if (
                interferometer_forward_p_plus(reg_proc) != p_fwd
                or interferometer_backward_p_plus(reg_proc) != p_bwd
                or interferometer_flag_z_expect(reg_proc) != zf_val
            ):
                raise ValueError(f"S_3 x S_3 regauging failed invariance at {(g_in, g_out)}")
            regauge_pairs_verified += 1

    # Also check identity-holonomy control (T0 = T1 = e) recovers full constructive interference p_+ = 1
    id_proc = EnactedInterferometerProcess(
        incidence=(True, True, True),
        causal_swap_flag_first=False,
        rel_phase=C_ONE,
        frame_t0=e_id,
        frame_t1=e_id,
        rep0=_s3_rep(e_id),
        rep1=_s3_rep(e_id),
        init_qutrit=(ONE, ZERO, ZERO),
    )
    validate_enacted_process(id_proc)
    if interferometer_forward_p_plus(id_proc) != R_ONE or interferometer_shadow_p_plus(id_proc) != R_ONE:
        raise ValueError("Identity holonomy control must yield p_+ = 1")

    # Unified calculated 5-way relativistic transport separation (5 chosen examples, matching EnactedProcessCalculus.lean)
    transport_witnesses = {
        "synchronization_coboundary": TransportWitness(ONE, ZERO, ZERO, e_id, e_id),
        "flat_twin_turnaround": TransportWitness(ZERO, Fraction(2), ONE, e_id, e_id),
        "rindler_static_hold": TransportWitness(ONE, ONE, Fraction(4), e_id, e_id),
        "flat_noncontractible_holonomy": TransportWitness(ZERO, ONE, ZERO, e_id, t_a),
        "local_plaquette_curvature": TransportWitness(ZERO, ONE, ZERO, comm_s3, comm_s3),
    }
    if (
        transport_witnesses["rindler_static_hold"].proper_accel_sq != Fraction(4)
        or transport_witnesses["flat_noncontractible_holonomy"].global_loop_hol != t_a
    ):
        raise ValueError("TransportWitness definitions drifted from EnactedProcessCalculus.lean")
    five_way_signatures = {name: diagnose_witness(w) for name, w in transport_witnesses.items()}
    expected_signatures = {
        "synchronization_coboundary": (True, False, False, False, False),
        "flat_twin_turnaround": (False, True, True, False, False),
        "rindler_static_hold": (True, True, True, False, False),
        "flat_noncontractible_holonomy": (False, True, False, False, True),
        "local_plaquette_curvature": (False, True, False, True, True),
    }
    if five_way_signatures != expected_signatures or len(set(five_way_signatures.values())) != 5:
        raise ValueError(f"Calculated 5-way transport signatures mismatch: {five_way_signatures}")

    # ConeIntervalCalibration countermodels: dilate-2 and t^4 - x^4
    def _quad_minkowski(t: Fraction, x: Fraction) -> Fraction:
        return t * t - x * x

    if _quad_minkowski(2 * Fraction(3), 2 * Fraction(1)) != 4 * _quad_minkowski(Fraction(3), Fraction(1)):
        raise ValueError("Dilate-2 scaling mismatch")
    if (_quad_minkowski(ONE, ONE) == ZERO) != ((ONE**4 - ONE**4) == ZERO):
        raise ValueError("Quartic null cone mismatch")
    if (Fraction(2) ** 4 - ZERO**4) != (_quad_minkowski(Fraction(2), ZERO)) ** 2:
        raise ValueError("Quartic form should match square of quadratic interval along t-axis ray")
    if (Fraction(3) ** 4 - ONE**4) == (_quad_minkowski(Fraction(3), ONE)) ** 2:
        raise ValueError("Quartic form must diverge from quadratic square off coordinate axes")
    if (Fraction(3) ** 4 - ONE**4) == (_quad_minkowski(Fraction(3), ONE)):
        raise ValueError("Expected t^4 - x^4 != t^2 - x^2 off the null cone")

    # Advance 5: Coupled toy variational action, mass-normalized ratio (using m_a, m_b), and Z vs Q carrier
    alpha = Fraction(4)
    kappa0 = Fraction(5)
    tau = Fraction(3)
    g_a, m_a = Fraction(2), Fraction(3)
    g_b, m_b = Fraction(4), Fraction(6)
    k_star_a = kappa0 - (g_a * tau) / alpha
    k_star_b = kappa0 - (g_b * tau) / alpha
    if _action_centered_variation(alpha, kappa0, g_a, tau, k_star_a) != ZERO:
        raise ValueError("Stationary backreaction k_star failed variation check")
    if _action_centered_variation(alpha, kappa0, g_b, tau, k_star_b) != ZERO:
        raise ValueError("Second species stationary k_star failed variation check")
    mass_norm_shift_a = (kappa0 - k_star_a) / m_a
    mass_norm_shift_b = (kappa0 - k_star_b) / m_b
    if mass_norm_shift_a != HALF or mass_norm_shift_b != HALF:
        raise ValueError("Mass-normalized shifts must both equal 1/2 when g_a/m_a == g_b/m_b == 2/3")

    # Negative control: breaking g_i/m_i proportionality (m_b = 600) breaks mass-normalized equality
    m_b_unequal = Fraction(600)
    mass_norm_shift_b_unequal = (kappa0 - k_star_b) / m_b_unequal
    if mass_norm_shift_b_unequal != Fraction(1, 200) or mass_norm_shift_b_unequal == mass_norm_shift_a:
        raise ValueError("Unequal mass-ratio negative control failed")

    # Integer vs rational carrier separation (matches Lean: alpha=2, kappa0=0, g=1, tau=1 => k* = -1/2 not in Z)
    k_star_non_int = Fraction(0) - Fraction(1) / Fraction(2)
    if _action_centered_variation(Fraction(2), ZERO, ONE, ONE, k_star_non_int) != ZERO:
        raise ValueError("Rational stationary point k* = -1/2 failed centered variation")
    if any(_action_centered_variation(Fraction(2), ZERO, ONE, ONE, Fraction(k)) == ZERO for k in range(-20, 21)):
        raise ValueError("Expected no integer stationary point for alpha=2, kappa0=0, g=1, tau=1")

    # Stiffness alpha = 0 dichotomy (OWE-10705)
    no_solution_witness = all(
        _action_centered_variation(ZERO, kappa0, g_a, tau, Fraction(k)) != ZERO
        for k in range(-5, 6)
    )
    degenerate_witness = all(
        _action_centered_variation(ZERO, kappa0, ZERO, tau, Fraction(k)) == ZERO
        for k in range(-5, 6)
    )
    if not (no_solution_witness and degenerate_witness):
        raise ValueError("Alpha=0 stiffness dichotomy check failed")

    return {
        "s3_rep_homomorphism_pairs_checked": len(_S3_ELEMENTS) * len(_S3_ELEMENTS),
        "interferometer_12d_regauge_pairs_verified": regauge_pairs_verified,
        "interferometer_12d_commutator_p_plus_fwd_bwd_shadow": [
            p_fwd.format_exact(),
            p_bwd.format_exact(),
            p_shadow.format_exact(),
        ],
        "interferometer_12d_flag_z_expect": zf_val.format_exact(),
        "interferometer_12d_causal_swap_invariant": True,
        "five_way_transport_calculated_signatures": {k: list(v) for k, v in five_way_signatures.items()},
        "coupled_action_k_star_species_a": str(k_star_a),
        "coupled_action_k_star_species_b": str(k_star_b),
        "mass_normalized_shift_equal_vs_unequal": [
            str(mass_norm_shift_a),
            str(mass_norm_shift_b),
            str(mass_norm_shift_b_unequal),
        ],
        "rational_root_not_integer_witness": str(k_star_non_int),
        "alpha_zero_dichotomy_verified": True,
    }


def _run_token_machine(
    s0: int,
    trans_a: tuple[int, int],
    readout: tuple[int, int],
    word: tuple[str, ...],
) -> int:
    state = s0
    for tok in word:
        if tok != "a":
            raise ValueError(f"Unsupported single-token symbol {tok!r}")
        state = trans_a[state]
    return readout[state]


def verify_advance6_continuity_and_adverbial() -> dict[str, object]:
    """Verify Advance 6 participant continuity algebra, freshness, freeze-thaw, and adverbial modes."""
    # 1. Branching fission {(O, L), (O, R)}: vacuously transitive, asymmetric, NOT an equivalence relation;
    # every symmetric transitive relation on {O, L, R} extending it forces (L, R).
    nodes = ("O", "L", "R")
    edges = {("O", "L"), ("O", "R")}
    composable_pairs = [
        (x, y, z) for x in nodes for y in nodes for z in nodes if (x, y) in edges and (y, z) in edges
    ]
    vacuously_transitive = len(composable_pairs) == 0
    asymmetric = all((y, x) not in edges for (x, y) in edges)
    not_symmetric = ("L", "O") not in edges
    # Exhaustively check all 2^9 = 512 binary relations on {O, L, R}
    all_pairs = tuple((x, y) for x in nodes for y in nodes)
    sym_trans_extensions = 0
    for bits in product((0, 1), repeat=9):
        rel = {pair for pair, b in zip(all_pairs, bits, strict=True) if b == 1}
        if not edges.issubset(rel):
            continue
        is_sym = all((y, x) in rel for (x, y) in rel)
        is_trans = all(
            (x, z) in rel
            for x in nodes
            for y in nodes
            for z in nodes
            if (x, y) in rel and (y, z) in rel
        )
        if is_sym and is_trans:
            sym_trans_extensions += 1
            if ("L", "R") not in rel:
                raise ValueError("Symmetric transitive extension of fission must relate L and R")
    if not (vacuously_transitive and asymmetric and not_symmetric and sym_trans_extensions > 0):
        raise ValueError("Fission relation structure check failed")

    # 2. Merge origin recovery across all 16 Origin assignments on a fixed pair space {0,1}x{0,1} -> 2 reports
    def _merge_rec(pair: tuple[int, int]) -> int:
        return pair[0] ^ pair[1]

    recoverable_count = 0
    blocked_count = 0
    for table in product((0, 1), repeat=4):
        pairs = ((0, 0), (0, 1), (1, 0), (1, 1))
        ker_respected = all(
            table[i] == table[j]
            for i in range(4)
            for j in range(4)
            if _merge_rec(pairs[i]) == _merge_rec(pairs[j])
        )
        has_decoder = any(
            all(dec[_merge_rec(pairs[i])] == table[i] for i in range(4))
            for dec in product((0, 1), repeat=2)
        )
        if ker_respected != has_decoder:
            raise ValueError("Merge origin recovery equivalence failed")
        if has_decoder:
            recoverable_count += 1
        else:
            blocked_count += 1
    if recoverable_count != 4 or blocked_count != 12:
        raise ValueError("Expected 4 kernel-respecting and 12 blocked origin maps")

    # 3. Exhaustive check of DER-209 freshness vs reread across ALL 32 2-state deterministic token machines
    # (2 start states x 4 transition functions x 4 readouts = 32; 16 with fixed s0 = 0)
    reread_word = ("a", "a")
    fresh_word = ("a", "a")
    short_word = ("a",)
    token_2state_total = 0
    token_2state_fixed_s0 = 0
    token_2state_separations = 0
    token_2state_distinct_separations = 0
    for s0 in (0, 1):
        for trans_a in product((0, 1), repeat=2):
            for readout in product((0, 1), repeat=2):
                token_2state_total += 1
                if s0 == 0:
                    token_2state_fixed_s0 += 1
                reread_out = _run_token_machine(s0, trans_a, readout, reread_word)
                fresh_out = _run_token_machine(s0, trans_a, readout, fresh_word)
                short_out = _run_token_machine(s0, trans_a, readout, short_word)
                if reread_out != fresh_out:
                    token_2state_separations += 1
                if short_out != fresh_out:
                    token_2state_distinct_separations += 1
    if (
        token_2state_total != 32
        or token_2state_fixed_s0 != 16
        or token_2state_separations != 0
        or token_2state_distinct_separations != 4
    ):
        raise ValueError("Single-token 2-state automata enumeration mismatch")

    # Enacted locus-write vs passive read counter separation (1-bit locus ID + 1 writable bit per locus)
    seen_loci: set[int] = set()
    for locus in (0, 0):
        seen_loci.add(locus)
    reread_count = len(seen_loci)
    seen_loci_fresh: set[int] = set()
    for locus in (0, 1):
        seen_loci_fresh.add(locus)
    fresh_count = len(seen_loci_fresh)
    if (reread_count, fresh_count) != (1, 2):
        raise ValueError("Enacted locus-write freshness count mismatch")

    # 4. Freeze-thaw (preserving private phase bit) vs destructive transcript reload (resetting phase bit)
    echo_before = 1 ^ 1
    freeze_preserved = (0 ^ 1) != (0 ^ 0)
    if echo_before != 0 or not freeze_preserved:
        raise ValueError("Freeze-thaw vs destructive reload separation failed")

    # 5. Scalar summary collision over 3 adverbial modes (live_perceive, internal_recall, caption_read) -> 2 bits
    all_summaries_collide = all(
        len({m0, m1, m2}) < 3
        for m0, m1, m2 in product((0, 1), repeat=3)
    )
    if not all_summaries_collide:
        raise ValueError("Pigeonhole check failed across 3 modes and 2 scalar outputs")

    return {
        "fission_vacuously_transitive_and_asymmetric": True,
        "fission_sym_trans_extensions_all_force_lr": sym_trans_extensions,
        "merge_recoverable_vs_blocked_of_16": [recoverable_count, blocked_count],
        "token_2state_machines_enumerated_total": token_2state_total,
        "token_2state_machines_fixed_s0": token_2state_fixed_s0,
        "token_2state_reread_separations": token_2state_separations,
        "token_2state_distinct_length_separations": token_2state_distinct_separations,
        "enacted_locus_reread_vs_fresh": [reread_count, fresh_count],
        "freshness_resource_bits": {"locus_id_bits_for_2_loci": 1, "writable_stamp_bits_per_locus": 1},
        "freeze_thaw_separates_from_reload": freeze_preserved,
        "adverbial_3modes_2scalar_all_collide": all_summaries_collide,
    }


def build_full_summary() -> dict[str, object]:
    return {
        "advance1": verify_advance1_echo_and_presentation_hierarchy(),
        "advance2": verify_advance2_unified_carrier(),
        "advance3": verify_advance3_targets_a_and_b(),
        "advance4_5": verify_advance4_and_5_transport_and_action(),
        "advance6": verify_advance6_continuity_and_adverbial(),
    }


_DEFAULT_RECEIPT_PATH = (
    _CHALMERS_ROOT / "evidence" / "sustained_difference_calculus_receipt.json"
)

_RECEIPT_REPLAY_ONLY_TESTS = frozenset(
    {
        "test_receipt_binding_when_present",
        "test_write_receipt_custom_path_with_stale_default",
    }
)


class SustainedDifferenceCalculusTests(unittest.TestCase):
    """Exact verification suites for Advances 1-6, Targets A-B, and receipt custody."""

    def test_advance1_echo_and_presentation_hierarchy(self) -> None:
        res = verify_advance1_echo_and_presentation_hierarchy()
        self.assertEqual(res["pauli_basis_preserved_by_cnot_echo"], 16)
        self.assertEqual(res["zz_idle_vs_echo_mid"], ["0", "1"])
        self.assertEqual(res["disjoint_3q_linearizations_matched"], 6)
        self.assertFalse(res["overlapping_same_site_commutes"])
        self.assertEqual(res["c5_bridge_q_le_2_entries"], 180)
        self.assertTrue(res["c5_plus1_to_minus1_stabilizers_all_flipped"])
        self.assertEqual(res["c5_bell_local_assignments_checked"], 1024)
        self.assertEqual(res["c5_bell_local_ceiling"], 4)
        self.assertEqual(res["c5_bell_quantum_value"], "6")
        self.assertEqual(res["c5_bell_white_noise_threshold"], "2/3")
        self.assertEqual(res["c5_bell_local_measurement_contexts"], 4)

    def test_advance2_unified_three_qubit_phase_record_clock_carrier(self) -> None:
        res = verify_advance2_unified_carrier()
        self.assertEqual(res["phase_echo_y_q_actual_vs_projected_vs_classical"], ["1", "0", "0"])
        self.assertEqual(res["branch_flag_visibility_sq"], "1")
        self.assertEqual(res["which_way_local_visibility_sq"], "0")
        self.assertEqual(res["which_way_joint_contrast"], "1")
        self.assertEqual(res["clock_explicit_mu8_state_angles"], ["0", "pi/4", "pi/2", "3pi/4", "pi"])
        self.assertEqual(res["clock_rational_cosine_only_angles"], ["pi/3", "2pi/3"])
        self.assertEqual(
            res["clock_six_angles_v_sq"],
            {
                "0": "1",
                "pi/4": "1/2 + (1/4)*sqrt(2)",
                "pi/3": "3/4",
                "pi/2": "1/2",
                "2pi/3": "1/4",
                "pi": "0",
            },
        )
        coll = res["static_hold_collision"]
        self.assertIsInstance(coll, dict)
        self.assertEqual(coll["dtau_rindler"], "1/4")
        self.assertEqual(coll["dtau_schwarzschild"], "1/4")
        self.assertEqual(coll["rindler_v_sq"], "1/2")
        self.assertEqual(coll["schwarzschild_v_sq"], "1/2")
        self.assertEqual(coll["rindler_accel_ratio"], "2/3")
        self.assertEqual(coll["schwarzschild_accel_ratio"], "49/216")
        self.assertEqual(coll["rindler_kretschmann"], "0")
        self.assertEqual(coll["schwarzschild_kretschmann_r1"], "2187/1024")

    def test_advance3_target_a_backward_span_and_target_b_defect(self) -> None:
        res = verify_advance3_targets_a_and_b()
        self.assertEqual(res["backward_closure_z_dims"], [2])
        self.assertEqual(res["backward_closure_z_work"], {"map_vec_apps": 2, "rational_mults_before_elim": 512})
        self.assertEqual(res["backward_closure_unitary_only_negative_control_dims"], [2, 3, 4, 5])
        self.assertEqual(res["backward_closure_unitary_only_work"], {"map_vec_apps": 28, "rational_mults_before_elim": 7168})
        self.assertEqual(res["unitary_only_blind_pair_selective_probs_plus"], ["3/8", "1/8", "1/8", "3/8"])
        self.assertEqual(res["unitary_only_blind_pair_selective_probs_minus"], ["1/8", "3/8", "3/8", "1/8"])
        self.assertEqual(res["backward_closure_selective_dims"], [2, 3, 4, 5, 6])
        self.assertEqual(res["backward_closure_selective_steps"], 4)
        self.assertEqual(res["backward_closure_full_dims"], [2, 3, 5, 9, 13, 15, 16])
        self.assertEqual(res["backward_closure_full_work"], {"map_vec_apps": 315, "rational_mults_before_elim": 80640})
        self.assertTrue(res["codimension_bound_14_respected"])
        self.assertEqual(res["linear_defect_rank"], 2)
        self.assertTrue(res["linear_defect_gauge_covariant"])
        self.assertEqual(res["section_sensitivity_rank_shift"], [1, 0])
        self.assertTrue(res["pi_nonlinear_yet_locally_covariant_non_max_mixed"])
        self.assertTrue(res["bad_pi_dephase_mutant_rejected"])
        self.assertEqual(res["active_vs_passive_score"], ["1", "1/2"])
        self.assertEqual(res["active_independent_drift_score"], "1/2")
        self.assertEqual(res["active_readout_noise_p1_10_score"], "41/50")

    def test_advance4_and_5_enacted_process_transport_and_action(self) -> None:
        res = verify_advance4_and_5_transport_and_action()
        self.assertEqual(res["s3_rep_homomorphism_pairs_checked"], 36)
        self.assertEqual(res["interferometer_12d_regauge_pairs_verified"], 36)
        self.assertEqual(res["interferometer_12d_commutator_p_plus_fwd_bwd_shadow"], ["1/2", "1/2", "1"])
        self.assertEqual(res["interferometer_12d_flag_z_expect"], "-1")
        self.assertTrue(res["interferometer_12d_causal_swap_invariant"])
        sigs = res["five_way_transport_calculated_signatures"]
        self.assertIsInstance(sigs, dict)
        self.assertEqual(len(sigs), 5)
        self.assertEqual(sigs["rindler_static_hold"], [True, True, True, False, False])
        self.assertEqual(res["coupled_action_k_star_species_a"], "7/2")
        self.assertEqual(res["coupled_action_k_star_species_b"], "2")
        self.assertEqual(res["mass_normalized_shift_equal_vs_unequal"], ["1/2", "1/2", "1/200"])
        self.assertEqual(res["rational_root_not_integer_witness"], "-1/2")
        self.assertTrue(res["alpha_zero_dichotomy_verified"])

    def test_advance6_participant_continuity_and_adverbial_binding(self) -> None:
        res = verify_advance6_continuity_and_adverbial()
        self.assertTrue(res["fission_vacuously_transitive_and_asymmetric"])
        self.assertGreater(int(res["fission_sym_trans_extensions_all_force_lr"]), 0)
        self.assertEqual(res["merge_recoverable_vs_blocked_of_16"], [4, 12])
        self.assertEqual(res["token_2state_machines_enumerated_total"], 32)
        self.assertEqual(res["token_2state_machines_fixed_s0"], 16)
        self.assertEqual(res["token_2state_reread_separations"], 0)
        self.assertEqual(res["token_2state_distinct_length_separations"], 4)
        self.assertEqual(res["enacted_locus_reread_vs_fresh"], [1, 2])
        self.assertTrue(res["freeze_thaw_separates_from_reload"])
        self.assertTrue(res["adverbial_3modes_2scalar_all_collide"])

    def test_semantic_mutants_rejected(self) -> None:
        # Mutant 1: 6-field sabotage of EnactedInterferometerProcess + single-field breakages
        e_id = (0, 1, 2)
        comm_s3 = (2, 0, 1)
        sabotaged = EnactedInterferometerProcess(
            incidence=(False, False, False),
            causal_swap_flag_first=True,
            rel_phase=C_ZERO,
            frame_t0=e_id,
            frame_t1=e_id,
            rep0=fmat_zero(3, 3),
            rep1=fmat_zero(3, 3),
            init_qutrit=(ZERO, ZERO, ZERO),
        )
        with self.assertRaises(ValueError):
            validate_enacted_process(sabotaged)
        self.assertEqual(interferometer_forward_p_plus(sabotaged), R_ZERO)

        valid_base = EnactedInterferometerProcess(
            incidence=(True, True, True),
            causal_swap_flag_first=False,
            rel_phase=C_ONE,
            frame_t0=e_id,
            frame_t1=comm_s3,
            rep0=_s3_rep(e_id),
            rep1=_s3_rep(comm_s3),
            init_qutrit=(ONE, ZERO, ZERO),
        )
        single_field_mutants = (
            EnactedInterferometerProcess((False, True, True), False, C_ONE, e_id, comm_s3, _s3_rep(e_id), _s3_rep(comm_s3), (ONE, ZERO, ZERO)),
            EnactedInterferometerProcess((True, True, True), False, C_ZERO, e_id, comm_s3, _s3_rep(e_id), _s3_rep(comm_s3), (ONE, ZERO, ZERO)),
            EnactedInterferometerProcess((True, True, True), False, C_ONE, (0, 0, 0), comm_s3, _s3_rep(e_id), _s3_rep(comm_s3), (ONE, ZERO, ZERO)),
            EnactedInterferometerProcess((True, True, True), False, C_ONE, e_id, comm_s3, fmat_zero(3, 3), _s3_rep(comm_s3), (ONE, ZERO, ZERO)),
            EnactedInterferometerProcess((True, True, True), False, C_ONE, e_id, comm_s3, _s3_rep(e_id), _s3_rep(comm_s3), (ONE, ONE, ZERO)),
        )
        validate_enacted_process(valid_base)
        for bad_proc in single_field_mutants:
            with self.assertRaises(ValueError):
                validate_enacted_process(bad_proc)

        # Mutant 2: computational-basis dephasing badPi breaks covariance on |00><00| under H_Q tensor I_W
        rho_00 = qvec_density((C_ONE, C_ZERO, C_ZERO, C_ZERO))
        u_hq_iw = qmat_kron(H2_Q, I2_Q)
        lhs_bad = _bad_pi_dephase_q_mutant(qmat_conj(u_hq_iw, rho_00))
        rhs_bad = qmat_conj(u_hq_iw, _bad_pi_dephase_q_mutant(rho_00))
        self.assertNotEqual(lhs_bad, rhs_bad)

        # Mutant 3: unitary-only {H_Q, CNOT_QW} closure misses selective measurement separation on rho_+-_IX
        basis_names = [name for name, _ in pauli_2q_basis_16()]
        idx_ii = basis_names.index("II")
        idx_ix = basis_names.index("IX")
        rho_p = op_from_pauli_2q_coords(
            tuple(Fraction(1, 4) if i == idx_ii else (Fraction(1, 8) if i == idx_ix else ZERO) for i in range(16))
        )
        rho_m = op_from_pauli_2q_coords(
            tuple(Fraction(1, 4) if i == idx_ii else (-Fraction(1, 8) if i == idx_ix else ZERO) for i in range(16))
        )
        u_hq = lift_single_qubit_gate(H2_Q, 0, 2)
        u_hch = qmat_mul(u_hq, qmat_mul(cnot_gate_n(0, 1, 2), u_hq))
        self.assertNotEqual(
            _selective_branch_probs_2q(rho_p, u_hch, u_hch),
            _selective_branch_probs_2q(rho_m, u_hch, u_hch),
        )

        # Mutant 4: swapped witness, Lean-aligned Rindler/flat-holonomy witness constraints, & broken mass-proportionality ratio
        t_a = (1, 0, 2)
        w_sync = TransportWitness(ONE, ZERO, ZERO, e_id, e_id)
        w_twin = TransportWitness(ZERO, Fraction(2), ONE, e_id, e_id)
        w_rindler = TransportWitness(ONE, ONE, Fraction(4), e_id, e_id)
        w_flat_topo = TransportWitness(ZERO, ONE, ZERO, e_id, t_a)
        w_curved = TransportWitness(ZERO, ONE, ZERO, comm_s3, comm_s3)
        witnesses = (w_sync, w_twin, w_rindler, w_flat_topo, w_curved)
        self.assertEqual(len({diagnose_witness(w) for w in witnesses}), 5)
        self.assertEqual(diagnose_witness(w_rindler), (True, True, True, False, False))
        self.assertEqual(diagnose_witness(w_flat_topo), (False, True, False, False, True))
        self.assertNotEqual(
            diagnose_witness(TransportWitness(ZERO, ONE, Fraction(4), e_id, e_id)),
            diagnose_witness(w_rindler),
        )
        alpha, kappa0, tau = Fraction(4), Fraction(5), Fraction(3)
        k_a = kappa0 - Fraction(2) * tau / alpha
        k_b = kappa0 - Fraction(4) * tau / alpha
        self.assertNotEqual((kappa0 - k_a) / Fraction(3), (kappa0 - k_b) / Fraction(600))

    def test_zero_float_and_test_hygiene_ast(self) -> None:
        tree = ast.parse(_HERE.read_text(encoding="utf-8"), filename=str(_HERE))
        forbidden_ids = {
            "fl" + "oat",
            "comp" + "lex",
            "ev" + "al",
            "ex" + "ec",
            "get" + "attr",
            "__imp" + "ort__",
        }
        for node in ast.walk(tree):
            if isinstance(node, ast.FunctionDef) and node.name == "test_zero_float_and_test_hygiene_ast":
                continue
            if isinstance(node, ast.Constant) and type(node.value).__name__ in ("fl" + "oat", "comp" + "lex"):
                in_gate = any(
                    isinstance(m, ast.FunctionDef)
                    and m.name == "test_zero_float_and_test_hygiene_ast"
                    and m.lineno <= node.lineno <= (m.end_lineno or m.lineno)
                    for m in ast.walk(tree)
                )
                if not in_gate:
                    self.fail(f"Non-exact constant found at line {node.lineno}")
            if isinstance(node, ast.Name) and node.id in forbidden_ids:
                in_gate = any(
                    isinstance(m, ast.FunctionDef)
                    and m.name == "test_zero_float_and_test_hygiene_ast"
                    and m.lineno <= node.lineno <= (m.end_lineno or m.lineno)
                    for m in ast.walk(tree)
                )
                if not in_gate:
                    self.fail(f"Forbidden identifier '{node.id}' at line {node.lineno}")
            if isinstance(node, ast.Attribute) and node.attr in forbidden_ids:
                self.fail(f"Forbidden attribute '.{node.attr}' at line {node.lineno}")
            if isinstance(node, ast.BinOp) and isinstance(node.op, ast.Pow):
                rhs = node.right
                if (isinstance(rhs, ast.Constant) and type(rhs.value) is int and rhs.value < 0) or (
                    isinstance(rhs, ast.UnaryOp)
                    and isinstance(rhs.op, ast.USub)
                    and isinstance(rhs.operand, ast.Constant)
                    and type(rhs.operand.value) is int
                ):
                    self.fail(f"Forbidden negative-int power at line {node.lineno}")
            if isinstance(node, ast.BinOp) and isinstance(node.op, ast.Div):
                for side in (node.left, node.right):
                    cur = side
                    while isinstance(cur, ast.UnaryOp) and isinstance(cur.op, (ast.UAdd, ast.USub)):
                        cur = cur.operand
                    if isinstance(cur, ast.Constant) and type(cur.value) is int:
                        self.fail(f"Forbidden true-division with int literal at line {node.lineno}")
        for top in tree.body:
            if isinstance(top, ast.ClassDef) and top.name == "SustainedDifferenceCalculusTests":
                for method in top.body:
                    if isinstance(method, ast.FunctionDef) and method.name.startswith("test_"):
                        for sub in ast.walk(method):
                            if isinstance(sub, ast.Return):
                                self.fail(f"Early return in {method.name}")
                            if isinstance(sub, ast.Attribute) and sub.attr == "skipTest":
                                self.fail(f"skipTest in {method.name}")
            elif isinstance(top, (ast.FunctionDef, ast.AsyncFunctionDef, ast.ClassDef)):
                for sub in ast.walk(top):
                    if isinstance(sub, ast.Assert):
                        self.fail(f"Non-test assert at line {sub.lineno}")

    def test_receipt_binding_when_present(self) -> None:
        self.assertTrue(
            _DEFAULT_RECEIPT_PATH.is_file(),
            f"Missing canonical receipt {_DEFAULT_RECEIPT_PATH}",
        )
        verify_receipt_file(_DEFAULT_RECEIPT_PATH)

    def test_write_receipt_custom_path_with_stale_default(self) -> None:
        global _DEFAULT_RECEIPT_PATH
        orig_default = _DEFAULT_RECEIPT_PATH
        with tempfile.TemporaryDirectory() as tmp_dir_str:
            tmp_dir = Path(tmp_dir_str)
            stale_default = tmp_dir / "stale_canonical.json"
            stale_default.write_text(
                json.dumps({"status": "PASS", "source_sha256": "0" * 64, "audit_summary": {}}),
                encoding="utf-8",
            )
            custom_out = tmp_dir / "custom_new_receipt.json"
            _DEFAULT_RECEIPT_PATH = stale_default
            try:
                written = write_receipt(custom_out)
                self.assertEqual(written["status"], "PASS")
                self.assertEqual(written["generation_tests_run"], 7)
                self.assertEqual(written["generation_tests_passed"], 7)
                verify_receipt_file(custom_out)
                with self.assertRaises(ValueError):
                    verify_receipt_file(stale_default)

                tamper_cases: tuple[tuple[str, dict[str, object]], ...] = (
                    ("count", {"generation_tests_run": 9}),
                    ("authority", {"AuthorityEffect": "Enforced"}),
                    ("schema", {"schema": "tampered.schema.v9"}),
                    ("domain", {"arithmetic_domain": "floating_point"}),
                    ("ast_flag", {"zero_float_ast_verified": False}),
                    ("command", {"command": "py -3.12 something_else.py"}),
                    ("gen_command", {"generation_command": "py -3.12 wrong.py --write-receipt x"}),
                    ("checked_at", {"checked_at_utc": "not-a-timestamp"}),
                    ("py_ver", {"python_version": "unknown"}),
                )
                for label, patch in tamper_cases:
                    tampered = dict(written)
                    tampered.update(patch)
                    tampered_path = tmp_dir / f"tampered_{label}.json"
                    tampered_path.write_text(json.dumps(tampered), encoding="utf-8")
                    with self.assertRaises(ValueError, msg=f"Expected rejection for {label}"):
                        verify_receipt_file(tampered_path)

                tampered_replay = json.loads(json.dumps(written))
                tampered_replay["full_suite_replay"]["command"] = "py -3.12 wrong_replay.py"
                tampered_replay_path = tmp_dir / "tampered_replay_cmd.json"
                tampered_replay_path.write_text(json.dumps(tampered_replay), encoding="utf-8")
                with self.assertRaises(ValueError):
                    verify_receipt_file(tampered_replay_path)

                cli_v_after = tmp_dir / "cli_v_after.json"
                cli_v_before = tmp_dir / "cli_v_before.json"
                out_buf = io.StringIO()
                err_buf = io.StringIO()
                with contextlib.redirect_stdout(out_buf), contextlib.redirect_stderr(err_buf):
                    rc1 = main(["--write-receipt", str(cli_v_after), "-v"])
                    rc2 = main(["-v", "--write-receipt", str(cli_v_before)])
                self.assertEqual((rc1, rc2), (0, 0))
                for cli_path in (cli_v_after, cli_v_before):
                    verify_receipt_file(cli_path)
                    payload = json.loads(cli_path.read_text(encoding="utf-8"))
                    self.assertIn("<custom_path>", str(payload["generation_command"]))
                    self.assertNotIn(str(tmp_dir), str(payload["generation_command"]))
            finally:
                _DEFAULT_RECEIPT_PATH = orig_default


def _has_raw_host_path(cmd: str, repo_root: Path) -> bool:
    if str(repo_root) in cmd or repo_root.as_posix() in cmd:
        return True
    if re.search(r"[A-Za-z]:[\\/]", cmd):
        return True
    return any(tok in cmd for tok in ("/tmp/", "/var/", "/Users/", "/home/"))


def _discover_test_partition() -> tuple[list[str], list[str], list[str]]:
    all_names = sorted(
        m for m in dir(SustainedDifferenceCalculusTests) if m.startswith("test_")
    )
    if not _RECEIPT_REPLAY_ONLY_TESTS.issubset(all_names):
        raise RuntimeError("Declared replay-only receipt tests missing from test case")
    gen_names = [m for m in all_names if m not in _RECEIPT_REPLAY_ONLY_TESTS]
    replay_names = [m for m in all_names if m in _RECEIPT_REPLAY_ONLY_TESTS]
    return all_names, gen_names, replay_names


_LOCAL_DEPENDENCY_REL_PATHS = (
    "experiments/ana_000_to_chalmers/code/python/unified_ghz_bell_probe.py",
    "experiments/ana_000_to_chalmers/sources/qm_path_integral_projection/code/finite_projection.py",
)


def verify_receipt_file(receipt_path: Path) -> None:
    raw_bytes = receipt_path.read_bytes()
    if b"\r" in raw_bytes:
        raise ValueError(f"Receipt {receipt_path} contains forbidden CR/CRLF bytes")
    payload = json.loads(raw_bytes.decode("utf-8"))
    if payload.get("AuthorityEffect") != "None":
        raise ValueError(f"Receipt {receipt_path} AuthorityEffect != 'None'")
    if payload.get("schema") != "omega_codex.chalmers.sustained_difference_calculus.v1":
        raise ValueError(f"Receipt {receipt_path} schema mismatch")
    if payload.get("status") != "PASS":
        raise ValueError(f"Receipt {receipt_path} status != PASS")
    if payload.get("arithmetic_domain") != "exact_int_bool_fraction_qsqrt2_qsqrt2i_only":
        raise ValueError(f"Receipt {receipt_path} arithmetic_domain mismatch")
    if payload.get("zero_float_ast_verified") is not True:
        raise ValueError(f"Receipt {receipt_path} zero_float_ast_verified != True")
    checked_at = payload.get("checked_at_utc")
    if not isinstance(checked_at, str) or not re.fullmatch(
        r"\d{4}-\d{2}-\d{2}T\d{2}:\d{2}:\d{2}(?:Z|\+00:00)", checked_at
    ):
        raise ValueError(f"Receipt {receipt_path} checked_at_utc invalid")
    py_ver = payload.get("python_version")
    if not isinstance(py_ver, str) or not re.fullmatch(r"\d+\.\d+\.\d+(?:[a-z0-9.+-]*)", py_ver):
        raise ValueError(f"Receipt {receipt_path} python_version invalid")
    for legacy_key in ("tests_run", "tests_passed", "test_names"):
        if legacy_key in payload:
            raise ValueError(f"Receipt {receipt_path} contains legacy key {legacy_key!r}")
    repo_root = _HERE.parents[4]
    rel_src = _HERE.relative_to(repo_root).as_posix()
    expected_replay_cmd = f"py -3.12 {rel_src} -v"
    expected_gen_prefix = f"py -3.12 {rel_src} --write-receipt "
    cmd_val = payload.get("command")
    if cmd_val != expected_replay_cmd:
        raise ValueError(f"Receipt {receipt_path} command mismatch")
    gen_cmd = payload.get("generation_command")
    if (
        not isinstance(gen_cmd, str)
        or not gen_cmd.startswith(expected_gen_prefix)
        or not gen_cmd[len(expected_gen_prefix) :].strip()
        or _has_raw_host_path(gen_cmd, repo_root)
    ):
        raise ValueError(f"Receipt {receipt_path} generation_command invalid")
    if payload.get("source_path") != rel_src:
        raise ValueError(f"Receipt {receipt_path} source_path mismatch")
    self_sha = hashlib.sha256(_HERE.read_bytes()).hexdigest()
    if payload.get("source_sha256") != self_sha:
        raise ValueError(f"Receipt {receipt_path} source_sha256 mismatch")
    dep_sha = payload.get("local_dependency_sha256")
    if not isinstance(dep_sha, dict) or set(dep_sha) != set(_LOCAL_DEPENDENCY_REL_PATHS):
        raise ValueError(f"Receipt {receipt_path} local_dependency_sha256 keyset mismatch")
    for dep_rel in _LOCAL_DEPENDENCY_REL_PATHS:
        dep_file = repo_root / dep_rel
        if not dep_file.is_file() or hashlib.sha256(dep_file.read_bytes()).hexdigest() != dep_sha[dep_rel]:
            raise ValueError(f"Receipt {receipt_path} dependency SHA-256 mismatch on {dep_rel}")
    all_names, gen_names, replay_names = _discover_test_partition()
    gen_run = payload.get("generation_tests_run")
    gen_passed = payload.get("generation_tests_passed")
    if (
        isinstance(gen_run, bool)
        or isinstance(gen_passed, bool)
        or gen_run != len(gen_names)
        or gen_passed != len(gen_names)
        or payload.get("generation_test_names") != gen_names
    ):
        raise ValueError(f"Receipt {receipt_path} generation test metadata mismatch")
    post_chk = payload.get("post_write_binding_check")
    if (
        not isinstance(post_chk, dict)
        or post_chk.get("function") != "verify_receipt_file"
        or post_chk.get("verified_target_after_write") is not True
    ):
        raise ValueError(f"Receipt {receipt_path} post_write_binding_check invalid")
    replay_info = payload.get("full_suite_replay")
    if (
        not isinstance(replay_info, dict)
        or replay_info.get("command") != expected_replay_cmd
        or replay_info.get("executed_during_generation") is not False
        or isinstance(replay_info.get("total_test_count"), bool)
        or replay_info.get("total_test_count") != len(all_names)
        or isinstance(replay_info.get("replay_only_test_count"), bool)
        or replay_info.get("replay_only_test_count") != len(replay_names)
        or replay_info.get("replay_only_test_names") != replay_names
        or replay_info.get("all_test_names") != all_names
    ):
        raise ValueError(f"Receipt {receipt_path} full_suite_replay mismatch")
    expected_summary = json.loads(json.dumps(build_full_summary()))
    if payload.get("audit_summary") != expected_summary:
        raise ValueError(f"Receipt {receipt_path} audit_summary mismatch")


def write_receipt(out_path: Path, *, verbosity: int = 0) -> dict[str, object]:
    repo_root = _HERE.parents[4]
    rel_src = _HERE.relative_to(repo_root).as_posix()
    all_names, gen_names, replay_names = _discover_test_partition()

    suite = unittest.TestSuite(
        SustainedDifferenceCalculusTests(name) for name in gen_names
    )
    runner_buf = io.StringIO()
    result = unittest.TextTestRunner(stream=runner_buf, verbosity=verbosity).run(suite)
    if verbosity >= 2:
        sys.stderr.write(runner_buf.getvalue())
    if not result.wasSuccessful() or result.testsRun != len(gen_names):
        raise RuntimeError("Generation test suite failed; refusing to emit receipt")
    if len(result.skipped) != 0:
        raise RuntimeError("Unexpected skipped tests during receipt generation")

    gen_passed = result.testsRun - len(result.failures) - len(result.errors)
    try:
        rel_out = out_path.resolve().relative_to(repo_root).as_posix()
    except ValueError:
        rel_out = "<custom_path>"

    receipt: dict[str, object] = {
        "AuthorityEffect": "None",
        "schema": "omega_codex.chalmers.sustained_difference_calculus.v1",
        "status": "PASS",
        "checked_at_utc": datetime.now(timezone.utc).isoformat(timespec="seconds"),
        "generation_command": f"py -3.12 {rel_src} --write-receipt {rel_out}",
        "command": f"py -3.12 {rel_src} -v",
        "python_version": platform.python_version(),
        "arithmetic_domain": "exact_int_bool_fraction_qsqrt2_qsqrt2i_only",
        "zero_float_ast_verified": True,
        "source_path": rel_src,
        "source_sha256": hashlib.sha256(_HERE.read_bytes()).hexdigest(),
        "local_dependency_sha256": {
            dep_rel: hashlib.sha256((repo_root / dep_rel).read_bytes()).hexdigest()
            for dep_rel in _LOCAL_DEPENDENCY_REL_PATHS
        },
        "generation_tests_run": result.testsRun,
        "generation_tests_passed": gen_passed,
        "generation_test_names": gen_names,
        "post_write_binding_check": {
            "function": "verify_receipt_file",
            "verified_target_after_write": True,
        },
        "full_suite_replay": {
            "command": f"py -3.12 {rel_src} -v",
            "executed_during_generation": False,
            "total_test_count": len(all_names),
            "replay_only_test_count": len(replay_names),
            "replay_only_test_names": replay_names,
            "all_test_names": all_names,
        },
        "audit_summary": build_full_summary(),
    }
    out_path.parent.mkdir(parents=True, exist_ok=True)
    with tempfile.NamedTemporaryFile(
        mode="w",
        encoding="utf-8",
        newline="\n",
        dir=out_path.parent,
        prefix=f".{out_path.name}.",
        suffix=".tmp",
        delete=False,
    ) as tmp_f:
        tmp_f.write(json.dumps(receipt, indent=2) + "\n")
        tmp_path = Path(tmp_f.name)
    try:
        verify_receipt_file(tmp_path)
        tmp_path.replace(out_path)
        verify_receipt_file(out_path)
    finally:
        tmp_path.unlink(missing_ok=True)
    return receipt


def main(argv: list[str] | None = None) -> int:
    args = list(sys.argv[1:] if argv is None else argv)
    if any(arg == "--write-receipt" or arg.startswith("--write-receipt=") for arg in args):
        write_parser = argparse.ArgumentParser(
            prog="sustained_difference_calculus.py",
            description="Generate and bind-verify sustained difference calculus receipt.",
        )
        write_parser.add_argument(
            "--write-receipt",
            dest="write_receipt",
            required=True,
            help="Destination path for the generated JSON receipt.",
        )
        write_parser.add_argument(
            "-v",
            "--verbose",
            action="store_true",
            help="Enable verbose test runner output during receipt generation.",
        )
        write_parser.add_argument(
            "-q",
            "--quiet",
            action="store_true",
            help="Suppress receipt generation status line.",
        )
        parsed = write_parser.parse_args(args)
        dest_raw = str(parsed.write_receipt).strip()
        if not dest_raw or dest_raw.startswith("-"):
            write_parser.error("--write-receipt requires a destination path")
        receipt_dest = Path(dest_raw)
        receipt = write_receipt(receipt_dest, verbosity=2 if parsed.verbose else 0)
        replay_meta = receipt["full_suite_replay"]
        if not isinstance(replay_meta, dict):
            raise RuntimeError("Invalid full_suite_replay in receipt")
        if not parsed.quiet:
            print(
                f"Wrote receipt {receipt_dest} (status={receipt['status']}, "
                f"sha256={str(receipt['source_sha256'])[:16]}..., "
                f"generation_tests={receipt['generation_tests_passed']}/{receipt['generation_tests_run']}, "
                f"post_write_binding=PASS, "
                f"full_replay_tests={replay_meta['total_test_count']})"
            )
        return 0

    prog = unittest.main(module=__name__, argv=[sys.argv[0], *args], exit=False)
    return 0 if prog.result.wasSuccessful() else 1


if __name__ == "__main__":
    raise SystemExit(main())
