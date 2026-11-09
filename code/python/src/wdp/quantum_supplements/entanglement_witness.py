"""Peres-Horodecki PPT criterion, partial transpose, and exact entanglement witnesses.

AuthorityEffect: None; exact rational quantum mechanics.
"""

from __future__ import annotations

from dataclasses import dataclass
from fractions import Fraction
import math
from typing import Sequence

from ..core import (
    Accepted,
    GaussianRational,
    Outcome,
    RefusalCode,
    Refused,
    require_gaussian_matrix,
    require_int,
)
from .linalg_utils import (
    GMatrix,
    gmat_is_hermitian,
    gmat_is_psd,
    gmat_mul,
    gmat_trace,
    gmat_zeros,
)


@dataclass(frozen=True)
class EntanglementWitnessCertificate:
    """Certificate of bipartite entanglement via exact Peres-Horodecki witness."""
    rho: GMatrix
    rho_pt: GMatrix
    witness_w: GMatrix
    separable_bound: Fraction
    entangled_value: Fraction
    is_entangled: bool
    ppt_psd_witness: GMatrix = ()


def partial_transpose_b(
    rho: Sequence[Sequence[object]],
    da: int,
    db: int,
) -> GMatrix:
    """Compute exact partial transpose over subsystem B for d_A x d_B bipartite state."""
    mat = require_gaussian_matrix(rho, "rho")
    dim = da * db
    if len(mat) != dim or len(mat[0]) != dim:
        raise ValueError(f"Matrix dimension {len(mat)}x{len(mat[0])} must match da * db = {dim}")

    res = [[GaussianRational.from_parts(0, 0)] * dim for _ in range(dim)]
    for ia in range(da):
        for ib in range(db):
            r = ia * db + ib
            for ja in range(da):
                for jb in range(db):
                    c = ja * db + jb
                    # Transpose B indices: (ia, ib; ja, jb) -> (ia, jb; ja, ib)
                    target_r = ia * db + jb
                    target_c = ja * db + ib
                    res[target_r][target_c] = mat[r][c]

    return tuple(tuple(row) for row in res)


def _exact_rational_sqrt(f: Fraction) -> Fraction | None:
    """Compute exact rational square root if f is a non-negative rational square, else None."""
    if f < 0:
        return None
    num, den = f.numerator, f.denominator
    s_num = math.isqrt(num)
    s_den = math.isqrt(den)
    if s_num * s_num == num and s_den * s_den == den:
        return Fraction(s_num, s_den)
    return None


def construct_entanglement_witness(
    rho: Sequence[Sequence[object]],
    da: int = 2,
    db: int = 2,
) -> Outcome[EntanglementWitnessCertificate]:
    """Construct exact Peres-Horodecki entanglement witness for 2x2 Bell-type states."""
    try:
        r_mat = require_gaussian_matrix(rho, "rho")
        da_i = require_int(da, "da")
        db_i = require_int(db, "db")
    except (TypeError, ValueError) as err:
        return Refused(RefusalCode.INVALID_INPUT, str(err))

    dim = da_i * db_i
    if len(r_mat) != dim:
        return Refused(RefusalCode.INVALID_INPUT, f"Matrix dimension {len(r_mat)} does not match da*db = {dim}")

    if not gmat_is_hermitian(r_mat):
        return Refused(RefusalCode.INVALID_INPUT, "Density matrix must be Hermitian")

    rho_pt = partial_transpose_b(r_mat, da_i, db_i)
    zero = GaussianRational.from_parts(0, 0)

    # For standard 4x4 (2x2 subsystem) bipartite states:
    # Evaluate dual-block decomposition under partial transpose:
    # Block B on indices {0, 3} (carries coherences mapped from |01><10|)
    # Block A on indices {1, 2} (carries coherences mapped from |00><11|)
    if da_i == 2 and db_i == 2 and dim == 4:
        blocks = [
            (0, 3),  # Block B: e.g. |psi->, |psi+>, Werner states
            (1, 2),  # Block A: e.g. |phi+>, |phi->
        ]
        best_candidate = None

        for idx_i, idx_j in blocks:
            a = rho_pt[idx_i][idx_i].re
            d = rho_pt[idx_j][idx_j].re
            b = rho_pt[idx_i][idx_j]
            disc = (a - d) ** 2 + 4 * b.norm_sq()
            s = _exact_rational_sqrt(disc)
            if s is not None and s > 0:
                lam_plus = (a + d + s) / 2
                lam_minus = (a + d - s) / 2
                if lam_minus < 0:
                    if best_candidate is None or lam_minus < best_candidate[0]:
                        best_candidate = (lam_minus, lam_plus, s, idx_i, idx_j, a, d, b)

        if best_candidate is not None:
            lam_minus, lam_plus, s, idx_i, idx_j, a, d, b = best_candidate
            inv_s = Fraction(1, 1) / s
            p_mat = [[zero] * 4 for _ in range(4)]
            p_mat[idx_i][idx_i] = GaussianRational.from_parts((lam_plus - a) * inv_s, 0)
            p_mat[idx_j][idx_j] = GaussianRational.from_parts((lam_plus - d) * inv_s, 0)
            p_mat[idx_i][idx_j] = -b * GaussianRational.from_parts(inv_s, 0)
            p_mat[idx_j][idx_i] = -b.conj() * GaussianRational.from_parts(inv_s, 0)

            p_tuple = tuple(tuple(r) for r in p_mat)
            w = partial_transpose_b(p_tuple, 2, 2)
            val = gmat_trace(gmat_mul(w, r_mat)).re
            return Accepted(EntanglementWitnessCertificate(
                rho=r_mat,
                rho_pt=rho_pt,
                witness_w=w,
                separable_bound=Fraction(0, 1),
                entangled_value=val,
                is_entangled=(val < 0),
                ppt_psd_witness=p_tuple,
            ))

    return Accepted(EntanglementWitnessCertificate(
        rho=r_mat,
        rho_pt=rho_pt,
        witness_w=rho_pt,
        separable_bound=Fraction(0, 1),
        entangled_value=Fraction(0, 1),
        is_entangled=False,
        ppt_psd_witness=gmat_zeros(dim, dim),
    ))


def verify_entanglement_witness(
    rho: Sequence[Sequence[object]],
    W: Sequence[Sequence[object]] | EntanglementWitnessCertificate,
    da: int = 2,
    db: int = 2,
    ppt_psd_witness: Sequence[Sequence[object]] | None = None,
) -> Outcome[bool]:
    """Verify that W certifies entanglement of rho via a checkable PPT positivity certificate.

    Requires:
    1. rho is Hermitian positive semidefinite and W is Hermitian of dimension (da * db) x (da * db).
    2. Tr(W rho) < 0.
    3. Diagonal entries W_kk >= 0 on computational-basis product states.
    4. PPT positivity certificate: P >= 0 with W = P^{T_B} (where P = ppt_psd_witness if provided,
       otherwise reconstructed via the involution P = W^{T_B}), ensuring Tr(W sigma_sep) = Tr(P sigma_sep^{T_B}) >= 0
       for every separable state sigma_sep.
    """
    cert_p: Sequence[Sequence[object]] | None = ppt_psd_witness
    raw_w: Sequence[Sequence[object]]
    if isinstance(W, EntanglementWitnessCertificate):
        raw_w = W.witness_w
        if cert_p is None and W.ppt_psd_witness:
            cert_p = W.ppt_psd_witness
    else:
        raw_w = W

    try:
        r_mat = require_gaussian_matrix(rho, "rho")
        w_mat = require_gaussian_matrix(raw_w, "W")
        da_i = require_int(da, "da")
        db_i = require_int(db, "db")
        p_mat_explicit = (
            require_gaussian_matrix(cert_p, "ppt_psd_witness")
            if cert_p is not None
            else None
        )
    except (TypeError, ValueError) as err:
        return Refused(RefusalCode.INVALID_INPUT, str(err))

    dim = da_i * db_i
    if da_i <= 0 or db_i <= 0 or len(r_mat) != dim or len(r_mat[0]) != dim:
        return Refused(RefusalCode.INVALID_INPUT, f"State rho dimension must match da*db = {dim}")
    if len(w_mat) != dim or len(w_mat[0]) != dim:
        return Refused(RefusalCode.CERTIFICATE_MISMATCH, f"Witness W dimension must match da*db = {dim}")

    if not gmat_is_hermitian(w_mat):
        return Refused(RefusalCode.CERTIFICATE_MISMATCH, "Witness W must be Hermitian")
    if not gmat_is_psd(r_mat):
        return Refused(RefusalCode.CERTIFICATE_MISMATCH, "State rho must be Hermitian positive semidefinite")

    val = gmat_trace(gmat_mul(w_mat, r_mat)).re
    if val >= 0:
        return Refused(RefusalCode.CERTIFICATE_MISMATCH, f"Witness value Tr(W rho) = {val} is not strictly negative")

    # Test against basic computational basis product states |i>|j><i|<j|
    for ia in range(da_i):
        for ib in range(db_i):
            k = ia * db_i + ib
            diag_val = w_mat[k][k].re
            if diag_val < 0:
                return Refused(RefusalCode.CERTIFICATE_MISMATCH, f"Witness is negative on separable state |{ia}{ib}>: {diag_val}")

    # Verify checkable PPT positivity certificate: W = P^{T_B} with P >= 0
    try:
        p_mat = p_mat_explicit if p_mat_explicit is not None else partial_transpose_b(w_mat, da_i, db_i)
        reconstructed_w = partial_transpose_b(p_mat, da_i, db_i)
    except ValueError as err:
        return Refused(RefusalCode.CERTIFICATE_MISMATCH, str(err))

    if reconstructed_w != w_mat:
        return Refused(
            RefusalCode.CERTIFICATE_MISMATCH,
            "PPT certificate mismatch: partial_transpose_b(P) != W",
        )
    if not gmat_is_psd(p_mat):
        return Refused(
            RefusalCode.CERTIFICATE_MISMATCH,
            "Witness W does not admit a positive semidefinite PPT certificate P >= 0 with W = P^{T_B}; negative on separable state",
        )

    return Accepted(True)
