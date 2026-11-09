"""Finite state discrimination, Helstrom bound, and optimal POVM projectors.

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
    require_fraction,
    require_gaussian_matrix,
)
from .linalg_utils import (
    GMatrix,
    gmat_add,
    gmat_eye,
    gmat_is_density_matrix,
    gmat_is_hermitian,
    gmat_is_psd,
    gmat_mul,
    gmat_scale,
    gmat_sub,
    gmat_trace,
    gmat_zeros,
)


@dataclass(frozen=True)
class HelstromCertificate:
    """Exact Helstrom state discrimination certificate."""
    p: Fraction
    rho: GMatrix
    sigma: GMatrix
    delta: GMatrix
    pi_plus: GMatrix
    pi_minus: GMatrix
    p_succ: Fraction
    trace_distance: Fraction
    gap_zero_witness: bool


def _is_diagonal(mat: GMatrix) -> bool:
    n = len(mat)
    for i in range(n):
        for j in range(n):
            if i != j and (mat[i][j].re != 0 or mat[i][j].im != 0):
                return False
    return True


def _exact_rational_sqrt(f: Fraction) -> Fraction | None:
    if f < 0:
        return None
    num, den = f.numerator, f.denominator
    s_num = math.isqrt(num)
    s_den = math.isqrt(den)
    if s_num * s_num == num and s_den * s_den == den:
        return Fraction(s_num, s_den)
    return None


def _compute_trace_distance(r_mat: GMatrix, s_mat: GMatrix) -> Outcome[Fraction]:
    """Compute exact trace distance 1/2 ||rho - sigma||_1 directly from rho - sigma."""
    diff = gmat_sub(r_mat, s_mat)
    n = len(diff)
    if _is_diagonal(diff):
        tr_dist = sum((abs(diff[i][i].re) for i in range(n)), Fraction(0, 1)) / 2
        return Accepted(tr_dist)

    if n == 2:
        a_df = diff[0][0].re
        d_df = diff[1][1].re
        b_df = diff[0][1].re
        c_df = -diff[0][1].im
        tr_df = a_df + d_df
        det_df = a_df * d_df - (b_df * b_df + c_df * c_df)
        disc_df = tr_df * tr_df - 4 * det_df
        s_disc_df = _exact_rational_sqrt(disc_df)
        if s_disc_df is None:
            return Refused(
                RefusalCode.UNBOUNDED,
                f"Trace-distance discriminant {disc_df} is not a rational square",
            )
        mu_plus = (tr_df + s_disc_df) / 2
        mu_minus = (tr_df - s_disc_df) / 2
        return Accepted((abs(mu_plus) + abs(mu_minus)) / 2)

    return Refused(
        RefusalCode.UNBOUNDED,
        f"Higher dimension non-diagonal trace distance requires rational eigensystem solver (dim={n})",
    )


def compute_helstrom_bound(
    rho: Sequence[Sequence[object]],
    sigma: Sequence[Sequence[object]],
    p: object = Fraction(1, 2),
) -> Outcome[HelstromCertificate]:
    """Compute exact Helstrom bound and distinguishing projectors for rho and sigma."""
    try:
        p_frac = require_fraction(p, "prior p")
        if p_frac < 0 or p_frac > 1:
            return Refused(RefusalCode.INVALID_INPUT, f"Prior p must be in [0, 1], got {p_frac}")

        r_mat = require_gaussian_matrix(rho, "rho")
        s_mat = require_gaussian_matrix(sigma, "sigma")
    except (TypeError, ValueError) as err:
        return Refused(RefusalCode.INVALID_INPUT, str(err))

    if len(r_mat) != len(s_mat) or len(r_mat) == 0 or len(r_mat) != len(r_mat[0]):
        return Refused(RefusalCode.INVALID_INPUT, "State matrices must be square of identical dimension")

    n = len(r_mat)
    if not gmat_is_hermitian(r_mat) or not gmat_is_hermitian(s_mat):
        return Refused(RefusalCode.INVALID_INPUT, "Density matrices must be Hermitian")
    if not gmat_is_density_matrix(r_mat) or not gmat_is_density_matrix(s_mat):
        return Refused(
            RefusalCode.INVALID_INPUT,
            "Density matrices must be positive semidefinite with unit trace",
        )

    tr_dist_out = _compute_trace_distance(r_mat, s_mat)
    if not tr_dist_out.is_ok:
        return tr_dist_out  # type: ignore[return-value]
    tr_dist = tr_dist_out.value

    # Delta = p * rho - (1 - p) * sigma
    one_minus_p = Fraction(1, 1) - p_frac
    delta = gmat_sub(gmat_scale(p_frac, r_mat), gmat_scale(one_minus_p, s_mat))

    eye = gmat_eye(n)

    # Diagonal case for arbitrary n
    if _is_diagonal(delta):
        pi_p_rows = []
        pi_m_rows = []
        one_g = GaussianRational.from_parts(1, 0)
        zero_g = GaussianRational.from_parts(0, 0)
        norm1 = Fraction(0, 1)
        for i in range(n):
            diag_val = delta[i][i].re
            norm1 += abs(diag_val)
            row_p = [zero_g] * n
            row_m = [zero_g] * n
            if diag_val > 0:
                row_p[i] = one_g
            else:
                row_m[i] = one_g
            pi_p_rows.append(tuple(row_p))
            pi_m_rows.append(tuple(row_m))
        pi_plus = tuple(pi_p_rows)
        pi_minus = tuple(pi_m_rows)

        # P_succ = p tr(pi_plus rho) + (1-p) tr(pi_minus sigma)
        p_succ = (Fraction(1, 1) + norm1) / 2
        cert = HelstromCertificate(
            p=p_frac,
            rho=r_mat,
            sigma=s_mat,
            delta=delta,
            pi_plus=pi_plus,
            pi_minus=pi_minus,
            p_succ=p_succ,
            trace_distance=tr_dist,
            gap_zero_witness=True,
        )
        return Accepted(cert)

    # 2x2 general Hermitian case
    if n == 2:
        a = delta[0][0].re
        d = delta[1][1].re
        b = delta[0][1].re
        c = -delta[0][1].im  # delta[0][1] = b - i c

        tr_d = a + d
        det_d = a * d - (b * b + c * c)
        disc = tr_d * tr_d - 4 * det_d
        s_disc = _exact_rational_sqrt(disc)
        if s_disc is None:
            return Refused(RefusalCode.UNBOUNDED, f"Characteristic polynomial discriminant {disc} is not a rational square")

        lam_plus = (tr_d + s_disc) / 2
        lam_minus = (tr_d - s_disc) / 2

        norm1 = abs(lam_plus) + abs(lam_minus)
        p_succ = (Fraction(1, 1) + norm1) / 2

        if s_disc == 0:
            if lam_plus > 0:
                pi_plus = eye
                pi_minus = gmat_zeros(2, 2)
            else:
                pi_plus = gmat_zeros(2, 2)
                pi_minus = eye
        else:
            if lam_plus > 0 and lam_minus < 0:
                # pi_plus = (delta - lam_minus * I) / (lam_plus - lam_minus)
                denom = lam_plus - lam_minus
                shift = gmat_sub(delta, gmat_scale(lam_minus, eye))
                pi_plus = gmat_scale(Fraction(1, 1) / denom, shift)
                pi_minus = gmat_sub(eye, pi_plus)
            elif lam_plus <= 0:
                pi_plus = gmat_zeros(2, 2)
                pi_minus = eye
            else:
                pi_plus = eye
                pi_minus = gmat_zeros(2, 2)

        cert = HelstromCertificate(
            p=p_frac,
            rho=r_mat,
            sigma=s_mat,
            delta=delta,
            pi_plus=pi_plus,
            pi_minus=pi_minus,
            p_succ=p_succ,
            trace_distance=tr_dist,
            gap_zero_witness=True,
        )
        return Accepted(cert)

    return Refused(RefusalCode.UNBOUNDED, f"Higher dimension non-diagonal state discrimination requires rational eigensystem solver (dim={n})")


def verify_helstrom_certificate(cert: HelstromCertificate) -> Outcome[bool]:
    """Verify state validity, measurement feasibility, spectral optimality, and zero-gap primal-dual agreement."""
    if not isinstance(cert, HelstromCertificate):
        return Refused(RefusalCode.INVALID_INPUT, "Expected HelstromCertificate instance")

    try:
        p_frac = require_fraction(cert.p, "cert.p")
        p_succ = require_fraction(cert.p_succ, "cert.p_succ")
        tr_dist = require_fraction(cert.trace_distance, "cert.trace_distance")
        r_mat = require_gaussian_matrix(cert.rho, "cert.rho")
        s_mat = require_gaussian_matrix(cert.sigma, "cert.sigma")
        d_mat = require_gaussian_matrix(cert.delta, "cert.delta")
        pi_plus = require_gaussian_matrix(cert.pi_plus, "cert.pi_plus")
        pi_minus = require_gaussian_matrix(cert.pi_minus, "cert.pi_minus")
    except (TypeError, ValueError) as err:
        return Refused(RefusalCode.INVALID_INPUT, str(err))

    if p_frac < 0 or p_frac > 1:
        return Refused(RefusalCode.CERTIFICATE_MISMATCH, f"Prior p must lie in [0, 1], got {p_frac}")

    n = len(r_mat)
    if n == 0 or any(len(m) != n or len(m[0]) != n for m in (r_mat, s_mat, d_mat, pi_plus, pi_minus)):
        return Refused(RefusalCode.CERTIFICATE_MISMATCH, "Certificate matrices must be square of identical dimension")

    if not isinstance(cert.gap_zero_witness, bool) or not cert.gap_zero_witness:
        return Refused(RefusalCode.CERTIFICATE_MISMATCH, "Helstrom certificate requires gap_zero_witness=True")

    # 1. Validate states rho and sigma (Hermitian, PSD, unit trace)
    if not gmat_is_density_matrix(r_mat) or not gmat_is_density_matrix(s_mat):
        return Refused(
            RefusalCode.CERTIFICATE_MISMATCH,
            "States rho and sigma must be valid density matrices (Hermitian, PSD, trace 1)",
        )

    eye = gmat_eye(n)

    # 2. Measurement completeness: Pi_+ + Pi_- == I
    sum_pi = gmat_add(pi_plus, pi_minus)
    if sum_pi != eye:
        return Refused(RefusalCode.CERTIFICATE_MISMATCH, "Pi_+ + Pi_- != I")

    # 3. Measurement Hermiticity and positivity (0 <= Pi_+ <= I, 0 <= Pi_- <= I)
    if not gmat_is_hermitian(pi_plus) or not gmat_is_hermitian(pi_minus):
        return Refused(RefusalCode.CERTIFICATE_MISMATCH, "Projectors must be Hermitian")
    if not gmat_is_psd(pi_plus) or not gmat_is_psd(pi_minus):
        return Refused(
            RefusalCode.CERTIFICATE_MISMATCH,
            "Measurement operators Pi_+ and Pi_- must be positive semidefinite",
        )

    # 4. Reconstruct Helstrom operator Delta = p * rho - (1 - p) * sigma
    one_minus_p = Fraction(1, 1) - p_frac
    expected_delta = gmat_sub(gmat_scale(p_frac, r_mat), gmat_scale(one_minus_p, s_mat))
    if d_mat != expected_delta:
        return Refused(
            RefusalCode.CERTIFICATE_MISMATCH,
            "Certificate delta does not match reconstructed p * rho - (1 - p) * sigma",
        )

    # 5. Success probability primal computation
    term1 = gmat_trace(gmat_mul(pi_plus, r_mat)).re * p_frac
    term2 = gmat_trace(gmat_mul(pi_minus, s_mat)).re * one_minus_p
    p_primal = term1 + term2
    if p_primal != p_succ:
        return Refused(
            RefusalCode.CERTIFICATE_MISMATCH,
            f"Primal value {p_primal} does not match cert.p_succ {p_succ}",
        )

    # 6. Spectral / primal-dual optimality check:
    # Pi_+ and Pi_- must commute with Delta and decompose Delta into positive and negative parts:
    #   Pi_+ * Delta >= 0  and  -Pi_- * Delta >= 0
    pi_p_delta = gmat_mul(pi_plus, expected_delta)
    delta_pi_p = gmat_mul(expected_delta, pi_plus)
    if pi_p_delta != delta_pi_p:
        return Refused(
            RefusalCode.CERTIFICATE_MISMATCH,
            "Measurement operator Pi_+ does not commute with Helstrom operator Delta",
        )
    neg_pi_m_delta = gmat_scale(Fraction(-1, 1), gmat_mul(pi_minus, expected_delta))
    if not gmat_is_psd(pi_p_delta) or not gmat_is_psd(neg_pi_m_delta):
        return Refused(
            RefusalCode.CERTIFICATE_MISMATCH,
            "Measurement operators do not satisfy spectral optimality (Pi_+ Delta >= 0 and -Pi_- Delta >= 0)",
        )

    # 7. Verify trace distance and optimal Helstrom bound value
    tr_out = _compute_trace_distance(r_mat, s_mat)
    if not tr_out.is_ok:
        return Refused(RefusalCode.CERTIFICATE_MISMATCH, tr_out.message)
    if tr_dist != tr_out.value:
        return Refused(
            RefusalCode.CERTIFICATE_MISMATCH,
            f"Trace distance {tr_dist} does not match exact 1/2 ||rho - sigma||_1 = {tr_out.value}",
        )

    opt_out = compute_helstrom_bound(r_mat, s_mat, p_frac)
    if not opt_out.is_ok:
        return Refused(RefusalCode.CERTIFICATE_MISMATCH, opt_out.message)
    if p_succ != opt_out.value.p_succ:
        return Refused(
            RefusalCode.CERTIFICATE_MISMATCH,
            f"Suboptimal success probability {p_succ} != optimal Helstrom bound {opt_out.value.p_succ}",
        )

    return Accepted(True)
