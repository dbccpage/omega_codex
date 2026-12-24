"""Ponzano-Regge semiclassical asymptotics and L1 phase envelope bounds.

AuthorityEffect: None.
"""

from __future__ import annotations

import math
from dataclasses import dataclass
from fractions import Fraction
from typing import Any, Dict, Optional, Sequence, Tuple, Union

from gr_l1.domain.geometry.simplex import (
    compute_simplex_dihedral_angles,
    regular_simplex_dihedral_angle,
)
from gr_l1.domain.regge.ponzano_regge_6j import wigner_6j_exact, wigner_6j_float

_TETRA_EDGES: tuple[tuple[int, int], ...] = (
    (0, 1),
    (0, 2),
    (0, 3),
    (1, 2),
    (1, 3),
    (2, 3),
)

# Edge assignment matching Racah 6j triads (j1,j2,j3), (j1,j5,j6), (j4,j2,j6), (j4,j5,j3):
# opposite pairs are (j1,j4)=((0,1),(2,3)), (j2,j5)=((1,2),(0,3)), (j3,j6)=((0,2),(1,3)).
_WIGNER_6J_TETRA_EDGES: tuple[tuple[int, int], ...] = (
    (0, 1),
    (1, 2),
    (0, 2),
    (2, 3),
    (0, 3),
    (1, 3),
)

_FACE_TRIPLES: tuple[tuple[tuple[int, int], tuple[int, int], tuple[int, int]], ...] = (
    ((0, 1), (0, 2), (1, 2)),
    ((0, 1), (0, 3), (1, 3)),
    ((0, 2), (0, 3), (2, 3)),
    ((1, 2), (1, 3), (2, 3)),
)

type RationalPoly = tuple[Fraction, ...]


@dataclass(frozen=True)
class PonzanoReggeAsymptotics:
    """Asymptotic evaluation data for a tetrahedron 6j symbol."""

    spins: Tuple[int, int, int, int, int, int]
    exact_6j: Union[Fraction, float, str]
    semiclassical_phase: float
    l1_spin_norm: int
    l1_phase_envelope: float
    tetrahedron_volume: float
    authority_effect: str = "None"

    def __eq__(self, other: object) -> bool:
        if type(self) is not type(other) or not isinstance(other, PonzanoReggeAsymptotics):
            return False
        return (
            self.spins,
            self.exact_6j,
            self.semiclassical_phase,
            self.l1_spin_norm,
            self.l1_phase_envelope,
            self.tetrahedron_volume,
            self.authority_effect,
        ) == (
            other.spins,
            other.exact_6j,
            other.semiclassical_phase,
            other.l1_spin_norm,
            other.l1_phase_envelope,
            other.tetrahedron_volume,
            other.authority_effect,
        )


def evaluate_semiclassical_regge_phase(
    spins: Sequence[int | float],
    dihedral_angles: Optional[Sequence[float]] = None,
    require_geometric_angles: bool = False,
) -> float:
    """Evaluate discrete Regge action phase S_Regge = sum_{e=1}^6 (j_e + 1/2) * theta_e."""
    spin_vals = _validate_real_seq(spins, "spins", expected_len=6, allow_negative=True)

    if dihedral_angles is None:
        if require_geometric_angles and len(set(spin_vals)) > 1:
            raise ValueError(
                "Non-regular spins require explicit geometric dihedral angles "
                "when require_geometric_angles=True."
            )
        theta = regular_simplex_dihedral_angle(3)
        angles = [theta] * 6
    else:
        angles = _validate_real_seq(
            dihedral_angles, "dihedral_angles", expected_len=6, allow_negative=True
        )

    phase = sum((j + 0.5) * th for j, th in zip(spin_vals, angles, strict=True))
    return float(phase)


def compute_l1_phase_envelope(
    spins: Sequence[int | float],
    max_dihedral_angle: Optional[float] = None,
    include_shift: bool = True,
) -> float:
    """Compute upper bound on Regge phase via L1 norm."""
    spin_vals = _validate_real_seq(spins, "spins", expected_len=None, allow_negative=True)
    if max_dihedral_angle is None:
        max_angle = regular_simplex_dihedral_angle(3)
    else:
        if (
            isinstance(max_dihedral_angle, bool)
            or not isinstance(max_dihedral_angle, (int, float))
            or not math.isfinite(float(max_dihedral_angle))
        ):
            raise ValueError("max_dihedral_angle must be a finite real number (not bool)")
        max_angle = float(max_dihedral_angle)
    if include_shift:
        l1_norm = sum(abs(j + 0.5) for j in spin_vals)
    else:
        l1_norm = sum(abs(j) for j in spin_vals)
    return float(l1_norm * max_angle)


def _validate_real_seq(
    values: Sequence[float] | Sequence[int],
    name: str,
    *,
    expected_len: int | None = 6,
    allow_negative: bool = True,
) -> list[float]:
    if expected_len is not None and len(values) != expected_len:
        raise ValueError(f"{name} must have {expected_len} entries, got {len(values)}")
    out: list[float] = []
    for idx, val in enumerate(values):
        if isinstance(val, bool) or not isinstance(val, (int, float)):
            raise ValueError(f"{name}[{idx}] must be a real number (not bool)")
        fval = float(val)
        if not math.isfinite(fval):
            raise ValueError(f"{name}[{idx}] must be finite")
        if not allow_negative and fval < 0.0:
            raise ValueError(f"{name}[{idx}] must be non-negative")
        out.append(fval)
    return out


def _validate_positive_real_seq(
    values: Sequence[int | float],
    name: str,
    *,
    expected_len: int = 6,
    allow_zero: bool = False,
) -> list[float]:
    out = _validate_real_seq(values, name, expected_len=expected_len, allow_negative=False)
    if not allow_zero:
        for idx, fval in enumerate(out):
            if fval <= 0.0:
                raise ValueError(f"{name}[{idx}] must be strictly positive")
    return out


def _edge_length_map(
    lengths: Sequence[Fraction],
    edges: tuple[tuple[int, int], ...],
) -> dict[tuple[int, int], Fraction]:
    return {(min(u, v), max(u, v)): val for (u, v), val in zip(edges, lengths, strict=True)}


def _validate_euclidean_faces(edge_len: dict[tuple[int, int], Fraction]) -> None:
    for e1, e2, e3 in _FACE_TRIPLES:
        a, b, c = edge_len[e1], edge_len[e2], edge_len[e3]
        if a + b <= c or a + c <= b or b + c <= a:
            raise ValueError(
                f"Tetrahedron face {e1}, {e2}, {e3} violates strict triangle inequality: "
                f"({float(a):.6g}, {float(b):.6g}, {float(c):.6g})"
            )


def _gram_matrix_3x3(edge_len: dict[tuple[int, int], Fraction]) -> tuple[tuple[Fraction, ...], ...]:
    half = Fraction(1, 2)
    rows: list[tuple[Fraction, ...]] = []
    for a in (1, 2, 3):
        sa = edge_len[(0, a)] ** 2
        row: list[Fraction] = []
        for b in (1, 2, 3):
            sb = edge_len[(0, b)] ** 2
            sab = Fraction(0) if a == b else edge_len[(min(a, b), max(a, b))] ** 2
            row.append((sa + sb - sab) * half)
        rows.append(tuple(row))
    return tuple(rows)


def _gram_det3(g: tuple[tuple[Fraction, ...], ...]) -> Fraction:
    return (
        g[0][0] * (g[1][1] * g[2][2] - g[1][2] * g[2][1])
        - g[0][1] * (g[1][0] * g[2][2] - g[1][2] * g[2][0])
        + g[0][2] * (g[1][0] * g[2][1] - g[1][1] * g[2][0])
    )


def _poly_trim(coeffs: Sequence[Fraction]) -> RationalPoly:
    end = len(coeffs)
    while end > 0 and coeffs[end - 1] == 0:
        end -= 1
    return tuple(coeffs[:end])


def _poly_eval(poly: RationalPoly, x: Fraction) -> Fraction:
    acc = Fraction(0)
    for coeff in reversed(poly):
        acc = acc * x + coeff
    return acc


def _poly_sub(a: RationalPoly, b: RationalPoly) -> RationalPoly:
    n = max(len(a), len(b))
    out = [
        (a[i] if i < len(a) else Fraction(0)) - (b[i] if i < len(b) else Fraction(0))
        for i in range(n)
    ]
    return _poly_trim(out)


def _poly_mul(a: RationalPoly, b: RationalPoly) -> RationalPoly:
    if not a or not b:
        return ()
    out = [Fraction(0)] * (len(a) + len(b) - 1)
    for i, ca in enumerate(a):
        for j, cb in enumerate(b):
            out[i + j] += ca * cb
    return _poly_trim(out)


def _poly_divmod(a: RationalPoly, b: RationalPoly) -> tuple[RationalPoly, RationalPoly]:
    rem = list(a)
    deg_b = len(b) - 1
    lead_b = b[deg_b]
    if len(rem) - 1 < deg_b:
        return (), _poly_trim(rem)
    quot = [Fraction(0)] * (len(rem) - deg_b)
    while len(rem) - 1 >= deg_b and any(rem):
        deg_r = len(rem) - 1
        shift = deg_r - deg_b
        factor = rem[deg_r] / lead_b
        quot[shift] += factor
        for j in range(deg_b + 1):
            rem[shift + j] -= factor * b[j]
        rem = list(_poly_trim(rem))
    return _poly_trim(quot), tuple(rem)


def _poly_deriv(poly: RationalPoly) -> RationalPoly:
    return _poly_trim([Fraction(i) * poly[i] for i in range(1, len(poly))])


def _poly_gcd(a: RationalPoly, b: RationalPoly) -> RationalPoly:
    while b:
        _, r = _poly_divmod(a, b)
        a, b = b, r
    if not a:
        return ()
    lead = a[-1]
    return tuple(c / lead for c in a)


def _count_sign_changes(vals: Sequence[Fraction]) -> int:
    nonzero = [1 if v > 0 else -1 for v in vals if v != 0]
    return sum(1 for i in range(len(nonzero) - 1) if nonzero[i] != nonzero[i + 1])


def _sturm_roots_in_open_unit_interval(poly: RationalPoly) -> int:
    """Exact count of distinct real roots of poly in (0, 1) when poly(0) != 0 and poly(1) != 0."""
    if len(poly) <= 1:
        return 0
    g = _poly_gcd(poly, _poly_deriv(poly))
    sf, _ = _poly_divmod(poly, g)
    if len(sf) <= 1:
        return 0
    seq: list[RationalPoly] = [sf, _poly_deriv(sf)]
    while len(seq[-1]) > 1:
        _, r = _poly_divmod(seq[-2], seq[-1])
        if not r:
            break
        seq.append(tuple(-c for c in r))
    v0 = _count_sign_changes([_poly_eval(p, Fraction(0)) for p in seq])
    v1 = _count_sign_changes([_poly_eval(p, Fraction(1)) for p in seq])
    return v0 - v1


def _segment_gram_det_poly(
    l1_map: dict[tuple[int, int], Fraction],
    l2_map: dict[tuple[int, int], Fraction],
) -> RationalPoly:
    half = Fraction(1, 2)
    sq_polys: dict[tuple[int, int], RationalPoly] = {}
    for edge in _TETRA_EDGES:
        a = l1_map[edge]
        b = l2_map[edge]
        lin = _poly_trim((a, b - a))
        sq_polys[edge] = _poly_mul(lin, lin)

    def g_entry(i: int, j: int) -> RationalPoly:
        si = sq_polys[(0, i)]
        sj = sq_polys[(0, j)]
        sij: RationalPoly = () if i == j else sq_polys[(min(i, j), max(i, j))]
        n = max(len(si), len(sj), len(sij))
        return _poly_trim(
            [
                (
                    (si[k] if k < len(si) else Fraction(0))
                    + (sj[k] if k < len(sj) else Fraction(0))
                    - (sij[k] if k < len(sij) else Fraction(0))
                )
                * half
                for k in range(n)
            ]
        )

    g = [[g_entry(a, b) for b in (1, 2, 3)] for a in (1, 2, 3)]
    term0 = _poly_mul(g[0][0], _poly_sub(_poly_mul(g[1][1], g[2][2]), _poly_mul(g[1][2], g[2][1])))
    term1 = _poly_mul(g[0][1], _poly_sub(_poly_mul(g[1][0], g[2][2]), _poly_mul(g[1][2], g[2][0])))
    term2 = _poly_mul(g[0][2], _poly_sub(_poly_mul(g[1][0], g[2][1]), _poly_mul(g[1][1], g[2][0])))
    return _poly_sub(_poly_add(term0, term2), term1)


def _poly_add(a: RationalPoly, b: RationalPoly) -> RationalPoly:
    n = max(len(a), len(b))
    out = [
        (a[i] if i < len(a) else Fraction(0)) + (b[i] if i < len(b) else Fraction(0))
        for i in range(n)
    ]
    return _poly_trim(out)


def _validate_positive_volume_cone(
    lengths: Sequence[int | float],
    *,
    edges: tuple[tuple[int, int], ...] = _TETRA_EDGES,
    vol_tol: float = 1e-12,
) -> float:
    """Verify 6 tetrahedron edge lengths realize a nondegenerate Euclidean tetrahedron."""
    vals = _validate_positive_real_seq(lengths, "lengths", expected_len=6, allow_zero=False)
    lengths_q = [Fraction(v) for v in vals]
    edge_len = _edge_length_map(lengths_q, edges)
    _validate_euclidean_faces(edge_len)
    g = _gram_matrix_3x3(edge_len)
    m1 = g[0][0]
    m2 = g[0][0] * g[1][1] - g[0][1] ** 2
    m3 = _gram_det3(g)
    min_det = Fraction(36) * Fraction(vol_tol)
    if m1 <= 0 or m2 <= 0 or m3 <= min_det:
        raise ValueError(
            "Tetrahedron is degenerate or fails Euclidean Gram positivity "
            f"(M1={float(m1):.6e}, M2={float(m2):.6e}, V^2={float(m3 / 36):.6e})"
        )
    return float(math.sqrt(float(m3) / 36.0))


def evaluate_ponzano_regge_asymptotic(
    spins: Sequence[int | float],
    *,
    vol_tol: float = 1e-12,
) -> Dict[str, Any]:
    """Evaluate cos(S_R + pi/4) / sqrt(12 * pi * V) using Roberts exterior dihedral angles."""
    spin_vals = _validate_positive_real_seq(spins, "spins", expected_len=6, allow_zero=True)
    lengths = [j + 0.5 for j in spin_vals]
    volume = _validate_positive_volume_cone(
        lengths, edges=_WIGNER_6J_TETRA_EDGES, vol_tol=vol_tol
    )
    edge_dict = dict(zip(_WIGNER_6J_TETRA_EDGES, lengths, strict=True))
    interior_dict = compute_simplex_dihedral_angles((0, 1, 2, 3), edge_dict, dim=3)
    interior_angles = [interior_dict[e] for e in _WIGNER_6J_TETRA_EDGES]
    exterior_angles = [math.pi - th for th in interior_angles]

    s_regge_exterior = sum(
        length * psi for length, psi in zip(lengths, exterior_angles, strict=True)
    )
    s_regge_interior = sum(
        length * th for length, th in zip(lengths, interior_angles, strict=True)
    )
    amplitude = 1.0 / math.sqrt(12.0 * math.pi * volume)
    asymp_exterior = amplitude * math.cos(s_regge_exterior + math.pi / 4.0)
    asymp_interior = amplitude * math.cos(s_regge_interior + math.pi / 4.0)
    exact_6j = wigner_6j_float(*spin_vals)

    denom = abs(exact_6j) if abs(exact_6j) > 1e-15 else 1.0
    return {
        "spins": tuple(spin_vals),
        "edge_lengths": tuple(lengths),
        "volume": volume,
        "interior_dihedral_angles": tuple(interior_angles),
        "exterior_dihedral_angles": tuple(exterior_angles),
        "regge_action_exterior": s_regge_exterior,
        "regge_action_interior": s_regge_interior,
        "amplitude": amplitude,
        "exact_6j": exact_6j,
        "exterior_asymptotic": asymp_exterior,
        "interior_asymptotic": asymp_interior,
        "exterior_abs_error": abs(exact_6j - asymp_exterior),
        "exterior_plus_pi4_error": abs(exact_6j - asymp_exterior) / denom,
        "interior_plus_pi4_error": abs(exact_6j - asymp_interior) / denom,
        "authority_effect": "None",
    }


def evaluate_roberts_exterior_convention(
    spins_list: Sequence[int] = (10, 20, 40, 80),
) -> Dict[str, Any]:
    """Compare Roberts exterior vs interior dihedral convention across equilateral spins."""
    examples: list[dict[str, Any]] = []
    for j in spins_list:
        if isinstance(j, bool) or not isinstance(j, int) or j < 1:
            raise ValueError("spins_list entries must be positive integers (not bool)")
        row = evaluate_ponzano_regge_asymptotic([j] * 6)
        examples.append(
            {
                "j": j,
                "exact_6j": row["exact_6j"],
                "exterior_asymptotic": row["exterior_asymptotic"],
                "interior_asymptotic": row["interior_asymptotic"],
                "exterior_plus_pi4_error": row["exterior_plus_pi4_error"],
                "interior_plus_pi4_error": row["interior_plus_pi4_error"],
                "volume": row["volume"],
            }
        )
    return {
        "convention": "roberts_exterior_psi_equals_pi_minus_theta_int",
        "asymptotic_examples": examples,
        "authority_effect": "None",
    }


ponzano_regge_convention = evaluate_roberts_exterior_convention


def verify_regge_action_lipschitz_bound(
    spins1: Sequence[int | float],
    spins2: Sequence[int | float],
    dihedral_angles: Optional[Sequence[float]] = None,
    *,
    compute_geometric_angles: bool = False,
) -> Dict[str, Any]:
    """Verify Lipschitz/Schlafli difference bound for fixed or geometrically varying angles."""
    s1 = _validate_real_seq(spins1, "spins1", expected_len=6, allow_negative=True)
    s2 = _validate_real_seq(spins2, "spins2", expected_len=6, allow_negative=True)

    if compute_geometric_angles:
        l1 = [j + 0.5 for j in s1]
        l2 = [j + 0.5 for j in s2]
        _validate_positive_volume_cone(l1, edges=_WIGNER_6J_TETRA_EDGES)
        _validate_positive_volume_cone(l2, edges=_WIGNER_6J_TETRA_EDGES)
        th1_map = compute_simplex_dihedral_angles(
            (0, 1, 2, 3), dict(zip(_WIGNER_6J_TETRA_EDGES, l1, strict=True)), dim=3
        )
        th2_map = compute_simplex_dihedral_angles(
            (0, 1, 2, 3), dict(zip(_WIGNER_6J_TETRA_EDGES, l2, strict=True)), dim=3
        )
        ang1 = _validate_real_seq(
            [th1_map[e] for e in _WIGNER_6J_TETRA_EDGES],
            "angles1",
            expected_len=6,
            allow_negative=True,
        )
        ang2 = _validate_real_seq(
            [th2_map[e] for e in _WIGNER_6J_TETRA_EDGES],
            "angles2",
            expected_len=6,
            allow_negative=True,
        )
        phase1 = evaluate_semiclassical_regge_phase(s1, ang1)
        phase2 = evaluate_semiclassical_regge_phase(s2, ang2)
        actual_diff = abs(phase1 - phase2)
        l1_diff = sum(abs(j1 - j2) for j1, j2 in zip(s1, s2, strict=True))
        max_theta = max(max(abs(th) for th in ang1), max(abs(th) for th in ang2))
        upper_bound = l1_diff * math.pi
        return {
            "bound_mode": "geometric_varying_angles",
            "bound_holds": actual_diff <= upper_bound + 1e-12,
            "schlafli_pi_bound_holds": actual_diff <= upper_bound + 1e-12,
            "fixed_theta1_bound_holds": actual_diff <= l1_diff * max(ang1) + 1e-12,
            "actual_difference": actual_diff,
            "l1_spin_difference": l1_diff,
            "max_dihedral_angle": max_theta,
            "lipschitz_upper_bound": upper_bound,
            "authority_effect": "None",
        }

    if dihedral_angles is None:
        theta_val = regular_simplex_dihedral_angle(3)
        angles = [theta_val] * 6
    else:
        angles = _validate_real_seq(
            dihedral_angles, "dihedral_angles", expected_len=6, allow_negative=True
        )

    phase1 = evaluate_semiclassical_regge_phase(s1, angles)
    phase2 = evaluate_semiclassical_regge_phase(s2, angles)

    actual_diff = abs(phase1 - phase2)
    l1_diff = sum(abs(j1 - j2) for j1, j2 in zip(s1, s2, strict=True))
    max_theta = max(abs(th) for th in angles)
    upper_bound = l1_diff * max_theta

    return {
        "bound_mode": "fixed_angle_holder",
        "bound_holds": actual_diff <= upper_bound + 1e-12,
        "actual_difference": actual_diff,
        "l1_spin_difference": l1_diff,
        "max_dihedral_angle": max_theta,
        "lipschitz_upper_bound": upper_bound,
        "authority_effect": "None",
    }


def evaluate_schlafli_path_bound(
    lengths1: Sequence[float],
    lengths2: Sequence[float],
    sup_dihedral_angle: float,
    *,
    vol_tol: float = 1e-12,
) -> Dict[str, Any]:
    """Evaluate Schlafli path bound inside the Cayley-Menger positive-volume cone."""
    if (
        isinstance(sup_dihedral_angle, bool)
        or not isinstance(sup_dihedral_angle, (int, float))
        or not math.isfinite(float(sup_dihedral_angle))
        or float(sup_dihedral_angle) < 0.0
    ):
        raise ValueError("sup_dihedral_angle must be finite and non-negative")
    l1 = _validate_positive_real_seq(lengths1, "lengths1", expected_len=6, allow_zero=False)
    l2 = _validate_positive_real_seq(lengths2, "lengths2", expected_len=6, allow_zero=False)
    vol1 = _validate_positive_volume_cone(l1, vol_tol=vol_tol)
    vol2 = _validate_positive_volume_cone(l2, vol_tol=vol_tol)
    l1_map = _edge_length_map([Fraction(v) for v in l1], _TETRA_EDGES)
    l2_map = _edge_length_map([Fraction(v) for v in l2], _TETRA_EDGES)
    det_poly = _segment_gram_det_poly(l1_map, l2_map)
    min_det = Fraction(36) * Fraction(vol_tol)
    shifted_poly = _poly_sub(det_poly, (min_det,))
    if (
        _poly_eval(shifted_poly, Fraction(0)) <= 0
        or _poly_eval(shifted_poly, Fraction(1)) <= 0
        or _sturm_roots_in_open_unit_interval(det_poly) > 0
        or _sturm_roots_in_open_unit_interval(shifted_poly) > 0
    ):
        raise ValueError(
            "Straight-line path leaves the Euclidean positive-volume cone on t in [0, 1]"
        )

    l1_diff = float(sum(abs(a - b) for a, b in zip(l1, l2, strict=True)))
    sup_ang = float(sup_dihedral_angle)
    return {
        "l1_length_difference": l1_diff,
        "sup_dihedral_angle": sup_ang,
        "path_bound": l1_diff * sup_ang,
        "pi_universal_bound": l1_diff * math.pi,
        "positive_volume_cone_verified": True,
        "path_verification_method": "exact_rational_sturm_certificate",
        "endpoint_volumes": (vol1, vol2),
        "authority_effect": "None",
    }


__all__ = [
    "PonzanoReggeAsymptotics",
    "compute_l1_phase_envelope",
    "evaluate_ponzano_regge_asymptotic",
    "evaluate_roberts_exterior_convention",
    "evaluate_schlafli_path_bound",
    "evaluate_semiclassical_regge_phase",
    "ponzano_regge_convention",
    "verify_regge_action_lipschitz_bound",
    "wigner_6j_exact",
    "wigner_6j_float",
]
