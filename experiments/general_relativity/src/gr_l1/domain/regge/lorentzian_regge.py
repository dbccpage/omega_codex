"""4D Lorentzian Regge Simplicial Complex under Intrinsic Edge-Square and Subdivision Models.

Supports both coordinate-free intrinsic squared-interval complexes (over exact ``Fraction``
scalars with Cayley-Menger determinants and Sylvester inertia classification) and the legacy
Minkowski coordinate representation.

AuthorityEffect: None.
"""

from __future__ import annotations

import itertools
from dataclasses import dataclass, field
from fractions import Fraction
from math import isqrt
from typing import Any, Dict, List, Literal, Mapping, Sequence, Set, Tuple, cast

import numpy as np

from gr_l1.domain.result import DomainError, Err, Ok, Result


@dataclass(frozen=True, slots=True)
class RationalInterval:
    """Exact rational enclosure [lo, hi] with lo <= hi."""

    lo: Fraction
    hi: Fraction

    def __eq__(self, other: object) -> bool:
        if type(self) is not type(other) or not isinstance(other, RationalInterval):
            return False
        return (self.lo, self.hi) == (other.lo, other.hi)

    def width(self) -> Fraction:
        """Return exact interval width hi - lo."""
        return self.hi - self.lo

    def contains(self, value: Fraction) -> bool:
        """Return True iff lo <= value <= hi."""
        return self.lo <= value <= self.hi


@dataclass(frozen=True, slots=True)
class SimplexSignatureReport:
    """Exact Cayley-Menger and Sylvester inertia classification of a d-simplex."""

    vertices: tuple[int, ...]
    dimension: int
    cm_determinant: Fraction
    gram_determinant: Fraction
    leading_minors: tuple[Fraction, ...]
    inertia: tuple[int, int, int]
    is_lorentzian_1_3: bool
    is_spacelike_3d: bool

    def __eq__(self, other: object) -> bool:
        if type(self) is not type(other) or not isinstance(other, SimplexSignatureReport):
            return False
        return (
            self.vertices,
            self.dimension,
            self.cm_determinant,
            self.gram_determinant,
            self.leading_minors,
            self.inertia,
            self.is_lorentzian_1_3,
            self.is_spacelike_3d,
        ) == (
            other.vertices,
            other.dimension,
            other.cm_determinant,
            other.gram_determinant,
            other.leading_minors,
            other.inertia,
            other.is_lorentzian_1_3,
            other.is_spacelike_3d,
        )


@dataclass(frozen=True, slots=True)
class DihedralInvariant:
    """Exact normal-plane Schur Gram dihedral data for a triangle hinge inside one 4-simplex."""

    four_simplex: tuple[int, int, int, int, int]
    hinge: tuple[int, int, int]
    opposite_vertices: tuple[int, int]
    hinge_causal_character: Literal["spacelike", "timelike", "null"]
    hinge_area_sq: Fraction
    normal_gram: tuple[Fraction, Fraction, Fraction]
    normal_det: Fraction
    metric_ratio_sq: Fraction
    complement_ratio_sq: Fraction
    sign_n_ab: int
    lightcone_crossings: int
    same_tetra_sign: bool
    rational_boost_factor: Fraction | None
    rational_rotation_pair: tuple[Fraction, Fraction] | None

    def __eq__(self, other: object) -> bool:
        if type(self) is not type(other) or not isinstance(other, DihedralInvariant):
            return False
        return (
            self.four_simplex,
            self.hinge,
            self.opposite_vertices,
            self.hinge_causal_character,
            self.hinge_area_sq,
            self.normal_gram,
            self.normal_det,
            self.metric_ratio_sq,
            self.complement_ratio_sq,
            self.sign_n_ab,
            self.lightcone_crossings,
            self.same_tetra_sign,
            self.rational_boost_factor,
            self.rational_rotation_pair,
        ) == (
            other.four_simplex,
            other.hinge,
            other.opposite_vertices,
            other.hinge_causal_character,
            other.hinge_area_sq,
            other.normal_gram,
            other.normal_det,
            other.metric_ratio_sq,
            other.complement_ratio_sq,
            other.sign_n_ab,
            other.lightcone_crossings,
            other.same_tetra_sign,
            other.rational_boost_factor,
            other.rational_rotation_pair,
        )


@dataclass(frozen=True, slots=True)
class HingeHolonomyReport:
    """Intrinsic holonomy and deficit enclosure around a 2-face hinge star.

    ``is_flat_certified`` certifies exact flatness via rational ``boost_matrix_2x2 == I``
    (or ``rotation_matrix_2x2 == I`` for timelike hinges) or exact 3-sector polynomial
    residual ``== 0`` (with 4 lightcone crossings and ``holonomy_angle_enclosure``
    containing 0). For general ``N >= 4`` stars with irrational boosts
    (``boost_matrix_2x2 is None``), ``is_flat_certified`` stays conservatively ``False``,
    while ``holonomy_angle_enclosure.contains(Fraction(0))`` reports interval consistency.
    """

    hinge: tuple[int, int, int]
    hinge_causal_character: Literal["spacelike", "timelike"]
    is_interior: bool
    incident_simplices: tuple[tuple[int, int, int, int, int], ...]
    sector_invariants: tuple[DihedralInvariant, ...]
    total_lightcone_crossings: int
    boost_matrix_2x2: tuple[tuple[Fraction, Fraction], tuple[Fraction, Fraction]] | None
    rotation_matrix_2x2: tuple[tuple[Fraction, Fraction], tuple[Fraction, Fraction]] | None
    holonomy_angle_enclosure: RationalInterval
    deficit_enclosure: RationalInterval
    polynomial_flatness_residual: Fraction | None
    is_flat_certified: bool
    authority_effect: str = "None"

    def __eq__(self, other: object) -> bool:
        if type(self) is not type(other) or not isinstance(other, HingeHolonomyReport):
            return False
        return (
            self.hinge,
            self.hinge_causal_character,
            self.is_interior,
            self.incident_simplices,
            self.sector_invariants,
            self.total_lightcone_crossings,
            self.boost_matrix_2x2,
            self.rotation_matrix_2x2,
            self.holonomy_angle_enclosure,
            self.deficit_enclosure,
            self.polynomial_flatness_residual,
            self.is_flat_certified,
            self.authority_effect,
        ) == (
            other.hinge,
            other.hinge_causal_character,
            other.is_interior,
            other.incident_simplices,
            other.sector_invariants,
            other.total_lightcone_crossings,
            other.boost_matrix_2x2,
            other.rotation_matrix_2x2,
            other.holonomy_angle_enclosure,
            other.deficit_enclosure,
            other.polynomial_flatness_residual,
            other.is_flat_certified,
            other.authority_effect,
        )


def _is_plain_int(value: object) -> bool:
    return (
        isinstance(value, int)
        and not isinstance(value, bool)
        and type(value).__name__ != "bool_"
    )


def coerce_exact_interval(value: object, label: str = "interval") -> Result[Fraction, DomainError]:
    """Validate and coerce an exact integer or Fraction interval scalar (refuses float/bool)."""
    if isinstance(value, bool) or type(value).__name__ == "bool_":
        return Err(
            DomainError("INVALID_EXACT_SCALAR", f"{label} must not be boolean"),
            refusal=True,
        )
    if isinstance(value, int):
        return Ok(Fraction(value))
    if isinstance(value, Fraction):
        return Ok(value)
    return Err(
        DomainError(
            "INVALID_EXACT_SCALAR",
            f"{label} must be int or Fraction, got {type(value).__name__}",
        ),
        refusal=True,
    )


def canonical_edge(u: int, v: int) -> tuple[int, int]:
    """Return canonical ordered edge pair (min, max)."""
    return (u, v) if u <= v else (v, u)


def _lookup_interval(
    edge_squares: Mapping[tuple[int, int], Fraction],
    u: int,
    v: int,
) -> Result[Fraction, DomainError]:
    if u == v:
        return Ok(Fraction(0))
    ce = canonical_edge(u, v)
    if ce in edge_squares:
        return Ok(edge_squares[ce])
    rev = (ce[1], ce[0])
    if rev in edge_squares:
        return Ok(edge_squares[rev])
    return Err(
        DomainError("MISSING_EDGE_SQUARE", f"Missing squared interval for edge {ce}"),
        refusal=True,
    )


def _normalize_edge_squares(
    edge_squares: Mapping[tuple[int, int], int | Fraction],
) -> Result[dict[tuple[int, int], Fraction], DomainError]:
    if not isinstance(edge_squares, Mapping):
        return Err(
            DomainError("INVALID_EDGE_SQUARES", "edge_squares must be a mapping"),
            refusal=True,
        )
    norm: dict[tuple[int, int], Fraction] = {}
    for edge, raw_val in edge_squares.items():
        if (
            not isinstance(edge, (tuple, list))
            or len(edge) != 2
            or not _is_plain_int(edge[0])
            or not _is_plain_int(edge[1])
        ):
            return Err(
                DomainError("INVALID_EDGE_KEY", f"Edge key {edge!r} must be a pair of ints"),
                refusal=True,
            )
        val_res = coerce_exact_interval(raw_val, f"edge_squares[{edge!r}]")
        if isinstance(val_res, Err):
            return val_res
        val = val_res.value
        u, v = edge
        if u == v:
            if val != 0:
                return Err(
                    DomainError("NONZERO_SELF_INTERVAL", f"Self-interval ({u}, {v}) must be 0"),
                    refusal=True,
                )
            continue
        ce = canonical_edge(u, v)
        if ce in norm and norm[ce] != val:
            return Err(
                DomainError("ASYMMETRIC_EDGE_SQUARES", f"Asymmetric interval on edge {ce}"),
                refusal=True,
            )
        norm[ce] = val
    return Ok(norm)


def _validate_four_simplices(
    four_simplices: Sequence[Sequence[int]],
    norm_edges: Mapping[tuple[int, int], Fraction],
) -> Result[list[tuple[int, int, int, int, int]], DomainError]:
    if not isinstance(four_simplices, (tuple, list)):
        return Err(
            DomainError("INVALID_FOUR_SIMPLICES", "four_simplices must be a tuple or list"),
            refusal=True,
        )
    canon_list: list[tuple[int, int, int, int, int]] = []
    for raw_simplex in four_simplices:
        if (
            not isinstance(raw_simplex, (tuple, list))
            or len(raw_simplex) != 5
            or not all(_is_plain_int(v) for v in raw_simplex)
        ):
            return Err(
                DomainError("INVALID_FOUR_SIMPLEX", f"Simplex {raw_simplex!r} must have 5 ints"),
                refusal=True,
            )
        sorted_verts = tuple(sorted(raw_simplex))
        if len(set(sorted_verts)) != 5:
            return Err(
                DomainError(
                    "DEGENERATE_SIMPLEX_VERTICES",
                    f"Simplex {raw_simplex!r} has duplicate vertices",
                ),
                refusal=True,
            )
        simplex = cast(tuple[int, int, int, int, int], sorted_verts)
        for u, v in itertools.combinations(simplex, 2):
            if canonical_edge(u, v) not in norm_edges:
                return Err(
                    DomainError("MISSING_EDGE_SQUARE", f"Missing edge {(u, v)} in simplex"),
                    refusal=True,
                )
        canon_list.append(simplex)
    return Ok(sorted(set(canon_list)))


def _cayley_menger_matrix_norm(
    norm_edges: Mapping[tuple[int, int], Fraction],
    vertices: Sequence[int],
) -> Result[tuple[tuple[Fraction, ...], ...], DomainError]:
    if (
        not isinstance(vertices, (tuple, list))
        or len(vertices) < 2
        or not all(_is_plain_int(v) for v in vertices)
        or len(set(vertices)) != len(vertices)
    ):
        return Err(
            DomainError("INVALID_SIMPLEX_VERTICES", "Vertices must be >= 2 and distinct"),
            refusal=True,
        )
    k = len(vertices)
    zero = Fraction(0)
    one = Fraction(1)
    border_row = (zero,) + (one,) * k
    rows: list[tuple[Fraction, ...]] = [border_row]
    for i, u in enumerate(vertices):
        row: list[Fraction] = [one]
        for j, v in enumerate(vertices):
            if i == j:
                row.append(zero)
            else:
                iv_res = _lookup_interval(norm_edges, u, v)
                if isinstance(iv_res, Err):
                    return iv_res
                row.append(iv_res.value)
        rows.append(tuple(row))
    return Ok(tuple(rows))


def cayley_menger_matrix(
    edge_squares: Mapping[tuple[int, int], int | Fraction],
    vertices: Sequence[int],
) -> Result[tuple[tuple[Fraction, ...], ...], DomainError]:
    """Build bordered (k + 1) x (k + 1) Cayley-Menger matrix over exact Fractions."""
    norm_res = _normalize_edge_squares(edge_squares)
    if isinstance(norm_res, Err):
        return norm_res
    return _cayley_menger_matrix_norm(norm_res.value, vertices)


def _find_pivot_row(rows: list[list[Fraction]], col: int) -> int | None:
    for r in range(col, len(rows)):
        if rows[r][col] != 0:
            return r
    return None


def exact_det(matrix: Sequence[Sequence[Fraction]]) -> Fraction:
    """Compute exact determinant over Fraction via Gaussian elimination."""
    n = len(matrix)
    if n == 0:
        return Fraction(1)
    work = [[Fraction(val) for val in row] for row in matrix]
    det_acc = Fraction(1)
    for col in range(n):
        piv = _find_pivot_row(work, col)
        if piv is None:
            return Fraction(0)
        if piv != col:
            work[col], work[piv] = work[piv], work[col]
            det_acc = -det_acc
        piv_val = work[col][col]
        det_acc *= piv_val
        for r in range(col + 1, n):
            factor = work[r][col] / piv_val
            if factor != 0:
                for c in range(col, n):
                    work[r][c] -= factor * work[col][c]
    return det_acc


def _cayley_menger_det_norm(
    norm_edges: Mapping[tuple[int, int], Fraction],
    vertices: Sequence[int],
) -> Result[Fraction, DomainError]:
    mat_res = _cayley_menger_matrix_norm(norm_edges, vertices)
    if isinstance(mat_res, Err):
        return mat_res
    return Ok(exact_det(mat_res.value))


def cayley_menger_det(
    edge_squares: Mapping[tuple[int, int], int | Fraction],
    vertices: Sequence[int],
) -> Result[Fraction, DomainError]:
    """Compute exact bordered Cayley-Menger determinant for a vertex tuple."""
    mat_res = cayley_menger_matrix(edge_squares, vertices)
    if isinstance(mat_res, Err):
        return mat_res
    return Ok(exact_det(mat_res.value))


def _simplex_gram_matrix_norm(
    norm_edges: Mapping[tuple[int, int], Fraction],
    vertices: Sequence[int],
) -> Result[tuple[tuple[Fraction, ...], ...], DomainError]:
    if (
        not isinstance(vertices, (tuple, list))
        or len(vertices) < 2
        or not all(_is_plain_int(v) for v in vertices)
        or len(set(vertices)) != len(vertices)
    ):
        return Err(
            DomainError("INVALID_SIMPLEX_VERTICES", "Vertices must be >= 2 and distinct"),
            refusal=True,
        )
    v0 = vertices[0]
    rest = vertices[1:]
    half = Fraction(1, 2)
    rows: list[tuple[Fraction, ...]] = []
    for vi in rest:
        s0i = _lookup_interval(norm_edges, v0, vi)
        if isinstance(s0i, Err):
            return s0i
        row: list[Fraction] = []
        for vj in rest:
            s0j = _lookup_interval(norm_edges, v0, vj)
            sij = _lookup_interval(norm_edges, vi, vj)
            if isinstance(s0j, Err):
                return s0j
            if isinstance(sij, Err):
                return sij
            row.append((s0i.value + s0j.value - sij.value) * half)
        rows.append(tuple(row))
    return Ok(tuple(rows))


def simplex_gram_matrix(
    edge_squares: Mapping[tuple[int, int], int | Fraction],
    vertices: Sequence[int],
) -> Result[tuple[tuple[Fraction, ...], ...], DomainError]:
    """Compute exact d x d vertex-0 Gram matrix G_{ij} = (s_{0i} + s_{0j} - s_{ij}) / 2."""
    norm_res = _normalize_edge_squares(edge_squares)
    if isinstance(norm_res, Err):
        return norm_res
    return _simplex_gram_matrix_norm(norm_res.value, vertices)


def _find_1x1_pivot(mat: list[list[Fraction]], active: list[int]) -> int | None:
    for idx in active:
        if mat[idx][idx] != 0:
            return idx
    return None


def _find_2x2_pivot(mat: list[list[Fraction]], active: list[int]) -> tuple[int, int] | None:
    for pos, i in enumerate(active):
        for j in active[pos + 1 :]:
            if mat[i][j] != 0:
                return (i, j)
    return None


def _pivot_1x1_step(mat: list[list[Fraction]], piv: int, active: list[int]) -> int:
    diag = mat[piv][piv]
    for r in active:
        if r == piv:
            continue
        for c in active:
            if c == piv:
                continue
            mat[r][c] -= (mat[r][piv] * mat[c][piv]) / diag
    return 1 if diag > 0 else -1


def _pivot_2x2_step(mat: list[list[Fraction]], p1: int, p2: int, active: list[int]) -> None:
    off = mat[p1][p2]
    for r in active:
        if r in (p1, p2):
            continue
        for c in active:
            if c in (p1, p2):
                continue
            mat[r][c] -= (mat[r][p1] * mat[c][p2] + mat[r][p2] * mat[c][p1]) / off


def gram_sylvester_inertia(gram: Sequence[Sequence[Fraction]]) -> tuple[int, int, int]:
    """Compute exact Sylvester inertia (n_neg, n_pos, n_zero) via 1x1 and 2x2 congruence."""
    n = len(gram)
    work = [[Fraction(val) for val in row] for row in gram]
    active = list(range(n))
    n_neg = 0
    n_pos = 0
    n_zero = 0
    while active:
        p1 = _find_1x1_pivot(work, active)
        if p1 is not None:
            sgn = _pivot_1x1_step(work, p1, active)
            if sgn > 0:
                n_pos += 1
            else:
                n_neg += 1
            active.remove(p1)
            continue
        p2 = _find_2x2_pivot(work, active)
        if p2 is not None:
            _pivot_2x2_step(work, p2[0], p2[1], active)
            n_neg += 1
            n_pos += 1
            active.remove(p2[0])
            active.remove(p2[1])
            continue
        n_zero += len(active)
        break
    return (n_neg, n_pos, n_zero)


def _classify_simplex_signature_norm(
    norm_edges: Mapping[tuple[int, int], Fraction],
    vertices: Sequence[int],
) -> Result[SimplexSignatureReport, DomainError]:
    gram_res = _simplex_gram_matrix_norm(norm_edges, vertices)
    if isinstance(gram_res, Err):
        return gram_res
    cm_res = _cayley_menger_det_norm(norm_edges, vertices)
    if isinstance(cm_res, Err):
        return cm_res
    gram = gram_res.value
    dim = len(gram)
    leading = tuple(exact_det([row[:k] for row in gram[:k]]) for k in range(1, dim + 1))
    gram_det = leading[-1] if leading else Fraction(1)
    inertia = gram_sylvester_inertia(gram)
    return Ok(
        SimplexSignatureReport(
            vertices=tuple(vertices),
            dimension=dim,
            cm_determinant=cm_res.value,
            gram_determinant=gram_det,
            leading_minors=leading,
            inertia=inertia,
            is_lorentzian_1_3=(dim == 4 and inertia == (1, 3, 0)),
            is_spacelike_3d=(dim == 3 and inertia == (0, 3, 0)),
        )
    )


def classify_simplex_signature(
    edge_squares: Mapping[tuple[int, int], int | Fraction],
    vertices: Sequence[int],
) -> Result[SimplexSignatureReport, DomainError]:
    """Classify a d-simplex using exact Cayley-Menger determinant and Sylvester inertia."""
    norm_res = _normalize_edge_squares(edge_squares)
    if isinstance(norm_res, Err):
        return norm_res
    return _classify_simplex_signature_norm(norm_res.value, vertices)


def _classify_hinge_causal_character_norm(
    norm_edges: Mapping[tuple[int, int], Fraction],
    triangle: Sequence[int],
) -> Result[Literal["spacelike", "timelike", "null"], DomainError]:
    if (
        not isinstance(triangle, (tuple, list))
        or len(triangle) != 3
        or not all(_is_plain_int(v) for v in triangle)
        or len(set(triangle)) != 3
    ):
        return Err(
            DomainError("INVALID_HINGE", "Triangle hinge must contain 3 distinct vertices"),
            refusal=True,
        )
    gram_res = _simplex_gram_matrix_norm(norm_edges, triangle)
    if isinstance(gram_res, Err):
        return gram_res
    inertia = gram_sylvester_inertia(gram_res.value)
    if inertia == (0, 2, 0):
        return Ok("spacelike")
    if inertia == (1, 1, 0):
        return Ok("timelike")
    if inertia[2] > 0:
        return Ok("null")
    return Err(
        DomainError("INVALID_HINGE_SIGNATURE", f"Unsupported 2-simplex inertia {inertia}"),
        refusal=True,
    )


def classify_hinge_causal_character(
    edge_squares: Mapping[tuple[int, int], int | Fraction],
    triangle: Sequence[int],
) -> Result[Literal["spacelike", "timelike", "null"], DomainError]:
    """Classify a 2-simplex hinge as spacelike, timelike, or null from its 2x2 Gram inertia."""
    norm_res = _normalize_edge_squares(edge_squares)
    if isinstance(norm_res, Err):
        return norm_res
    return _classify_hinge_causal_character_norm(norm_res.value, triangle)


def _exact_rational_sqrt(value: Fraction) -> Fraction | None:
    if value < 0:
        return None
    if value == 0:
        return Fraction(0)
    num_root = isqrt(value.numerator)
    den_root = isqrt(value.denominator)
    if num_root * num_root == value.numerator and den_root * den_root == value.denominator:
        return Fraction(num_root, den_root)
    return None


def _rational_sqrt_enclosure(value: Fraction, precision_bits: int = 80) -> RationalInterval:
    if value <= 0:
        return RationalInterval(Fraction(0), Fraction(0))
    exact = _exact_rational_sqrt(value)
    if exact is not None:
        return RationalInterval(exact, exact)
    scale = 1 << precision_bits
    scaled_int = (value.numerator << (2 * precision_bits)) // value.denominator
    root = isqrt(scaled_int)
    lo = Fraction(root, scale)
    hi = Fraction(root + 1, scale)
    return RationalInterval(lo, hi)


def _atanh_enclosure(t: Fraction, terms: int = 32) -> RationalInterval:
    if t == 0:
        return RationalInterval(Fraction(0), Fraction(0))
    t2 = t * t
    power = t
    partial = Fraction(0)
    for k in range(terms):
        partial += power / (2 * k + 1)
        power *= t2
    rem = power / ((2 * terms + 1) * (Fraction(1) - t2))
    return RationalInterval(partial, partial + rem)


def _ln_ge1_enclosure(y: Fraction, precision_bits: int = 80) -> RationalInterval:
    if y <= 1:
        return RationalInterval(Fraction(0), Fraction(0))
    k = 0
    reduced = y
    while reduced >= 2:
        reduced /= 2
        k += 1
    terms = max(28, precision_bits // 2)
    t_rem = (reduced - 1) / (reduced + 1)
    ln_rem = _atanh_enclosure(t_rem, terms=terms)
    lo = 2 * ln_rem.lo
    hi = 2 * ln_rem.hi
    if k > 0:
        ln2_half = _atanh_enclosure(Fraction(1, 3), terms=terms)
        lo += 2 * k * ln2_half.lo
        hi += 2 * k * ln2_half.hi
    return RationalInterval(lo, hi)


def _fraction_arccosh_sq_enclosure(
    cosh_sq: Fraction,
    precision_bits: int = 80,
) -> RationalInterval:
    if cosh_sq <= 1:
        return RationalInterval(Fraction(0), Fraction(0))
    c_iv = _rational_sqrt_enclosure(cosh_sq, precision_bits)
    s_iv = _rational_sqrt_enclosure(cosh_sq - 1, precision_bits)
    lo_iv = _ln_ge1_enclosure(c_iv.lo + s_iv.lo, precision_bits)
    hi_iv = _ln_ge1_enclosure(c_iv.hi + s_iv.hi, precision_bits)
    return RationalInterval(lo_iv.lo, hi_iv.hi)


def _fraction_arcsinh_sq_enclosure(
    sinh_sq: Fraction,
    precision_bits: int = 80,
) -> RationalInterval:
    return _fraction_arccosh_sq_enclosure(sinh_sq + 1, precision_bits)


def _arctan_small_enclosure(x: Fraction, pairs: int = 14) -> RationalInterval:
    x2 = x * x
    power = x
    acc = Fraction(0)
    for k in range(2 * pairs):
        term = power / (2 * k + 1)
        acc = acc + term if k % 2 == 0 else acc - term
        power *= x2
    upper_term = power / (4 * pairs + 1)
    return RationalInterval(acc, acc + upper_term)


def _pi_enclosure(precision_bits: int = 80) -> RationalInterval:
    pairs = max(12, (precision_bits + 7) // 8)
    at5 = _arctan_small_enclosure(Fraction(1, 5), pairs=pairs)
    at239 = _arctan_small_enclosure(Fraction(1, 239), pairs=max(4, pairs // 2))
    lo = 4 * (4 * at5.lo - at239.hi)
    hi = 4 * (4 * at5.hi - at239.lo)
    return RationalInterval(lo, hi)


def _arcsin_nonneg_le_half_sq(x: Fraction, terms: int = 64) -> RationalInterval:
    if x <= 0:
        return RationalInterval(Fraction(0), Fraction(0))
    x2 = x * x
    coeff = Fraction(1)
    power = x
    partial = Fraction(0)
    for k in range(terms):
        partial += coeff * power / (2 * k + 1)
        coeff = coeff * (2 * k + 1) / (2 * k + 2)
        power *= x2
    last_term = coeff * power / (2 * terms + 1)
    denom = Fraction(1) - x2
    rem = last_term / denom if denom > 0 else last_term
    return RationalInterval(partial, partial + rem)


def _fraction_arccos_sq_enclosure(
    cos_sq: Fraction,
    cos_sign: int,
    precision_bits: int = 80,
) -> RationalInterval:
    terms = max(60, precision_bits)
    pi_iv = _pi_enclosure(precision_bits)
    half_pi_lo = pi_iv.lo / 2
    half_pi_hi = pi_iv.hi / 2
    if cos_sq == 0:
        return RationalInterval(half_pi_lo, half_pi_hi)
    if cos_sq <= Fraction(1, 2):
        c_iv = _rational_sqrt_enclosure(cos_sq, precision_bits)
        a_lo = _arcsin_nonneg_le_half_sq(c_iv.lo, terms=terms)
        a_hi = _arcsin_nonneg_le_half_sq(c_iv.hi, terms=terms)
        acute_lo = half_pi_lo - a_hi.hi
        acute_hi = half_pi_hi - a_lo.lo
    else:
        sin_sq = max(Fraction(0), Fraction(1) - cos_sq)
        s_iv = _rational_sqrt_enclosure(sin_sq, precision_bits)
        a_lo = _arcsin_nonneg_le_half_sq(s_iv.lo, terms=terms)
        a_hi = _arcsin_nonneg_le_half_sq(s_iv.hi, terms=terms)
        acute_lo = a_lo.lo
        acute_hi = a_hi.hi
    if cos_sign < 0:
        return RationalInterval(pi_iv.lo - acute_hi, pi_iv.hi - acute_lo)
    return RationalInterval(acute_lo, acute_hi)


def _schur_normal_2x2(
    gram: Sequence[Sequence[Fraction]],
) -> tuple[Fraction, Fraction, Fraction]:
    g00, g01, g11 = gram[0][0], gram[0][1], gram[1][1]
    det_t = g00 * g11 - g01 * g01
    entries: list[Fraction] = []
    for r, c in ((2, 2), (2, 3), (3, 3)):
        ur, vr = gram[0][r], gram[1][r]
        uc, vc = gram[0][c], gram[1][c]
        num = ur * (uc * g11 - vc * g01) + vr * (g00 * vc - g01 * uc)
        entries.append(gram[r][c] - num / det_t)
    return (entries[0], entries[1], entries[2])


def _spacelike_dihedral_ratios(
    n_aa: Fraction,
    n_ab: Fraction,
    n_bb: Fraction,
    normal_det: Fraction,
) -> tuple[Fraction, Fraction, int, bool, Fraction | None]:
    same_sign = n_aa * n_bb > 0
    if same_sign:
        cosh_sq = (n_ab * n_ab) / (n_aa * n_bb)
        sinh_sq = (-normal_det) / (n_aa * n_bb)
        crossings = 0 if (n_aa > 0 and n_ab > 0) or (n_aa < 0 and n_ab < 0) else 2
    else:
        sinh_sq = (n_ab * n_ab) / (-n_aa * n_bb)
        cosh_sq = (-normal_det) / (-n_aa * n_bb)
        crossings = 1
    c_root = _exact_rational_sqrt(cosh_sq)
    s_root = _exact_rational_sqrt(sinh_sq)
    doppler = c_root + s_root if (c_root is not None and s_root is not None) else None
    return cosh_sq, sinh_sq, crossings, same_sign, doppler


def _compute_dihedral_invariant_norm(
    norm_edges: Mapping[tuple[int, int], Fraction],
    four_simplex: Sequence[int],
    triangle: Sequence[int],
) -> Result[DihedralInvariant, DomainError]:
    if (
        not isinstance(four_simplex, (tuple, list))
        or len(four_simplex) != 5
        or not all(_is_plain_int(v) for v in four_simplex)
        or len(set(four_simplex)) != 5
    ):
        return Err(
            DomainError("INVALID_FOUR_SIMPLEX", "4-simplex must have 5 distinct vertices"),
            refusal=True,
        )
    if (
        not isinstance(triangle, (tuple, list))
        or len(triangle) != 3
        or not all(_is_plain_int(v) for v in triangle)
        or len(set(triangle)) != 3
    ):
        return Err(
            DomainError("INVALID_HINGE", "Triangle hinge must have 3 distinct vertices"),
            refusal=True,
        )
    hinge = cast(tuple[int, int, int], tuple(sorted(triangle)))
    simplex = cast(tuple[int, int, int, int, int], tuple(sorted(four_simplex)))
    if not set(hinge).issubset(simplex):
        return Err(
            DomainError("HINGE_NOT_IN_SIMPLEX", f"Hinge {hinge} not in {simplex}"),
            refusal=True,
        )
    opp = cast(tuple[int, int], tuple(v for v in simplex if v not in hinge))
    gram_res = _simplex_gram_matrix_norm(norm_edges, list(hinge) + list(opp))
    if isinstance(gram_res, Err):
        return gram_res
    gram = gram_res.value
    det_t = gram[0][0] * gram[1][1] - gram[0][1] * gram[0][1]
    hinge_res = _classify_hinge_causal_character_norm(norm_edges, hinge)
    if isinstance(hinge_res, Err):
        return hinge_res
    causal = hinge_res.value
    area_sq = det_t / 4
    if causal == "null":
        zero = Fraction(0)
        return Ok(
            DihedralInvariant(
                four_simplex=simplex,
                hinge=hinge,
                opposite_vertices=opp,
                hinge_causal_character="null",
                hinge_area_sq=area_sq,
                normal_gram=(zero, zero, zero),
                normal_det=zero,
                metric_ratio_sq=zero,
                complement_ratio_sq=zero,
                sign_n_ab=0,
                lightcone_crossings=0,
                same_tetra_sign=False,
                rational_boost_factor=None,
                rational_rotation_pair=None,
            )
        )
    n_aa, n_ab, n_bb = _schur_normal_2x2(gram)
    normal_det = n_aa * n_bb - n_ab * n_ab
    if n_aa == 0 or n_bb == 0:
        return Err(
            DomainError("NULL_FACE_TETRAHEDRON", f"Null tetrahedron at hinge {hinge}"),
            refusal=True,
        )
    sign_n_ab = 1 if n_ab > 0 else (-1 if n_ab < 0 else 0)
    if causal == "spacelike":
        m_sq, c_sq, crossings, same_sign, doppler = _spacelike_dihedral_ratios(
            n_aa, n_ab, n_bb, normal_det
        )
        return Ok(
            DihedralInvariant(
                four_simplex=simplex,
                hinge=hinge,
                opposite_vertices=opp,
                hinge_causal_character="spacelike",
                hinge_area_sq=area_sq,
                normal_gram=(n_aa, n_ab, n_bb),
                normal_det=normal_det,
                metric_ratio_sq=m_sq,
                complement_ratio_sq=c_sq,
                sign_n_ab=sign_n_ab,
                lightcone_crossings=crossings,
                same_tetra_sign=same_sign,
                rational_boost_factor=doppler,
                rational_rotation_pair=None,
            )
        )
    cos_sq = (n_ab * n_ab) / (n_aa * n_bb)
    sin_sq = normal_det / (n_aa * n_bb)
    c_root = _exact_rational_sqrt(cos_sq)
    s_root = _exact_rational_sqrt(sin_sq)
    rot_pair: tuple[Fraction, Fraction] | None = None
    if c_root is not None and s_root is not None:
        rot_pair = (-c_root if sign_n_ab < 0 else c_root, s_root)
    return Ok(
        DihedralInvariant(
            four_simplex=simplex,
            hinge=hinge,
            opposite_vertices=opp,
            hinge_causal_character="timelike",
            hinge_area_sq=area_sq,
            normal_gram=(n_aa, n_ab, n_bb),
            normal_det=normal_det,
            metric_ratio_sq=cos_sq,
            complement_ratio_sq=sin_sq,
            sign_n_ab=sign_n_ab,
            lightcone_crossings=0,
            same_tetra_sign=True,
            rational_boost_factor=None,
            rational_rotation_pair=rot_pair,
        )
    )


def compute_dihedral_invariant(
    edge_squares: Mapping[tuple[int, int], int | Fraction],
    four_simplex: Sequence[int],
    triangle: Sequence[int],
) -> Result[DihedralInvariant, DomainError]:
    """Compute exact normal-plane Schur Gram dihedral invariant for a 2-face inside a 4-simplex."""
    norm_res = _normalize_edge_squares(edge_squares)
    if isinstance(norm_res, Err):
        return norm_res
    return _compute_dihedral_invariant_norm(norm_res.value, four_simplex, triangle)


def _validate_precision_bits(precision_bits: object) -> Result[int, DomainError]:
    if not _is_plain_int(precision_bits):
        return Err(
            DomainError(
                "INVALID_PRECISION_BITS",
                f"precision_bits must be an int >= 1, got {precision_bits!r}",
            ),
            refusal=True,
        )
    bits = cast(int, precision_bits)
    if bits < 1:
        return Err(
            DomainError(
                "INVALID_PRECISION_BITS",
                f"precision_bits must be an int >= 1, got {precision_bits!r}",
            ),
            refusal=True,
        )
    return Ok(bits)


def _order_star_simplices(
    hinge: tuple[int, int, int],
    incident: Sequence[tuple[int, int, int, int, int]],
) -> tuple[tuple[int, int, int, int, int], ...]:
    if len(incident) <= 1:
        return tuple(incident)
    adj: dict[int, list[tuple[int, tuple[int, int, int, int, int]]]] = {}
    for simplex in incident:
        a, b = (v for v in simplex if v not in hinge)
        adj.setdefault(a, []).append((b, simplex))
        adj.setdefault(b, []).append((a, simplex))
    start = next((v for v, nbrs in adj.items() if len(nbrs) == 1), min(adj))
    ordered: list[tuple[int, int, int, int, int]] = []
    used: set[tuple[int, int, int, int, int]] = set()
    curr = start
    while len(ordered) < len(incident):
        nxt_step = next(((nb, s) for nb, s in adj.get(curr, ()) if s not in used), None)
        if nxt_step is None:
            break
        curr, simp = nxt_step
        used.add(simp)
        ordered.append(simp)
    for simp in incident:
        if simp not in used:
            ordered.append(simp)
    return tuple(ordered)


def _compose_boost_matrices(
    sectors: Sequence[DihedralInvariant],
    signs: Sequence[int],
) -> tuple[tuple[Fraction, Fraction], tuple[Fraction, Fraction]] | None:
    a = Fraction(1)
    b = Fraction(0)
    for inv, sgn in zip(sectors, signs, strict=True):
        k = inv.rational_boost_factor
        if k is None or k <= 0:
            return None
        c = (k + Fraction(1) / k) / 2
        s = (k - Fraction(1) / k) / 2
        if sgn < 0:
            s = -s
        a, b = a * c + b * s, a * s + b * c
    return ((a, b), (b, a))


def _compose_rotation_matrices(
    sectors: Sequence[DihedralInvariant],
) -> tuple[tuple[Fraction, Fraction], tuple[Fraction, Fraction]] | None:
    c_acc = Fraction(1)
    s_acc = Fraction(0)
    for inv in sectors:
        pair = inv.rational_rotation_pair
        if pair is None:
            return None
        c, s = pair
        c_acc, s_acc = c_acc * c - s_acc * s, s_acc * c + c_acc * s
    return ((c_acc, -s_acc), (s_acc, c_acc))


def _spacelike_holonomy_summary(
    hinge: tuple[int, int, int],
    is_interior: bool,
    ordered: tuple[tuple[int, int, int, int, int], ...],
    sectors: tuple[DihedralInvariant, ...],
    precision_bits: int,
) -> HingeHolonomyReport:
    total_crossings = sum(inv.lightcone_crossings for inv in sectors)
    signs = [
        (1 if inv.sign_n_ab >= 0 else -1) if total_crossings > 0 else 1
        for inv in sectors
    ]
    lo_sum = Fraction(0)
    hi_sum = Fraction(0)
    for inv, sgn in zip(sectors, signs, strict=True):
        iv = _fraction_arccosh_sq_enclosure(inv.metric_ratio_sq, precision_bits)
        if sgn >= 0:
            lo_sum += iv.lo
            hi_sum += iv.hi
        else:
            lo_sum -= iv.hi
            hi_sum -= iv.lo
    hol_iv = RationalInterval(lo_sum, hi_sum)
    poly_res: Fraction | None = None
    if len(sectors) == 3:
        u, v, w = (inv.metric_ratio_sq for inv in sectors)
        poly_res = (u + v + w - Fraction(1)) ** 2 - 4 * u * v * w
    boost_mat = _compose_boost_matrices(sectors, signs)
    id_mat = ((Fraction(1), Fraction(0)), (Fraction(0), Fraction(1)))
    is_flat = False
    if is_interior and len(sectors) == 3 and total_crossings == 4:
        is_flat = poly_res == 0 and hol_iv.contains(Fraction(0))
    elif is_interior and boost_mat is not None:
        is_flat = boost_mat == id_mat
    return HingeHolonomyReport(
        hinge=hinge,
        hinge_causal_character="spacelike",
        is_interior=is_interior,
        incident_simplices=ordered,
        sector_invariants=sectors,
        total_lightcone_crossings=total_crossings,
        boost_matrix_2x2=boost_mat,
        rotation_matrix_2x2=None,
        holonomy_angle_enclosure=hol_iv,
        deficit_enclosure=hol_iv,
        polynomial_flatness_residual=poly_res,
        is_flat_certified=is_flat,
        authority_effect="None",
    )


def _timelike_holonomy_summary(
    hinge: tuple[int, int, int],
    is_interior: bool,
    ordered: tuple[tuple[int, int, int, int, int], ...],
    sectors: tuple[DihedralInvariant, ...],
    precision_bits: int,
) -> HingeHolonomyReport:
    lo_sum = Fraction(0)
    hi_sum = Fraction(0)
    for inv in sectors:
        iv = _fraction_arccos_sq_enclosure(inv.metric_ratio_sq, inv.sign_n_ab, precision_bits)
        lo_sum += iv.lo
        hi_sum += iv.hi
    hol_iv = RationalInterval(lo_sum, hi_sum)
    if is_interior:
        pi_iv = _pi_enclosure(precision_bits)
        deficit_iv = RationalInterval(2 * pi_iv.lo - hi_sum, 2 * pi_iv.hi - lo_sum)
    else:
        deficit_iv = hol_iv
    rot_mat = _compose_rotation_matrices(sectors)
    id_mat = ((Fraction(1), Fraction(0)), (Fraction(0), Fraction(1)))
    is_flat = bool(
        is_interior
        and rot_mat == id_mat
        and deficit_iv.contains(Fraction(0))
    )
    return HingeHolonomyReport(
        hinge=hinge,
        hinge_causal_character="timelike",
        is_interior=is_interior,
        incident_simplices=ordered,
        sector_invariants=sectors,
        total_lightcone_crossings=0,
        boost_matrix_2x2=None,
        rotation_matrix_2x2=rot_mat,
        holonomy_angle_enclosure=hol_iv,
        deficit_enclosure=deficit_iv,
        polynomial_flatness_residual=None,
        is_flat_certified=is_flat,
        authority_effect="None",
    )


@dataclass
class IntrinsicLorentzian4Complex:
    """Coordinate-free 4D Lorentzian simplicial complex from exact signed edge squares."""

    edge_squares: Dict[Tuple[int, int], Fraction]
    four_simplices: List[Tuple[int, int, int, int, int]]
    validate_signature: bool = True

    cells: Dict[int, List[Tuple[int, ...]]] = field(default_factory=dict, init=False)

    def __post_init__(self) -> None:
        self.rebuild_topology()

    def __eq__(self, other: object) -> bool:
        if type(self) is not type(other) or not isinstance(other, IntrinsicLorentzian4Complex):
            return False
        return (self.edge_squares, self.four_simplices, self.validate_signature) == (
            other.edge_squares,
            other.four_simplices,
            other.validate_signature,
        )

    @classmethod
    def from_edge_squares(
        cls,
        edge_squares: Mapping[tuple[int, int], int | Fraction],
        four_simplices: Sequence[Sequence[int]],
        *,
        validate_signature: bool = True,
    ) -> Result[IntrinsicLorentzian4Complex, DomainError]:
        """Construct an intrinsic 4D complex from signed squared intervals and gluing."""
        norm_res = _normalize_edge_squares(edge_squares)
        if isinstance(norm_res, Err):
            return norm_res
        norm_edges = norm_res.value
        simp_res = _validate_four_simplices(four_simplices, norm_edges)
        if isinstance(simp_res, Err):
            return simp_res
        simplices = simp_res.value
        if validate_signature:
            for simplex in simplices:
                sig_res = _classify_simplex_signature_norm(norm_edges, simplex)
                if isinstance(sig_res, Err):
                    return sig_res
                if not sig_res.value.is_lorentzian_1_3:
                    return Err(
                        DomainError(
                            "INVALID_LORENTZIAN_1_3_SIGNATURE",
                            f"Simplex {simplex} has inertia {sig_res.value.inertia}, "
                            "expected (1, 3, 0)",
                        ),
                        refusal=True,
                    )
        return Ok(
            cls(
                edge_squares=norm_edges,
                four_simplices=simplices,
                validate_signature=validate_signature,
            )
        )

    def rebuild_topology(self) -> None:
        """Rebuild downward-closed cell dictionaries from four_simplices."""
        self.cells = {0: [], 1: [], 2: [], 3: [], 4: []}
        canon_4 = sorted(set(self.four_simplices))
        self.four_simplices = canon_4
        self.cells[4] = list(canon_4)
        c3 = {
            tuple(sorted(s[:i] + s[i + 1 :]))
            for s in self.cells[4]
            for i in range(5)
        }
        self.cells[3] = sorted(c3)
        c2 = {
            tuple(sorted(s[:i] + s[i + 1 :]))
            for s in self.cells[3]
            for i in range(4)
        }
        self.cells[2] = sorted(c2)
        c1 = {
            tuple(sorted(s[:i] + s[i + 1 :]))
            for s in self.cells[2]
            for i in range(3)
        }
        self.cells[1] = sorted(c1)
        if self.cells[4]:
            verts = {(v,) for s in self.cells[4] for v in s}
        else:
            verts = {(v,) for e in self.edge_squares for v in e}
        self.cells[0] = sorted(verts)

    @property
    def num_vertices(self) -> int:
        return len(self.cells.get(0, []))

    @property
    def num_edges(self) -> int:
        return len(self.cells.get(1, []))

    @property
    def num_triangles(self) -> int:
        return len(self.cells.get(2, []))

    @property
    def num_faces(self) -> int:
        return self.num_triangles

    @property
    def num_tetrahedra(self) -> int:
        return len(self.cells.get(3, []))

    @property
    def num_four_simplices(self) -> int:
        return len(self.cells.get(4, []))

    def euler_characteristic(self) -> int:
        """Compute Euler characteristic chi = N_0 - N_1 + N_2 - N_3 + N_4."""
        return (
            self.num_vertices
            - self.num_edges
            + self.num_triangles
            - self.num_tetrahedra
            + self.num_four_simplices
        )

    def edge_squared_interval(self, edge: Tuple[int, int]) -> Fraction:
        """Return exact signed squared interval s_e^2 for edge (u, v)."""
        u, v = edge
        if u == v:
            return Fraction(0)
        return self.edge_squares[canonical_edge(u, v)]

    def is_spacelike(self, edge: Tuple[int, int]) -> bool:
        """Return True iff s_e^2 > 0."""
        return self.edge_squared_interval(edge) > 0

    def is_timelike(self, edge: Tuple[int, int]) -> bool:
        """Return True iff s_e^2 < 0."""
        return self.edge_squared_interval(edge) < 0

    def is_null(self, edge: Tuple[int, int]) -> bool:
        """Return True iff s_e^2 == 0."""
        return self.edge_squared_interval(edge) == 0

    def edge_signature_counts(self) -> Dict[str, int]:
        """Count edges by Lorentzian signature category."""
        counts = {"spacelike": 0, "timelike": 0, "null": 0}
        for edge in self.cells.get(1, []):
            pair = (edge[0], edge[1])
            if self.is_spacelike(pair):
                counts["spacelike"] += 1
            elif self.is_timelike(pair):
                counts["timelike"] += 1
            else:
                counts["null"] += 1
        return counts

    def boundary_matrix_exact(self, k: int) -> tuple[tuple[int, ...], ...]:
        """Assemble exact integer boundary matrix partial_k: C_k -> C_{k-1}."""
        simplices_k = self.cells.get(k, [])
        simplices_km1 = self.cells.get(k - 1, [])
        num_k = len(simplices_k)
        num_km1 = len(simplices_km1)
        if num_k == 0 or num_km1 == 0:
            return tuple((0,) * num_k for _ in range(num_km1))
        face_index = {face: idx for idx, face in enumerate(simplices_km1)}
        rows = [[0] * num_k for _ in range(num_km1)]
        for col_j, cell in enumerate(simplices_k):
            for i in range(len(cell)):
                face = tuple(sorted(cell[:i] + cell[i + 1 :]))
                if face in face_index:
                    rows[face_index[face]][col_j] += (-1) ** i
        return tuple(tuple(r) for r in rows)

    def coboundary_matrix_exact(self, k: int) -> tuple[tuple[int, ...], ...]:
        """Assemble exact integer coboundary matrix d_k = (partial_{k+1})^T."""
        b_kp1 = self.boundary_matrix_exact(k + 1)
        if not b_kp1:
            return ()
        num_cols = len(b_kp1[0])
        return tuple(tuple(b_kp1[r][c] for r in range(len(b_kp1))) for c in range(num_cols))

    def verify_nilpotency(self, k: int) -> bool:
        """Verify partial_{k-1} o partial_k == 0 exactly over integers."""
        b_k = self.boundary_matrix_exact(k)
        b_km1 = self.boundary_matrix_exact(k - 1)
        if not b_km1 or not b_k or len(b_k[0]) == 0:
            return True
        for row in b_km1:
            for col_idx in range(len(b_k[0])):
                total = sum(row[m] * b_k[m][col_idx] for m in range(len(b_k)))
                if total != 0:
                    return False
        return True

    def boundary_tetrahedra(self) -> Set[Tuple[int, ...]]:
        """Identify boundary 3-simplices that belong to exactly one 4-simplex."""
        tetra_counts: Dict[Tuple[int, ...], int] = {}
        for s in self.cells.get(4, []):
            for i in range(5):
                t = tuple(sorted(s[:i] + s[i + 1 :]))
                tetra_counts[t] = tetra_counts.get(t, 0) + 1
        return {t for t, count in tetra_counts.items() if count == 1}

    def is_interior_hinge(self, triangle: Sequence[int]) -> bool:
        """Return True iff triangle lies in cells[2] and has no boundary tetrahedron."""
        if (
            not isinstance(triangle, (tuple, list))
            or len(triangle) != 3
            or not all(_is_plain_int(v) for v in triangle)
        ):
            return False
        hinge = tuple(sorted(triangle))
        if hinge not in self.cells.get(2, []):
            return False
        boundary_tets = self.boundary_tetrahedra()
        incident_tets = [t for t in self.cells.get(3, []) if set(hinge).issubset(t)]
        return bool(incident_tets) and all(t not in boundary_tets for t in incident_tets)

    def cayley_menger_det(self, vertices: Sequence[int]) -> Result[Fraction, DomainError]:
        """Compute exact bordered Cayley-Menger determinant for vertices."""
        return cayley_menger_det(self.edge_squares, vertices)

    def classify_simplex(
        self,
        vertices: Sequence[int],
    ) -> Result[SimplexSignatureReport, DomainError]:
        """Classify a sub-simplex using Cayley-Menger and Sylvester inertia."""
        return classify_simplex_signature(self.edge_squares, vertices)

    def classify_hinge(
        self,
        triangle: Sequence[int],
    ) -> Result[Literal["spacelike", "timelike", "null"], DomainError]:
        """Classify a 2-face hinge as spacelike, timelike, or null."""
        return classify_hinge_causal_character(self.edge_squares, triangle)

    def dihedral_invariant(
        self,
        four_simplex: Sequence[int],
        triangle: Sequence[int],
    ) -> Result[DihedralInvariant, DomainError]:
        """Compute exact normal-plane dihedral invariant for a hinge inside a 4-simplex."""
        return compute_dihedral_invariant(self.edge_squares, four_simplex, triangle)

    def hinge_boost_holonomy(
        self,
        triangle: Sequence[int],
        *,
        precision_bits: int = 80,
    ) -> Result[HingeHolonomyReport, DomainError]:
        """Compute intrinsic dihedral holonomy and deficit enclosure around a 2-face hinge."""
        bits_res = _validate_precision_bits(precision_bits)
        if isinstance(bits_res, Err):
            return bits_res
        bits = bits_res.value
        norm_res = _normalize_edge_squares(self.edge_squares)
        if isinstance(norm_res, Err):
            return norm_res
        norm_edges = norm_res.value
        if (
            not isinstance(triangle, (tuple, list))
            or len(triangle) != 3
            or not all(_is_plain_int(v) for v in triangle)
            or len(set(triangle)) != 3
        ):
            return Err(
                DomainError("INVALID_HINGE", "Triangle must have 3 distinct ints"),
                refusal=True,
            )
        hinge = cast(tuple[int, int, int], tuple(sorted(triangle)))
        if hinge not in self.cells.get(2, []):
            return Err(
                DomainError("HINGE_NOT_IN_COMPLEX", f"Triangle {hinge} not in complex"),
                refusal=True,
            )
        incident = [
            cast(tuple[int, int, int, int, int], s)
            for s in self.cells[4]
            if set(hinge).issubset(s)
        ]
        ordered = _order_star_simplices(hinge, incident)
        sectors: list[DihedralInvariant] = []
        for simplex in ordered:
            inv_res = _compute_dihedral_invariant_norm(norm_edges, simplex, hinge)
            if isinstance(inv_res, Err):
                return inv_res
            sectors.append(inv_res.value)
        if sectors[0].hinge_causal_character == "null":
            return Err(
                DomainError("NULL_HINGE_REFUSAL", f"Holonomy undefined on null hinge {hinge}"),
                refusal=True,
            )
        is_interior = self.is_interior_hinge(hinge)
        if sectors[0].hinge_causal_character == "spacelike":
            return Ok(
                _spacelike_holonomy_summary(
                    hinge, is_interior, ordered, tuple(sectors), bits
                )
            )
        return Ok(
            _timelike_holonomy_summary(
                hinge, is_interior, ordered, tuple(sectors), bits
            )
        )

    def deficit_angle(
        self,
        triangle: Sequence[int],
        *,
        precision_bits: int = 80,
    ) -> Result[RationalInterval, DomainError]:
        """Compute exact rational enclosure of the Regge deficit angle around a 2-face hinge."""
        bits_res = _validate_precision_bits(precision_bits)
        if isinstance(bits_res, Err):
            return bits_res
        hol_res = self.hinge_boost_holonomy(triangle, precision_bits=bits_res.value)
        if isinstance(hol_res, Err):
            return hol_res
        return Ok(hol_res.value.deficit_enclosure)

    def stellar_subdivide(
        self,
        simplex_idx: int,
    ) -> Result[Tuple[int, List[Tuple[int, ...]]], DomainError]:
        """Perform coordinate-free 1-to-5 stellar subdivision with exact barycentric intervals."""
        if not _is_plain_int(simplex_idx):
            return Err(
                DomainError("INVALID_SIMPLEX_INDEX", f"Simplex index {simplex_idx!r} must be int"),
                refusal=True,
            )
        if simplex_idx < 0 or simplex_idx >= self.num_four_simplices:
            return Err(
                DomainError(
                    "SIMPLEX_INDEX_OUT_OF_RANGE",
                    f"Simplex index {simplex_idx} out of range [0, {self.num_four_simplices})",
                ),
                refusal=True,
            )
        target = self.cells[4][simplex_idx]
        existing_verts = [v[0] for v in self.cells[0]]
        new_v_id = max(existing_verts) + 1 if existing_verts else 0
        s_total = sum(
            (self.edge_squared_interval((u, v)) for u, v in itertools.combinations(target, 2)),
            Fraction(0),
        )
        for v_i in target:
            s_i = sum(
                (self.edge_squared_interval((v_i, v_j)) for v_j in target if v_j != v_i),
                Fraction(0),
            )
            self.edge_squares[canonical_edge(new_v_id, v_i)] = s_i / 5 - s_total / 25
        new_four_simplices = [
            s for i, s in enumerate(self.four_simplices) if i != simplex_idx
        ]
        daughters: List[Tuple[int, ...]] = []
        for i in range(5):
            daughter = cast(
                Tuple[int, int, int, int, int],
                tuple(sorted(target[:i] + target[i + 1 :] + (new_v_id,))),
            )
            daughters.append(daughter)
            new_four_simplices.append(daughter)
        self.four_simplices = new_four_simplices
        self.rebuild_topology()
        return Ok((new_v_id, daughters))

    def bisect_edge(self, edge: Tuple[int, int]) -> Result[int, DomainError]:
        """Perform coordinate-free simplicial edge bisection with exact midpoint intervals."""
        if (
            not isinstance(edge, (tuple, list))
            or len(edge) != 2
            or not _is_plain_int(edge[0])
            or not _is_plain_int(edge[1])
        ):
            return Err(
                DomainError("INVALID_EDGE", f"Edge {edge!r} must be a 2-tuple of ints"),
                refusal=True,
            )
        u, v = canonical_edge(edge[0], edge[1])
        if (u, v) not in self.cells.get(1, []):
            return Err(
                DomainError(
                    "EDGE_NOT_IN_COMPLEX",
                    f"Edge ({u}, {v}) not present in simplicial complex",
                ),
                refusal=True,
            )
        existing_verts = [vert[0] for vert in self.cells[0]]
        new_v_id = max(existing_verts) + 1 if existing_verts else 0
        s_uv = self.edge_squared_interval((u, v))
        self.edge_squares[canonical_edge(new_v_id, u)] = s_uv / 4
        self.edge_squares[canonical_edge(new_v_id, v)] = s_uv / 4
        new_fours: List[Tuple[int, int, int, int, int]] = []
        for s in self.four_simplices:
            if u in s and v in s:
                for w in s:
                    if w not in (u, v):
                        s_mw = (
                            self.edge_squared_interval((u, w))
                            + self.edge_squared_interval((v, w))
                        ) / 2 - s_uv / 4
                        self.edge_squares[canonical_edge(new_v_id, w)] = s_mw
                s_set = set(s)
                s1 = cast(Tuple[int, int, int, int, int], tuple(sorted((s_set - {v}) | {new_v_id})))
                s2 = cast(Tuple[int, int, int, int, int], tuple(sorted((s_set - {u}) | {new_v_id})))
                new_fours.extend([s1, s2])
            else:
                new_fours.append(s)
        self.four_simplices = new_fours
        self.rebuild_topology()
        return Ok(new_v_id)


@dataclass
class Lorentzian4Complex:
    """Finite 4D Lorentzian simplicial complex (intrinsic edge-square or coordinate backed)."""

    vertices: Dict[int, np.ndarray] = field(default_factory=dict)
    four_simplices: List[Tuple[int, ...]] = field(default_factory=list)
    tol: float = 1e-10

    cells: Dict[int, List[Tuple[int, ...]]] = field(default_factory=dict, init=False)
    _boundary_cache: Dict[int, np.ndarray] = field(default_factory=dict, init=False)
    _intrinsic: IntrinsicLorentzian4Complex | None = field(
        default=None, init=False, repr=False
    )

    def __post_init__(self) -> None:
        self.rebuild_topology()

    @classmethod
    def _from_intrinsic(cls, intrinsic: IntrinsicLorentzian4Complex) -> Lorentzian4Complex:
        inst = cls(vertices={}, four_simplices=list(intrinsic.four_simplices))
        inst._intrinsic = intrinsic
        inst.rebuild_topology()
        return inst

    @classmethod
    def from_edge_squares(
        cls,
        edge_squares: Mapping[tuple[int, int], int | Fraction],
        four_simplices: Sequence[Sequence[int]],
        *,
        validate_signature: bool = True,
    ) -> Result[Lorentzian4Complex, DomainError]:
        """Construct a coordinate-free Lorentzian4Complex from exact signed edge squares."""
        return IntrinsicLorentzian4Complex.from_edge_squares(
            edge_squares,
            four_simplices,
            validate_signature=validate_signature,
        ).map(cls._from_intrinsic)

    def __eq__(self, other: object) -> bool:
        if type(self) is not type(other) or not isinstance(other, Lorentzian4Complex):
            return False
        if (self._intrinsic is None) != (other._intrinsic is None):
            return False
        if self._intrinsic is not None:
            return self._intrinsic == other._intrinsic
        if self.four_simplices != other.four_simplices or self.tol != other.tol:
            return False
        if set(self.vertices.keys()) != set(other.vertices.keys()):
            return False
        return all(
            np.array_equal(self.vertices[k], other.vertices[k])
            for k in self.vertices
        )

    def rebuild_topology(self) -> None:
        """Rebuild downward-closed cell dictionaries and clear operator caches."""
        self._boundary_cache.clear()
        if self._intrinsic is not None:
            self._intrinsic.rebuild_topology()
            self.four_simplices = list(self._intrinsic.four_simplices)
            self.cells = {k: list(v) for k, v in self._intrinsic.cells.items()}
            return

        self.cells = {0: [], 1: [], 2: [], 3: [], 4: []}

        canon_4 = sorted(list({tuple(sorted(s)) for s in self.four_simplices}))
        self.four_simplices = canon_4
        self.cells[4] = list(canon_4)

        c3 = {
            tuple(sorted(s[:i] + s[i + 1 :]))
            for s in self.cells[4]
            for i in range(5)
        }
        self.cells[3] = sorted(list(c3))

        c2 = {
            tuple(sorted(s[:i] + s[i + 1 :]))
            for s in self.cells[3]
            for i in range(4)
        }
        self.cells[2] = sorted(list(c2))

        c1 = {
            tuple(sorted(s[:i] + s[i + 1 :]))
            for s in self.cells[2]
            for i in range(3)
        }
        self.cells[1] = sorted(list(c1))

        self.cells[0] = sorted(list({(v,) for v in self.vertices.keys()}))

    @property
    def num_vertices(self) -> int:
        return len(self.cells.get(0, []))

    @property
    def num_edges(self) -> int:
        return len(self.cells.get(1, []))

    @property
    def num_triangles(self) -> int:
        return len(self.cells.get(2, []))

    @property
    def num_faces(self) -> int:
        return self.num_triangles

    @property
    def num_tetrahedra(self) -> int:
        return len(self.cells.get(3, []))

    @property
    def num_four_simplices(self) -> int:
        return len(self.cells.get(4, []))

    def euler_characteristic(self) -> int:
        """Compute Euler characteristic chi = N_0 - N_1 + N_2 - N_3 + N_4."""
        return (
            self.num_vertices
            - self.num_edges
            + self.num_triangles
            - self.num_tetrahedra
            + self.num_four_simplices
        )

    def edge_vector(self, edge: Tuple[int, int]) -> np.ndarray:
        """Displacement 4-vector Delta x = x_v - x_u."""
        u, v = edge
        return np.asarray(self.vertices[v] - self.vertices[u], dtype=float)

    def edge_squared_interval(self, edge: Tuple[int, int]) -> float | Fraction:
        """Compute Lorentzian invariant interval s_e^2 = -(Delta t)^2 + |Delta x|^2."""
        if self._intrinsic is not None:
            return self._intrinsic.edge_squared_interval(edge)
        dx = self.edge_vector(edge)
        dt2 = float(dx[0] ** 2)
        dr2 = float(np.sum(dx[1:] ** 2))
        return dr2 - dt2

    def is_spacelike(self, edge: Tuple[int, int]) -> bool:
        """True if edge interval is spacelike: s_e^2 > tol (or > 0 in intrinsic mode)."""
        if self._intrinsic is not None:
            return self._intrinsic.is_spacelike(edge)
        return float(self.edge_squared_interval(edge)) > self.tol

    def is_timelike(self, edge: Tuple[int, int]) -> bool:
        """True if edge interval is timelike: s_e^2 < -tol (or < 0 in intrinsic mode)."""
        if self._intrinsic is not None:
            return self._intrinsic.is_timelike(edge)
        return float(self.edge_squared_interval(edge)) < -self.tol

    def is_null(self, edge: Tuple[int, int]) -> bool:
        """True if edge interval is null/lightlike."""
        if self._intrinsic is not None:
            return self._intrinsic.is_null(edge)
        return abs(float(self.edge_squared_interval(edge))) <= self.tol

    def edge_signature_counts(self) -> Dict[str, int]:
        """Count edges by Lorentzian signature category."""
        if self._intrinsic is not None:
            return self._intrinsic.edge_signature_counts()
        counts = {"spacelike": 0, "timelike": 0, "null": 0}
        for edge in self.cells.get(1, []):
            pair = (edge[0], edge[1])
            if self.is_spacelike(pair):
                counts["spacelike"] += 1
            elif self.is_timelike(pair):
                counts["timelike"] += 1
            else:
                counts["null"] += 1
        return counts

    def boundary_matrix(self, k: int) -> np.ndarray:
        """Assemble boundary operator matrix partial_k: C_k -> C_{k-1}."""
        if not _is_plain_int(k):
            raise ValueError(f"Simplex dimension k must be an int, got {k!r}")
        if k in self._boundary_cache:
            return self._boundary_cache[k]

        if self._intrinsic is not None:
            num_k = len(self._intrinsic.cells.get(k, []))
            num_km1 = 0 if k == 0 else len(self._intrinsic.cells.get(k - 1, []))
            b_exact = self._intrinsic.boundary_matrix_exact(k)
            if not b_exact or num_k == 0 or num_km1 == 0:
                mat = np.zeros((num_km1, num_k), dtype=float)
            else:
                mat = np.array(b_exact, dtype=float)
            self._boundary_cache[k] = mat
            return mat

        simplices_k = self.cells.get(k, [])
        simplices_km1 = self.cells.get(k - 1, [])
        num_k = len(simplices_k)
        num_km1 = len(simplices_km1)

        if num_k == 0 or num_km1 == 0:
            mat = np.zeros((num_km1, num_k), dtype=float)
            self._boundary_cache[k] = mat
            return mat

        face_index = {face: idx for idx, face in enumerate(simplices_km1)}
        mat = np.zeros((num_km1, num_k), dtype=float)

        for col_j, cell in enumerate(simplices_k):
            for i in range(len(cell)):
                face = tuple(sorted(cell[:i] + cell[i + 1 :]))
                sign = (-1) ** i
                if face in face_index:
                    row_i = face_index[face]
                    mat[row_i, col_j] += sign

        self._boundary_cache[k] = mat
        return mat

    def coboundary_matrix(self, k: int) -> np.ndarray:
        """Assemble coboundary operator matrix d_k = (partial_{k+1})^T: C^k -> C^{k+1}."""
        if not _is_plain_int(k):
            raise ValueError(f"Simplex dimension k must be an int, got {k!r}")
        return self.boundary_matrix(k + 1).T

    def verify_nilpotency(self, k: int) -> bool:
        """Verify partial_{k-1} o partial_k == 0 and d_k o d_{k-1} == 0."""
        if self._intrinsic is not None:
            return self._intrinsic.verify_nilpotency(k)
        b_k = self.boundary_matrix(k)
        b_km1 = self.boundary_matrix(k - 1)
        if b_km1.shape[0] == 0 or b_k.shape[1] == 0:
            return True
        prod = b_km1 @ b_k
        return bool(np.allclose(prod, 0.0, atol=1e-12))

    def boundary_tetrahedra(self) -> Set[Tuple[int, ...]]:
        """Identify boundary 3-simplices that belong to exactly one 4-simplex."""
        if self._intrinsic is not None:
            return self._intrinsic.boundary_tetrahedra()
        tetra_counts: Dict[Tuple[int, ...], int] = {}
        for s in self.cells.get(4, []):
            for i in range(5):
                t = tuple(sorted(s[:i] + s[i + 1 :]))
                tetra_counts[t] = tetra_counts.get(t, 0) + 1
        return {t for t, count in tetra_counts.items() if count == 1}

    def is_interior_hinge(self, triangle: Sequence[int]) -> bool:
        """Return True iff triangle is an interior 2-face hinge."""
        if self._intrinsic is not None:
            return self._intrinsic.is_interior_hinge(triangle)
        hinge = tuple(sorted(triangle))
        if len(hinge) != 3 or hinge not in self.cells.get(2, []):
            return False
        boundary_tets = self.boundary_tetrahedra()
        incident_tets = [t for t in self.cells.get(3, []) if set(hinge).issubset(t)]
        return bool(incident_tets) and all(t not in boundary_tets for t in incident_tets)

    def cayley_menger_det(self, vertices: Sequence[int]) -> Result[Fraction, DomainError]:
        """Compute exact Cayley-Menger determinant when backed by intrinsic edge squares."""
        if self._intrinsic is None:
            return Err(
                DomainError("NO_INTRINSIC_EDGE_SQUARES", "Complex is coordinate-backed"),
                refusal=True,
            )
        return self._intrinsic.cayley_menger_det(vertices)

    def classify_hinge(
        self,
        triangle: Sequence[int],
    ) -> Result[Literal["spacelike", "timelike", "null"], DomainError]:
        """Classify a 2-face hinge when backed by intrinsic edge squares."""
        if self._intrinsic is None:
            return Err(
                DomainError("NO_INTRINSIC_EDGE_SQUARES", "Complex is coordinate-backed"),
                refusal=True,
            )
        return self._intrinsic.classify_hinge(triangle)

    def hinge_boost_holonomy(
        self,
        triangle: Sequence[int],
        *,
        precision_bits: int = 80,
    ) -> Result[HingeHolonomyReport, DomainError]:
        """Compute intrinsic dihedral holonomy around a 2-face hinge."""
        bits_res = _validate_precision_bits(precision_bits)
        if isinstance(bits_res, Err):
            return bits_res
        if self._intrinsic is None:
            return Err(
                DomainError("NO_INTRINSIC_EDGE_SQUARES", "Complex is coordinate-backed"),
                refusal=True,
            )
        return self._intrinsic.hinge_boost_holonomy(triangle, precision_bits=bits_res.value)

    def deficit_angle(
        self,
        triangle: Sequence[int],
        *,
        precision_bits: int = 80,
    ) -> Result[RationalInterval, DomainError]:
        """Compute exact rational enclosure of the Regge deficit angle around a 2-face hinge."""
        bits_res = _validate_precision_bits(precision_bits)
        if isinstance(bits_res, Err):
            return bits_res
        if self._intrinsic is None:
            return Err(
                DomainError("NO_INTRINSIC_EDGE_SQUARES", "Complex is coordinate-backed"),
                refusal=True,
            )
        return self._intrinsic.deficit_angle(triangle, precision_bits=bits_res.value)

    def bianchi_flux(self, curvature_2cochain: np.ndarray) -> np.ndarray:
        """Evaluate discrete Bianchi 3-flux: d_2 omega_R on tetrahedra C_3."""
        d2 = self.coboundary_matrix(2)
        curvature_2cochain = np.asarray(curvature_2cochain, dtype=float).flatten()
        if len(curvature_2cochain) != self.num_triangles:
            raise ValueError(
                f"Curvature cochain length ({len(curvature_2cochain)}) must match "
                f"triangles ({self.num_triangles})"
            )
        return np.asarray(d2 @ curvature_2cochain, dtype=float)

    def verify_bianchi_identity(self, curvature_2cochain: np.ndarray) -> Dict[str, Any]:
        """Check d_2 omega_R == 0 within tol and return residual norms."""
        flux = self.bianchi_flux(curvature_2cochain)
        l1_norm = float(np.sum(np.abs(flux)))
        linf_norm = float(np.max(np.abs(flux))) if len(flux) > 0 else 0.0
        return {
            "is_satisfied": linf_norm < self.tol,
            "total_l1_flux": l1_norm,
            "max_linf_flux": linf_norm,
            "authority_effect": "None",
        }

    def stellar_subdivide(self, simplex_idx: int) -> Tuple[int, List[Tuple[int, ...]]]:
        """Perform 1-to-5 stellar subdivision (Pachner move 1 -> 5) on a 4-simplex."""
        if not _is_plain_int(simplex_idx):
            raise ValueError(f"Simplex index {simplex_idx!r} must be an int")
        if self._intrinsic is not None:
            res = self._intrinsic.stellar_subdivide(simplex_idx)
            if isinstance(res, Err):
                if res.error.code == "SIMPLEX_INDEX_OUT_OF_RANGE":
                    raise IndexError(res.error.message)
                raise ValueError(res.error.message)
            self.rebuild_topology()
            return res.value

        if simplex_idx < 0 or simplex_idx >= self.num_four_simplices:
            raise IndexError(
                f"Simplex index {simplex_idx} out of range [0, {self.num_four_simplices})"
            )

        target = self.cells[4][simplex_idx]
        new_v_id = max(self.vertices.keys()) + 1 if self.vertices else 0
        target_coords = [self.vertices[v] for v in target]
        self.vertices[new_v_id] = np.mean(target_coords, axis=0)

        new_four_simplices = [
            s for i, s in enumerate(self.four_simplices) if i != simplex_idx
        ]
        daughters = []
        for i in range(5):
            daughter = tuple(sorted(target[:i] + target[i + 1 :] + (new_v_id,)))
            daughters.append(daughter)
            new_four_simplices.append(daughter)

        self.four_simplices = new_four_simplices
        self.rebuild_topology()
        return new_v_id, daughters

    def bisect_edge(self, edge: Tuple[int, int]) -> int:
        """Perform simplicial edge bisection on target edge e = (u, v)."""
        if (
            not isinstance(edge, (tuple, list))
            or len(edge) != 2
            or not _is_plain_int(edge[0])
            or not _is_plain_int(edge[1])
        ):
            raise ValueError(f"Edge {edge!r} must be a 2-tuple of ints")
        if self._intrinsic is not None:
            res = self._intrinsic.bisect_edge(edge)
            if isinstance(res, Err):
                raise ValueError(res.error.message)
            self.rebuild_topology()
            return res.value

        u, v = sorted(edge)
        if (u, v) not in self.cells.get(1, []):
            raise ValueError(f"Edge ({u}, {v}) not present in simplicial complex")

        new_v_id = max(self.vertices.keys()) + 1 if self.vertices else 0
        self.vertices[new_v_id] = 0.5 * (self.vertices[u] + self.vertices[v])

        new_fours = []
        for s in self.four_simplices:
            if u in s and v in s:
                s_set = set(s)
                s1 = tuple(sorted((s_set - {v}) | {new_v_id}))
                s2 = tuple(sorted((s_set - {u}) | {new_v_id}))
                new_fours.extend([s1, s2])
            else:
                new_fours.append(s)

        self.four_simplices = new_fours
        self.rebuild_topology()
        return new_v_id


def build_canonical_lorentzian_4simplex(
    t_span: float = 2.0,
    spatial_scale: float = 1.0,
) -> Lorentzian4Complex:
    """Build a single 4-simplex with mixed timelike and spacelike edges in R^{1,3}."""
    vertices = {
        0: np.array([0.0, 0.0, 0.0, 0.0]),
        1: np.array([0.5 * t_span, spatial_scale, 0.0, 0.0]),
        2: np.array([0.5 * t_span, 0.0, spatial_scale, 0.0]),
        3: np.array([0.5 * t_span, 0.0, 0.0, spatial_scale]),
        4: np.array([t_span, 0.0, 0.0, 0.0]),
    }
    return Lorentzian4Complex(vertices=vertices, four_simplices=[(0, 1, 2, 3, 4)])


def build_two_adjacent_lorentzian_4simplices(
    t_span: float = 2.0,
    spatial_scale: float = 1.0,
) -> Lorentzian4Complex:
    """Build two 4-simplices glued along a common boundary tetrahedron."""
    vertices = {
        0: np.array([0.0, 0.0, 0.0, 0.0]),
        1: np.array([0.5 * t_span, spatial_scale, 0.0, 0.0]),
        2: np.array([0.5 * t_span, 0.0, spatial_scale, 0.0]),
        3: np.array([0.5 * t_span, 0.0, 0.0, spatial_scale]),
        4: np.array([t_span, 0.0, 0.0, 0.0]),
        5: np.array([0.5 * t_span, -spatial_scale, -spatial_scale, -spatial_scale]),
    }
    return Lorentzian4Complex(
        vertices=vertices,
        four_simplices=[(0, 1, 2, 3, 4), (1, 2, 3, 4, 5)],
    )


__all__ = [
    "DihedralInvariant",
    "HingeHolonomyReport",
    "IntrinsicLorentzian4Complex",
    "Lorentzian4Complex",
    "RationalInterval",
    "SimplexSignatureReport",
    "build_canonical_lorentzian_4simplex",
    "build_two_adjacent_lorentzian_4simplices",
    "canonical_edge",
    "cayley_menger_det",
    "cayley_menger_matrix",
    "classify_hinge_causal_character",
    "classify_simplex_signature",
    "coerce_exact_interval",
    "compute_dihedral_invariant",
    "exact_det",
    "gram_sylvester_inertia",
    "simplex_gram_matrix",
]
