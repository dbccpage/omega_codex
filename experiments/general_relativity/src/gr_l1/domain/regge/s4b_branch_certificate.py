"""Interval certificate for the S4b Lorentzian branch and spin sheet.

The 24-pentachoron incidence and the affine interior edge match the Chalmers
pilot. Gram determinants and leading minors are exact polynomials in that
edge's offset. A closed interval is regular when those polynomials do not
vanish on it. Spin readouts on the interval use outward square-root
enclosures. AuthorityEffect: None. This does not discharge OWE-10710.
"""

from __future__ import annotations

from dataclasses import dataclass
from fractions import Fraction
from itertools import combinations
from math import isqrt
from typing import Sequence, cast

from gr_l1.domain.regge.lorentzian_regge import (
    IntrinsicLorentzian4Complex,
    classify_simplex_signature,
    compute_dihedral_invariant,
)
from gr_l1.domain.regge.metric_returns import (
    compare_metric_return_reversal,
    exact_metric_returns,
)
from gr_l1.domain.result import DomainError, Err, Ok, Result

A, B, HI_B = 6, 7, 15
EDGE = (A, HI_B)
HINGE = (A, B, HI_B)
SQRT_BITS = 96


Poly = tuple[Fraction, ...]


def _trim(poly: Sequence[Fraction]) -> Poly:
    out = list(poly)
    while len(out) > 1 and out[-1] == 0:
        out.pop()
    return tuple(out) if out else (Fraction(0),)


def _padd(left: Poly, right: Poly) -> Poly:
    width = max(len(left), len(right))
    return _trim(
        [
            (left[i] if i < len(left) else Fraction(0))
            + (right[i] if i < len(right) else Fraction(0))
            for i in range(width)
        ]
    )


def _pneg(poly: Poly) -> Poly:
    return _trim([-coeff for coeff in poly])


def _psub(left: Poly, right: Poly) -> Poly:
    return _padd(left, _pneg(right))


def _pscale(poly: Poly, scalar: Fraction) -> Poly:
    return _trim([coeff * scalar for coeff in poly])


def _pmul(left: Poly, right: Poly) -> Poly:
    if left == (Fraction(0),) or right == (Fraction(0),):
        return (Fraction(0),)
    acc = [Fraction(0)] * (len(left) + len(right) - 1)
    for i, left_coeff in enumerate(left):
        for j, right_coeff in enumerate(right):
            acc[i + j] += left_coeff * right_coeff
    return _trim(acc)


def _peval(poly: Poly, point: Fraction) -> Fraction:
    acc = Fraction(0)
    for coeff in reversed(poly):
        acc = acc * point + coeff
    return acc


def _pdiv(numer: Poly, denom: Poly) -> tuple[Poly, Poly]:
    numer_work = list(_trim(numer))
    denom_work = list(_trim(denom))
    if denom_work == [Fraction(0)]:
        raise ValueError("polynomial divisor is zero")
    if len(numer_work) < len(denom_work):
        return (Fraction(0),), _trim(numer_work)
    quot = [Fraction(0)] * (len(numer_work) - len(denom_work) + 1)
    while len(numer_work) >= len(denom_work) and numer_work != [Fraction(0)]:
        factor = numer_work[-1] / denom_work[-1]
        shift = len(numer_work) - len(denom_work)
        quot[shift] += factor
        for i, coeff in enumerate(denom_work):
            numer_work[i + shift] -= factor * coeff
        while len(numer_work) > 1 and numer_work[-1] == 0:
            numer_work.pop()
    return _trim(quot), _trim(numer_work)


def _derivative(poly: Poly) -> Poly:
    return _trim([coeff * i for i, coeff in enumerate(poly) if i > 0])


def _sturm(poly: Poly) -> list[Poly]:
    first = _trim(poly)
    second = _derivative(first)
    seq = [first]
    if second == (Fraction(0),):
        return seq
    seq.append(second)
    while True:
        _, remainder = _pdiv(seq[-2], seq[-1])
        if remainder == (Fraction(0),):
            return seq
        seq.append(_pneg(remainder))


def _sign_changes(seq: Sequence[Poly], point: Fraction) -> int:
    previous = 0
    changes = 0
    for poly in seq:
        value = _peval(poly, point)
        if value == 0:
            continue
        sign = 1 if value > 0 else -1
        if previous and sign != previous:
            changes += 1
        previous = sign
    return changes


def vanishes_on_closed_interval(poly: Poly, lo: Fraction, hi: Fraction) -> bool:
    """Exact Sturm test. True when the polynomial is identically zero or has a root."""
    reduced = _trim(poly)
    if reduced == (Fraction(0),):
        return True
    if _peval(reduced, lo) == 0 or _peval(reduced, hi) == 0:
        return True
    sequence = _sturm(reduced)
    return _sign_changes(sequence, lo) != _sign_changes(sequence, hi)


def strict_sign(poly: Poly, lo: Fraction, hi: Fraction) -> int:
    if vanishes_on_closed_interval(poly, lo, hi):
        return 0
    value = _peval(poly, lo)
    return 1 if value > 0 else -1


def _pdet(rows: Sequence[Sequence[Poly]]) -> Poly:
    size = len(rows)
    if size == 1:
        return rows[0][0]
    acc: Poly = (Fraction(0),)
    for col, entry in enumerate(rows[0]):
        minor = [list(row[:col]) + list(row[col + 1 :]) for row in rows[1:]]
        term = _pmul(entry, _pdet(minor))
        acc = _padd(acc, term) if col % 2 == 0 else _psub(acc, term)
    return acc


def cells() -> tuple[tuple[int, ...], ...]:
    result = []
    for sector in range(6):
        lo, hi = sorted((sector, (sector + 1) % 6))
        sites = (lo, hi, A, B)
        for cut in range(4):
            result.append(sites[: cut + 1] + tuple(8 + vertex for vertex in sites[cut:]))
    return tuple(result)


def edge_table(offset: Fraction) -> dict[tuple[int, int], Fraction]:
    links = (Fraction(4, 5), Fraction(2, 5), Fraction(2))
    table: dict[tuple[int, int], Fraction] = {}
    for simplex in cells():
        for u, v in combinations(simplex, 2):
            time_u, label_u = divmod(u, 8)
            time_v, label_v = divmod(v, 8)
            if label_u == label_v or (label_u >= A and label_v >= A):
                radial = Fraction(0)
            elif label_u < A and label_v < A and (label_u - label_v) % 6 in (1, 5):
                link = 5 if {label_u, label_v} == {0, 5} else min(label_u, label_v)
                radial = links[link % 3]
            else:
                radial = Fraction(1)
            table[u, v] = (
                radial
                + ((label_u == B) - (label_v == B)) ** 2
                - 4 * (time_u - time_v) ** 2
            )
    table[EDGE] += offset
    return table


def _affine_squares() -> dict[tuple[int, int], Poly]:
    base = edge_table(Fraction(0))
    squares: dict[tuple[int, int], Poly] = {edge: (value,) for edge, value in base.items()}
    squares[EDGE] = (base[EDGE], Fraction(1))
    return squares


def _square(squares: dict[tuple[int, int], Poly], u: int, v: int) -> Poly:
    if u == v:
        return (Fraction(0),)
    key = (u, v) if (u, v) in squares else (v, u)
    return squares[key]


def _gram(squares: dict[tuple[int, int], Poly], vertices: Sequence[int]) -> list[list[Poly]]:
    base, *rest = vertices
    half = Fraction(1, 2)
    rows: list[list[Poly]] = []
    for left in rest:
        row = []
        for right in rest:
            entry = _psub(
                _padd(_square(squares, base, left), _square(squares, base, right)),
                _square(squares, left, right),
            )
            row.append(_pscale(entry, half))
        rows.append(row)
    return rows


def _schur_numerators(
    gram: Sequence[Sequence[Poly]],
) -> tuple[Poly, Poly, Poly, Poly]:
    g00, g01, g11 = gram[0][0], gram[0][1], gram[1][1]
    det_t = _psub(_pmul(g00, g11), _pmul(g01, g01))
    nums: list[Poly] = []
    for row, col in ((2, 2), (2, 3), (3, 3)):
        ur, vr = gram[0][row], gram[1][row]
        uc, vc = gram[0][col], gram[1][col]
        left = _pmul(ur, _psub(_pmul(uc, g11), _pmul(vc, g01)))
        right = _pmul(vr, _psub(_pmul(g00, vc), _pmul(g01, uc)))
        numer = _psub(_pmul(gram[row][col], det_t), _padd(left, right))
        nums.append(numer)
    return det_t, nums[0], nums[1], nums[2]


def _projected_cosine(c0: Fraction) -> tuple[Poly, Poly]:
    numer = _trim((16 * c0, Fraction(0), c0 + 1))
    denom = _trim((Fraction(16), Fraction(0), Fraction(2)))
    return numer, denom


def _sqrt_outward(value: Fraction, bits: int = SQRT_BITS) -> tuple[Fraction, Fraction]:
    if value < 0:
        raise ValueError("square root of a negative value")
    if value == 0:
        return Fraction(0), Fraction(0)
    root_n, root_d = isqrt(value.numerator), isqrt(value.denominator)
    if root_n * root_n == value.numerator and root_d * root_d == value.denominator:
        exact = Fraction(root_n, root_d)
        return exact, exact
    unit = 1 << bits
    floored = isqrt((value.numerator * unit * unit) // value.denominator)
    if floored * floored * value.denominator == value.numerator * unit * unit:
        exact = Fraction(floored, unit)
        return exact, exact
    return Fraction(floored, unit), Fraction(floored + 1, unit)


@dataclass(frozen=True)
class ComplexInterval:
    re_lo: Fraction
    re_hi: Fraction
    im_lo: Fraction
    im_hi: Fraction

    def scale_imag_sign(self, sign: int) -> ComplexInterval:
        if sign == 1:
            return self
        return ComplexInterval(self.re_lo, self.re_hi, -self.im_hi, -self.im_lo)

    def mul(self, other: ComplexInterval) -> ComplexInterval:
        real_bounds = [
            self.re_lo * other.re_lo,
            self.re_lo * other.re_hi,
            self.re_hi * other.re_lo,
            self.re_hi * other.re_hi,
        ]
        imag_cross = [
            self.im_lo * other.im_lo,
            self.im_lo * other.im_hi,
            self.im_hi * other.im_lo,
            self.im_hi * other.im_hi,
        ]
        real = [
            left - right
            for left in real_bounds
            for right in (min(imag_cross), max(imag_cross))
        ]
        left_imag = [
            self.re_lo * other.im_lo,
            self.re_lo * other.im_hi,
            self.re_hi * other.im_lo,
            self.re_hi * other.im_hi,
        ]
        right_imag = [
            self.im_lo * other.re_lo,
            self.im_lo * other.re_hi,
            self.im_hi * other.re_lo,
            self.im_hi * other.re_hi,
        ]
        imag = [
            left + right
            for left in (min(left_imag), max(left_imag))
            for right in (min(right_imag), max(right_imag))
        ]
        return ComplexInterval(min(real), max(real), min(imag), max(imag))


def _cosine_on_interval(c0: Fraction, lo: Fraction, hi: Fraction) -> tuple[Fraction, Fraction]:
    numer, denom = _projected_cosine(c0)

    def at(point: Fraction) -> Fraction:
        return _peval(numer, point) / _peval(denom, point)

    left, right = at(lo), at(hi)
    return (left, right) if left <= right else (right, left)


def _short_arc_factor(cosine: tuple[Fraction, Fraction]) -> ComplexInterval:
    c_lo, c_hi = cosine
    a_lo, _ = _sqrt_outward((1 + c_lo) / 2)
    _, a_hi = _sqrt_outward((1 + c_hi) / 2)
    b_lo, _ = _sqrt_outward((1 - c_hi) / 2)
    _, b_hi = _sqrt_outward((1 - c_lo) / 2)
    return ComplexInterval(a_lo, a_hi, -b_hi, -b_lo)


def _spin_product(lo: Fraction, hi: Fraction, *, flip_first: bool) -> ComplexInterval:
    value = ComplexInterval(Fraction(1), Fraction(1), Fraction(0), Fraction(0))
    for sector in range(6):
        c0 = (Fraction(3, 5), Fraction(4, 5), Fraction(0))[sector % 3]
        factor = _short_arc_factor(_cosine_on_interval(c0, lo, hi))
        if flip_first and sector == 0:
            factor = factor.scale_imag_sign(-1).scale_imag_sign(1)
            factor = ComplexInterval(-factor.re_hi, -factor.re_lo, -factor.im_hi, -factor.im_lo)
        value = value.mul(factor)
    return value


def _readout(spin: ComplexInterval, *, opposite: bool) -> tuple[Fraction, Fraction]:
    real = (-spin.re_hi, -spin.re_lo) if opposite else (spin.re_lo, spin.re_hi)
    return 2 + 2 * real[0], 2 + 2 * real[1]


def _intervals_disjoint(left: tuple[Fraction, Fraction], right: tuple[Fraction, Fraction]) -> bool:
    return left[1] < right[0] or right[1] < left[0]


def _excludes(spin: ComplexInterval, real: Fraction, imag: Fraction) -> bool:
    return spin.re_hi < real or spin.re_lo > real or spin.im_hi < imag or spin.im_lo > imag


def _mat_mul(left: list[list[Fraction]], right: list[list[Fraction]]) -> list[list[Fraction]]:
    return [
        [
            sum((left[row][k] * right[k][col] for k in range(2)), Fraction(0))
            for col in range(2)
        ]
        for row in range(2)
    ]


def _mat_transpose(matrix: list[list[Fraction]]) -> list[list[Fraction]]:
    return [list(col) for col in zip(*matrix, strict=True)]


def rational_return_controls() -> Result[dict[str, object], DomainError]:
    """Loop reversal and frame covariance for a rational return with U ≠ U⁻¹."""
    returns = exact_metric_returns()
    generic_raw = cast(list[list[str]], returns["generic_return_matrix"])
    generic = [[Fraction(entry) for entry in row] for row in generic_raw]
    forward = compare_metric_return_reversal(generic)
    if isinstance(forward, Err):
        return forward
    identity = compare_metric_return_reversal([[1, 0], [0, 1]])
    half_turn = compare_metric_return_reversal([[-1, 0], [0, -1]])
    if isinstance(identity, Err) or isinstance(half_turn, Err):
        failed = identity if isinstance(identity, Err) else half_turn
        return failed
    frame = [
        [Fraction(3, 5), Fraction(-4, 5)],
        [Fraction(4, 5), Fraction(3, 5)],
    ]
    conjugated = _mat_mul(_mat_mul(frame, generic), _mat_transpose(frame))
    conjugated_check = compare_metric_return_reversal(conjugated)
    if isinstance(conjugated_check, Err):
        return conjugated_check
    reversed_generic = cast(list[list[Fraction]], forward.value["reversed_matrix"])
    reversed_conj = _mat_mul(_mat_mul(frame, reversed_generic), _mat_transpose(frame))
    reversed_check = cast(list[list[Fraction]], conjugated_check.value["reversed_matrix"])
    covariance = reversed_conj == reversed_check
    forward_distinguishes = cast(bool, forward.value["distinguishes_reversal"])
    identity_distinguishes = cast(bool, identity.value["distinguishes_reversal"])
    half_turn_distinguishes = cast(bool, half_turn.value["distinguishes_reversal"])
    conjugated_distinguishes = cast(bool, conjugated_check.value["distinguishes_reversal"])
    return Ok(
        {
            "rational_return_distinguishes_reversal": forward_distinguishes,
            "identity_does_not_distinguish_reversal": not identity_distinguishes,
            "half_turn_does_not_distinguish_reversal": not half_turn_distinguishes,
            "conjugated_return_distinguishes_reversal": conjugated_distinguishes,
            "frame_covariance": covariance,
            "authority_effect": "None",
        }
    )


def _sample_complex(point: Fraction) -> Result[IntrinsicLorentzian4Complex, DomainError]:
    return IntrinsicLorentzian4Complex.from_edge_squares(edge_table(point), cells())


def _bind_library_gram(
    squares: dict[tuple[int, int], Poly],
    simplex: tuple[int, ...],
    point: Fraction,
) -> Result[None, DomainError]:
    gram = _gram(squares, simplex)
    minors = [_pdet([row[:k] for row in gram[:k]]) for k in range(1, len(gram) + 1)]
    report = classify_simplex_signature(edge_table(point), simplex)
    if isinstance(report, Err):
        return report
    for poly, library in zip(minors, report.value.leading_minors, strict=True):
        if _peval(poly, point) != library:
            return Err(
                DomainError(
                    "GRAM_LIBRARY_MISMATCH",
                    f"Polynomial Gram minor does not match classify_simplex_signature on {simplex}",
                ),
                refusal=True,
            )
    return Ok(None)


def _face_minor_signs(
    squares: dict[tuple[int, int], Poly],
    simplex: tuple[int, ...],
    lo: Fraction,
    hi: Fraction,
) -> Result[tuple[int, ...], DomainError]:
    gram = _gram(squares, simplex)
    signs: list[int] = []
    for size in range(1, len(gram) + 1):
        minor = _pdet([row[:size] for row in gram[:size]])
        sign = strict_sign(minor, lo, hi)
        if sign == 0:
            return Err(
                DomainError(
                    "DEGENERATE_GRAM_MINOR",
                    f"Leading minor {size} of {simplex} vanishes on [{lo}, {hi}]",
                ),
                refusal=True,
            )
        signs.append(sign)
    return Ok(tuple(signs))


def _spacelike_crossing_count(n_aa_s: int, n_ab_s: int, n_bb_s: int) -> int:
    if n_aa_s * n_bb_s <= 0:
        return 1
    aligned = (n_aa_s > 0 and n_ab_s > 0) or (n_aa_s < 0 and n_ab_s < 0)
    return 0 if aligned else 2


def _sector_branch(
    squares: dict[tuple[int, int], Poly],
    hinge: tuple[int, ...],
    simplex: tuple[int, ...],
    lo: Fraction,
    hi: Fraction,
    point: Fraction,
) -> Result[tuple[str, int], DomainError]:
    hinge_key = tuple(sorted(hinge))
    ordered = tuple(sorted(simplex))
    opposite = [vertex for vertex in ordered if vertex not in hinge_key]
    gram = _gram(squares, list(hinge_key) + opposite)
    det_t, n_aa, n_ab, n_bb = _schur_numerators(gram)
    signs = [strict_sign(poly, lo, hi) for poly in (det_t, n_aa, n_ab, n_bb)]
    if any(sign == 0 for sign in signs):
        return Err(
            DomainError("HINGE_BRANCH_CUT", f"Normal Gram sign changes on {hinge} in {simplex}"),
            refusal=True,
        )
    det_s, aa_s, ab_s, bb_s = signs
    n_aa_s, n_ab_s, n_bb_s = aa_s * det_s, ab_s * det_s, bb_s * det_s
    if n_aa_s == 0 or n_bb_s == 0 or n_ab_s == 0:
        return Err(
            DomainError("NULL_NORMAL", f"Normal component vanishes on {hinge}"),
            refusal=True,
        )
    sample = compute_dihedral_invariant(edge_table(point), simplex, hinge)
    if isinstance(sample, Err):
        return sample
    sector_causal = sample.value.hinge_causal_character
    if sector_causal == "spacelike":
        crossings = _spacelike_crossing_count(n_aa_s, n_ab_s, n_bb_s)
    elif sector_causal == "timelike":
        crossings = 0
    else:
        return Err(DomainError("NULL_HINGE", f"{hinge} is null at the sample"), refusal=True)
    if sample.value.lightcone_crossings != crossings:
        return Err(
            DomainError(
                "CROSSING_LIBRARY_MISMATCH",
                f"Crossing count does not match compute_dihedral_invariant on {hinge}",
            ),
            refusal=True,
        )
    normal_ab = sample.value.normal_gram[1]
    if (normal_ab > 0 and n_ab_s < 0) or (normal_ab < 0 and n_ab_s > 0):
        return Err(
            DomainError("NORMAL_SIGN_MISMATCH", f"n_ab sign drifted on {hinge}"),
            refusal=True,
        )
    return Ok((sector_causal, crossings))


def _hinge_branch(
    squares: dict[tuple[int, int], Poly],
    complex_: IntrinsicLorentzian4Complex,
    lo: Fraction,
    hi: Fraction,
    point: Fraction,
) -> Result[dict[str, object], DomainError]:
    varied = [hinge for hinge in complex_.cells[2] if set(EDGE).issubset(hinge)]
    if not varied:
        return Err(
            DomainError("MISSING_VARIED_HINGES", "No hinge contains the interior edge"),
            refusal=True,
        )
    crossing_rows: list[dict[str, object]] = []
    for hinge in varied:
        if not complex_.is_interior_hinge(hinge):
            return Err(
                DomainError("EXTERIOR_VARIED_HINGE", f"{hinge} meets the boundary"),
                refusal=True,
            )
        incident = [cell for cell in complex_.cells[4] if set(hinge).issubset(cell)]
        sample_crossings = 0
        causal: str | None = None
        for simplex in incident:
            sector = _sector_branch(squares, hinge, simplex, lo, hi, point)
            if isinstance(sector, Err):
                return sector
            sector_causal, crossings = sector.value
            if causal is None:
                causal = sector_causal
            elif sector_causal != causal:
                return Err(
                    DomainError("CAUSAL_MIX", f"{hinge} changes causal character across its star"),
                    refusal=True,
                )
            sample_crossings += crossings
        if causal == "spacelike" and sample_crossings != 4:
            return Err(
                DomainError(
                    "IRREGULAR_LIGHTCONE",
                    f"Spacelike hinge {hinge} has {sample_crossings} crossings, required 4",
                ),
                refusal=True,
            )
        crossing_rows.append(
            {"hinge": list(hinge), "causal": causal, "crossings": sample_crossings}
        )
    return Ok({"varied_hinges": crossing_rows})


def _cosine_identity(
    squares: dict[tuple[int, int], Poly], lo: Fraction, hi: Fraction
) -> Result[None, DomainError]:
    point = (lo + hi) / 2
    for sector in range(6):
        simplex = tuple(sorted(cells()[4 * sector + 3]))
        c0 = (Fraction(3, 5), Fraction(4, 5), Fraction(0))[sector % 3]
        opposite = [vertex for vertex in simplex if vertex not in HINGE]
        gram = _gram(squares, list(HINGE) + opposite)
        _det_t, n_aa, n_ab, n_bb = _schur_numerators(gram)
        formula_n, formula_d = _projected_cosine(c0)
        difference = _psub(
            _pmul(_pmul(n_ab, n_ab), _pmul(formula_d, formula_d)),
            _pmul(_pmul(n_aa, n_bb), _pmul(formula_n, formula_n)),
        )
        if difference != (Fraction(0),):
            return Err(
                DomainError(
                    "COSINE_IDENTITY_FAILED",
                    f"Sector {sector} cosine is not the projected rational formula",
                ),
                refusal=True,
            )
        c_lo, c_hi = _cosine_on_interval(c0, lo, hi)
        if not (0 < c_lo and c_hi < 1):
            return Err(
                DomainError(
                    "ANGLE_BRANCH",
                    f"Sector {sector} cosine leaves (0, 1) on the interval",
                ),
                refusal=True,
            )
        formula = _peval(formula_n, point) / _peval(formula_d, point)
        sample = compute_dihedral_invariant(edge_table(point), simplex, HINGE)
        if isinstance(sample, Err):
            return sample
        sign = 1 if formula > 0 else (-1 if formula < 0 else 0)
        if sample.value.metric_ratio_sq != formula * formula or sample.value.sign_n_ab != sign:
            return Err(
                DomainError(
                    "COSINE_LIBRARY_MISMATCH",
                    f"Sector {sector} does not match compute_dihedral_invariant",
                ),
                refusal=True,
            )
    return Ok(None)


def _orientations(complex_: IntrinsicLorentzian4Complex) -> Result[dict[str, object], DomainError]:
    ordered = cells()
    oriented: dict[tuple[int, ...], int] = {}
    for index, simplex in enumerate(ordered):
        sector, cut = divmod(index, 4)
        orient = (-1 if cut % 2 else 1) * (-1 if sector == 5 else 1)
        for omit in range(5):
            face = simplex[:omit] + simplex[omit + 1 :]
            sign = orient * (-1 if omit % 2 else 1)
            oriented[face] = oriented.get(face, 0) + sign
    boundary = complex_.boundary_tetrahedra()
    if {face for face, count in oriented.items() if count} != boundary:
        return Err(
            DomainError("ORIENTATION_BOUNDARY", "Oriented cells do not match the boundary"),
            refusal=True,
        )
    star = [list(ordered[4 * sector + 3]) for sector in range(6)]
    return Ok(
        {
            "base_simplex": star[0],
            "cycle_order": star,
            "selected_hinge": list(HINGE),
            "multiplication_order": "sector 0 through 5, cell index 4*i+3",
        }
    )


def _flat_limit_record() -> dict[str, object]:
    three, four = Fraction(3, 5), Fraction(4, 5)
    complementary = three * three + four * four == 1
    return {
        "complementary_pair": complementary,
        "third_cosine": "0",
        "angle_sum": "2 * (pi/2 + pi/2) = 2pi",
        "half_angle_sum": "pi",
        "sector_wise_flat_spin": "-1",
        "vector_square_of_that_spin": "+1",
        "earlier_stepLift_flat": "+1",
        "same_flat_reference": False,
    }


def _prepare_family(
    lo: Fraction, hi: Fraction
) -> Result[tuple[IntrinsicLorentzian4Complex, dict[tuple[int, int], Poly], Fraction], DomainError]:
    if not isinstance(lo, Fraction) or not isinstance(hi, Fraction) or lo >= hi:
        return Err(
            DomainError("INVALID_OFFSET_INTERVAL", "Need a nonempty rational offset interval"),
            refusal=True,
        )
    if lo <= 0:
        return Err(
            DomainError(
                "FLAT_ENDPOINT",
                "The open positive side of the flat limit is the certified family",
            ),
            refusal=True,
        )
    point = (lo + hi) / 2
    built = _sample_complex(point)
    if isinstance(built, Err):
        return built
    complex_ = built.value
    boundary_edges = {
        edge for face in complex_.boundary_tetrahedra() for edge in combinations(face, 2)
    }
    if set(complex_.edge_squares) - boundary_edges != {EDGE}:
        return Err(
            DomainError("INTERIOR_EDGE_COUNT", "The family does not have one interior edge"),
            refusal=True,
        )
    if len(boundary_edges) != 64 or len(complex_.cells[4]) != 24:
        return Err(
            DomainError("COMPLEX_SHAPE", "Expected 24 cells and 64 boundary edges"),
            refusal=True,
        )
    return Ok((complex_, _affine_squares(), point))


def _signature_branch(
    squares: dict[tuple[int, int], Poly],
    complex_: IntrinsicLorentzian4Complex,
    lo: Fraction,
    hi: Fraction,
    point: Fraction,
) -> Result[None, DomainError]:
    for simplex in complex_.cells[4]:
        bound = _bind_library_gram(squares, simplex, point)
        if isinstance(bound, Err):
            return bound
        signs = _face_minor_signs(squares, simplex, lo, hi)
        if isinstance(signs, Err):
            return signs
        report = classify_simplex_signature(edge_table(point), simplex)
        if isinstance(report, Err) or report.value.inertia != (1, 3, 0):
            return Err(
                DomainError("CELL_SIGNATURE", f"{simplex} is not signature (3, 1) at the sample"),
                refusal=True,
            )
    for dim in (2, 3):
        for face in complex_.cells[dim]:
            face_signs = _face_minor_signs(squares, face, lo, hi)
            if isinstance(face_signs, Err):
                return face_signs
    return Ok(None)


def _sheet_record(
    lo: Fraction,
    hi: Fraction,
    point: Fraction,
    hinges: dict[str, object],
    orientations: dict[str, object],
    controls: dict[str, object],
) -> Result[dict[str, object], DomainError]:
    chosen = _spin_product(lo, hi, flip_first=False)
    wrong = _spin_product(lo, hi, flip_first=True)
    chosen_readout = _readout(chosen, opposite=False)
    wrong_readout = _readout(chosen, opposite=True)
    vector_return = chosen.mul(chosen)
    if not _intervals_disjoint(chosen_readout, wrong_readout):
        return Err(
            DomainError(
                "SHEET_NOT_SEPARATED",
                "Chosen and wrong-sheet detector enclosures meet on this interval",
            ),
            refusal=True,
        )
    flat = _flat_limit_record()
    if not flat["complementary_pair"]:
        return Err(
            DomainError("FLAT_ANGLE_SUM", "The 3/5 and 4/5 cosines are not complementary"),
            refusal=True,
        )
    excludes_i = _excludes(vector_return, Fraction(1), Fraction(0))
    excludes_minus_i = _excludes(vector_return, Fraction(-1), Fraction(0))
    flipped = _readout(wrong, opposite=False)
    return Ok(
        {
            "authority_effect": "None",
            "scope_obligation": "OWE-10710",
            "discharges_obligation": False,
            "interval": [str(lo), str(hi)],
            "cells": 24,
            "boundary_edges": 64,
            "interior_edge": list(EDGE),
            "sample_point": str(point),
            "sample_inertia": [1, 3, 0],
            "leading_minors_constant_sign": True,
            "gram_library_bound": True,
            "hinges": hinges,
            "orientations": orientations,
            "projected_cosine_identity": True,
            "spin_reference": "sector_wise_short_arc",
            "flat_limit": flat,
            "detector": "2 + 2 Re(z)",
            "detector_enclosure": [str(chosen_readout[0]), str(chosen_readout[1])],
            "wrong_sheet_detector": "2 - 2 Re(z)",
            "wrong_sheet_enclosure": [str(wrong_readout[0]), str(wrong_readout[1])],
            "flipped_bond_enclosure": [str(flipped[0]), str(flipped[1])],
            "vector_return_excludes_I": excludes_i,
            "vector_return_excludes_minus_I": excludes_minus_i,
            "s4b_reversal_distinguished": excludes_i and excludes_minus_i,
            "rational_return_controls": controls,
            "comparison_class": (
                "One 24-cell lapse-2 family, one variable interior edge, "
                "fixed 64 boundary squares, short-arc sheet with flat spin -1"
            ),
        }
    )


def certify_s4b_branch(
    lo: Fraction, hi: Fraction
) -> Result[dict[str, object], DomainError]:
    """Certify signatures, orientations, angle branches, and the spin sheet on [lo, hi]."""
    prepared = _prepare_family(lo, hi)
    if isinstance(prepared, Err):
        return prepared
    complex_, squares, point = prepared.value
    signatures = _signature_branch(squares, complex_, lo, hi, point)
    if isinstance(signatures, Err):
        return signatures
    hinges = _hinge_branch(squares, complex_, lo, hi, point)
    if isinstance(hinges, Err):
        return hinges
    identity = _cosine_identity(squares, lo, hi)
    if isinstance(identity, Err):
        return identity
    orientations = _orientations(complex_)
    if isinstance(orientations, Err):
        return orientations
    controls = rational_return_controls()
    if isinstance(controls, Err):
        return controls
    return _sheet_record(lo, hi, point, hinges.value, orientations.value, controls.value)


def refuse_offset(offset: Fraction) -> Result[dict[str, object], DomainError]:
    """Refuse an offset whose cells are not all Lorentzian. Offset 3 is the control."""
    built = _sample_complex(offset)
    if isinstance(built, Err):
        return Ok(
            {
                "refused": True,
                "code": built.error.code,
                "offset": str(offset),
                "authority_effect": "None",
            }
        )
    return Err(
        DomainError("OFFSET_NOT_REFUSED", f"Offset {offset} still builds a Lorentzian complex"),
        refusal=True,
    )


__all__ = [
    "EDGE",
    "HINGE",
    "cells",
    "certify_s4b_branch",
    "edge_table",
    "rational_return_controls",
    "refuse_offset",
    "strict_sign",
    "vanishes_on_closed_interval",
]
