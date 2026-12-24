"""Finite Regge variation and charged hinge-cycle matter on the S4b sandwich."""

from __future__ import annotations

from collections import Counter
from dataclasses import dataclass
from fractions import Fraction as Q
from itertools import combinations
import json
from math import isqrt
from pathlib import Path

from gr_l1.domain.regge.lorentzian_regge import IntrinsicLorentzian4Complex
from gr_l1.domain.regge.s4b_branch_certificate import certify_s4b_branch
from gr_l1.domain.result import Err

FIXTURE = Path(__file__).resolve().parents[2] / "evidence" / "s4b_fixture.json"
A, B, HI_B = 6, 7, 15
EDGE = (A, HI_B)
HINGE = (A, B, HI_B)
PRECISION = 64


@dataclass(frozen=True)
class Interval:
    lo: Q
    hi: Q

    @staticmethod
    def point(value):
        return Interval(Q(value), Q(value))

    def __neg__(self):
        return Interval(-self.hi, -self.lo)

    def __add__(self, other):
        return Interval(self.lo + other.lo, self.hi + other.hi)

    def __sub__(self, other):
        return self + -other

    def __mul__(self, other):
        bounds = [self.lo * other.lo, self.lo * other.hi, self.hi * other.lo, self.hi * other.hi]
        return Interval(min(bounds), max(bounds))

    def __truediv__(self, other):
        if other.lo <= 0 <= other.hi:
            raise ValueError("division enclosure contains zero")
        return self * Interval(1 / other.hi, 1 / other.lo)

    def sign(self):
        if self.lo > 0:
            return 1
        if self.hi < 0:
            return -1
        return 0

    def serial(self):
        # Outward rounding keeps certificates compact without losing exact containment.
        unit = 1 << PRECISION
        lo = self.lo * unit
        hi = self.hi * unit
        return [str(Q(lo.numerator // lo.denominator, unit)),
                str(Q(-(-hi.numerator // hi.denominator), unit))]


def root(value: Interval) -> Interval:
    if value.lo < 0:
        raise ValueError("square root requires the nonnegative branch")
    if value.lo == value.hi:
        n, d = isqrt(value.lo.numerator), isqrt(value.lo.denominator)
        if n * n == value.lo.numerator and d * d == value.lo.denominator:
            return Interval.point(Q(n, d))
    unit = 1 << PRECISION
    lo = isqrt((value.lo.numerator * unit * unit) // value.lo.denominator)
    hi = isqrt((value.hi.numerator * unit * unit) // value.hi.denominator)
    return Interval(Q(lo, unit), Q(hi + 1, unit))


ZERO = Interval.point(0)
ONE = Interval.point(1)
TWO = Interval.point(2)
SIX = Interval.point(6)


def unwrap(result):
    if isinstance(result, Err):
        raise ValueError(str(result))
    return result.value


def cells():
    result = []
    for i in range(6):
        lo, hi = sorted((i, (i + 1) % 6))
        sites = (lo, hi, A, B)
        for cut in range(4):
            result.append(sites[:cut + 1] + tuple(8 + v for v in sites[cut:]))
    return tuple(result)


def edge_table(offset):
    links = (Q(4, 5), Q(2, 5), Q(2))
    table = {}
    for simplex in cells():
        for u, v in combinations(simplex, 2):
            t, a = divmod(u, 8)
            s, b = divmod(v, 8)
            if a == b or (a >= A and b >= A):
                radial = Q(0)
            elif a < A and b < A and (a - b) % 6 in (1, 5):
                link = 5 if {a, b} == {0, 5} else min(a, b)
                radial = links[link % 3]
            else:
                radial = Q(1)
            table[u, v] = radial + ((a == B) - (b == B)) ** 2 - 4 * (t - s) ** 2
    table[EDGE] += offset
    return table


def determinant(rows):
    if len(rows) == 1:
        return rows[0][0]
    value = ZERO
    for i, entry in enumerate(rows[0]):
        minor = [row[:i] + row[i + 1:] for row in rows[1:]]
        term = entry * determinant(minor)
        value = value - term if i % 2 else value + term
    return value


def check_geometry(complex_, offset):
    oriented_faces = Counter()
    ordered_cells = cells()
    for i, simplex in enumerate(ordered_cells):
        sector, cut = divmod(i, 4)
        orient = (-1 if cut % 2 else 1) * (-1 if sector == 5 else 1)
        for omit in range(5):
            face = simplex[:omit] + simplex[omit + 1:]
            oriented_faces[face] += orient * (-1 if omit % 2 else 1)
    star = ordered_cells[3::4]
    for i, simplex in enumerate(star):
        overlap = set(simplex) & set(star[(i + 1) % len(star)])
        if len(overlap) != 4 or not set(HINGE).issubset(overlap):
            raise ValueError("the oriented timelike hinge star is not a six-cell cycle")
    boundary = complex_.boundary_tetrahedra()
    if {face for face, count in oriented_faces.items() if count} != boundary:
        raise ValueError("oriented cells do not induce the incidence boundary")
    if any(abs(oriented_faces[face]) != 1 for face in boundary):
        raise ValueError("boundary orientation has multiplicity")
    boundary_edges = {e for face in boundary for e in combinations(face, 2)}
    if set(complex_.edge_squares) - boundary_edges != {EDGE}:
        raise ValueError("the comparison requires one interior edge")
    fixed = edge_table(Q(0))
    if any(complex_.edge_squares[e] != fixed[e] for e in boundary_edges):
        raise ValueError("boundary squared intervals changed")
    if any(not unwrap(complex_.classify_simplex(c)).is_lorentzian_1_3 for c in cells()):
        raise ValueError("a cell fails (3,1) inertia")

    # Nonzero determinants in an open neighbourhood keep the normal-plane branches
    # regular for the first variation. Use exact interval Gram determinants.
    varied = Interval(complex_.edge_squares[EDGE] - Q(1, 10000),
                      complex_.edge_squares[EDGE] + Q(1, 10000))

    def squared(u, v):
        if u == v:
            return ZERO
        edge = tuple(sorted((u, v)))
        return varied if edge == EDGE else Interval.point(complex_.edge_squares[edge])

    for dim in (2, 3, 4):
        for base, *rest in complex_.cells[dim]:
            gram2 = [[squared(base, u) + squared(base, v) - squared(u, v)
                      for v in rest] for u in rest]
            if not determinant(gram2).sign():
                raise ValueError(f"null or uncertified face at offset {offset}")
    return len(boundary), len(boundary_edges)


def multiply(left, right):
    a, b = left
    c, d = right
    return a * c - b * d, a * d + b * c


def lift_cycle(complex_, offset, *, flip_first_lift=False):
    value, derivative = (ONE, ZERO), (ZERO, ZERO)
    factors = []
    rational_chart_sectors = 0
    projection = offset * offset / (16 + offset * offset)
    projection_prime = 32 * offset / (16 + offset * offset) ** 2
    for i in range(6):
        simplex = cells()[4 * i + 3]
        inv = unwrap(complex_.dihedral_invariant(simplex, HINGE))
        c0 = (Q(3, 5), Q(4, 5), Q(0))[i % 3]
        cosine = (c0 + projection) / (1 + projection)
        # The specialized derivative is used only after checking the exact Schur data.
        if (inv.metric_ratio_sq != cosine**2 or inv.sign_n_ab != int(cosine > 0)
                or not 0 <= cosine < 1):
            raise ValueError("the projected acute/right-angle cosine branch did not match")
        sin_mag = root(Interval.point(1 - cosine**2))
        if sin_mag.lo == sin_mag.hi:
            slope = sin_mag.lo / (1 + cosine)
            if ((1 - slope**2) / (1 + slope**2), 2 * slope / (1 + slope**2)) != (
                cosine, sin_mag.lo
            ):
                raise ValueError("Weierstrass factor does not square to the unit circle")
            rational_chart_sectors += 1
        a = root(Interval.point((1 + cosine) / 2))
        b = -root(Interval.point((1 - cosine) / 2))
        cprime = Interval.point((1 - c0) * projection_prime / (1 + projection) ** 2)
        step = (a, b)
        step_prime = (cprime / (Interval.point(4) * a), -cprime / (Interval.point(4) * b))
        if flip_first_lift and i == 0:
            step = (-step[0], -step[1])
            step_prime = (-step_prime[0], -step_prime[1])
        first, second = multiply(derivative, step), multiply(value, step_prime)
        derivative = (first[0] + second[0], first[1] + second[1])
        value = multiply(value, step)
        factors.append([str(cosine), step[0].serial(), step[1].serial()])
    return value, derivative, rational_chart_sectors, factors


def area_and_derivative(complex_, hinge):
    # Rebase at the endpoint of the varied edge, so just the first side varies.
    u, v = EDGE
    w = next(w for w in hinge if w not in EDGE)
    x = complex_.edge_squared_interval((u, v))
    y = complex_.edge_squared_interval((u, w))
    z = complex_.edge_squared_interval((v, w))
    det = 4 * x * y - (x + y - z) ** 2
    sign = 1 if det > 0 else -1
    area = root(Interval.point(abs(det))) / Interval.point(4)
    derivative = Interval.point(sign * (4 * y - 2 * (x + y - z))) / (Interval.point(32) * area)
    return area, derivative


def check_schlafli(complex_):
    """Check the angle-derivative cancellation, including boundary sectors.

    For each normal Gram N, the real signed exterior-angle derivative is
    plus the normal-Gram numerator over sqrt(|det N|) for timelike
    hinges and minus that quantity for spacelike hinges. The numerator is
    N12' - N12/2 * (N11'/N11 + N22'/N22).
    Multiplying by area removes the hinge-dependent root using
    det G = det H * det N. The remaining sum is rational in each cell.
    """
    def gram(left, right):
        def edge(u, v):
            return Q(0) if u == v else complex_.edge_squared_interval((u, v))

        base, u = left
        _, v = right
        return (edge(base, u) + edge(base, v) - edge(u, v)) / 2

    def gram_prime(left, right):
        base, u = left
        _, v = right
        return Q(sum(tuple(sorted(edge)) == EDGE for edge in ((base, u), (base, v)))
                 - (tuple(sorted((u, v))) == EDGE), 2)

    for simplex in cells():
        total = Q(0)
        for hinge in combinations(simplex, 3):
            base, h1, h2 = hinge
            t1, t2 = (v for v in simplex if v not in hinge)
            a, b, u, v = [(base, w) for w in (h1, h2, t1, t2)]
            h00, h01, h11 = gram(a, a), gram(a, b), gram(b, b)
            det_h = h00 * h11 - h01 * h01
            coefficients = {}
            for ray in (u, v):
                g0, g1 = gram(a, ray), gram(b, ray)
                coefficients[ray] = ((h11 * g0 - h01 * g1) / det_h,
                                     (h00 * g1 - h01 * g0) / det_h)

            def normal_prime(r, s):
                # The projected vectors are perpendicular to the hinge, so
                # derivatives of their projection coefficients drop out.
                return sum(x * y * gram_prime(i, j)
                           for x, i in zip((1, *(-c for c in coefficients[r])), (r, a, b))
                           for y, j in zip((1, *(-c for c in coefficients[s])), (s, a, b)))

            inv = unwrap(complex_.dihedral_invariant(simplex, hinge))
            n11, n12, n22 = inv.normal_gram
            numerator = normal_prime(u, v) - n12 * (
                normal_prime(u, u) / n11 + normal_prime(v, v) / n22
            ) / 2
            total -= det_h * numerator
        if total != 0:
            raise ValueError("the oriented boundary and bulk angle derivatives do not cancel")


def gravity_variation(complex_):
    # Lorentzian Schläfli on a regular angle branch cancels the signed angle
    # variations between the bulk and exterior-angle terms. Boundary areas are fixed.
    variation = ZERO
    active = []
    for hinge in complex_.cells[2]:
        if not set(EDGE).issubset(hinge):
            continue
        if not complex_.is_interior_hinge(hinge):
            raise ValueError("the varied edge reached an exterior-angle area")
        holonomy = unwrap(complex_.hinge_boost_holonomy(hinge, precision_bits=40))
        if holonomy.hinge_causal_character == "spacelike" and holonomy.total_lightcone_crossings != 4:
            raise ValueError("the interior boost branch has irregular light-cone crossings")
        deficit = Interval(holonomy.deficit_enclosure.lo, holonomy.deficit_enclosure.hi)
        if holonomy.hinge_causal_character == "spacelike":
            deficit = -deficit
        if hinge == HINGE and deficit.sign() != 1:
            raise ValueError("the selected hinge needs positive sourced curvature")
        _, area_prime = area_and_derivative(complex_, hinge)
        contribution = deficit * area_prime
        variation += contribution
        active.append({"hinge": list(hinge), "deficit": deficit.serial(),
                       "area_derivative": area_prime.serial()})
    if not variation.sign():
        raise ValueError("the geometry variation could not be separated from zero")
    return variation, active


def solve_matter(spin):
    """Unit-inlet solution in the parallel frame along the six-edge path."""
    mismatch = TWO - TWO * spin[0]
    node = SIX / (SIX + mismatch)
    # Gauge away the first five transports. The twisted final endpoint is the
    # conjugate of the holonomy times the first node in this frame.
    step = ((spin[0] - ONE) * node / SIX, -spin[1] * node / SIX)
    path = [(node + Interval.point(j) * step[0], Interval.point(j) * step[1])
            for j in range(7)]
    last_back = multiply(spin, path[5])
    anchor_residual = (TWO * node - path[1][0] - last_back[0] + node - ONE,
                       -path[1][1] - last_back[1])
    for residual in anchor_residual:
        if residual.sign() or residual.hi - residual.lo > Q(1, 2**45):
            raise ValueError("the unit-inlet field misses the matter equation")
    return mismatch, node


def evaluate(offset, edges=None, *, flip_first_lift=False):
    complex_ = unwrap(IntrinsicLorentzian4Complex.from_edge_squares(
        edge_table(offset) if edges is None else edges, cells()
    ))
    boundary, boundary_edges = check_geometry(complex_, offset)
    if complex_.edge_squares[EDGE] != -3 + offset:
        raise ValueError("varied squared interval does not match the offset")
    check_schlafli(complex_)
    port = tuple(cells()[3][:4])
    if port not in complex_.boundary_tetrahedra():
        raise ValueError("the cycle inlet is missing its boundary tetrahedron")
    spin, spin_prime, rational_sectors, factors = lift_cycle(
        complex_, offset, flip_first_lift=flip_first_lift
    )
    gravity, active = gravity_variation(complex_)
    area, area_prime = area_and_derivative(complex_, HINGE)

    # Gauge to constant current on the six bonds. The end values are v and
    # conj(spin)*v, so minimizing the bond and inlet terms gives this amplitude.
    mismatch, node_per_inlet = solve_matter(spin)
    mismatch_prime = -TWO * spin_prime[0]
    denominator = SIX + mismatch
    unit_matter_prime = (area_prime * mismatch / denominator
                         + SIX * area * mismatch_prime / (denominator * denominator)) / TWO
    # The matter mode has only transverse spatial stiffness. Its Lorentzian
    # action is minus the positive cost, with the time normalization held fixed.
    stress = -unit_matter_prime
    intensity = -gravity / stress if stress.sign() else None
    return {
        "spin": spin, "phase_readout": TWO + TWO * spin[0],
        "opposite_sheet_readout": TWO - TWO * spin[0],
        "gravity": gravity, "stress_per_intensity": stress,
        "candidate_intensity": intensity, "normalized_inlet_node": node_per_inlet,
        "cells": len(cells()), "boundary_faces": boundary, "boundary_edges": boundary_edges,
        "inlet_face": list(port), "active_hinges": active,
        "rational_sectors": rational_sectors, "spin_sectors": factors,
    }


def coupled_hinge_terms(offset):
    """Return gravity, stress, and active hinge areas at one offset.

    The caller supplies the offset. This does not choose an inlet or a root.
    """
    row = evaluate(offset)
    complex_ = unwrap(IntrinsicLorentzian4Complex.from_edge_squares(edge_table(offset), cells()))
    hinges = []
    for item in row["active_hinges"]:
        area, _derivative = area_and_derivative(complex_, tuple(item["hinge"]))
        hinges.append({"area": area.serial(), "deficit": item["deficit"]})
    return {
        "gravity": row["gravity"].serial(),
        "stress": row["stress_per_intensity"].serial(),
        "hinges": hinges,
        "boundary_edges": row["boundary_edges"],
    }


def equation_residual(row, inlet):
    """Residual g + B s for a declared inlet. B is not defined as -g/s."""
    if not isinstance(inlet, Q):
        raise ValueError("DECLARED_INLET")
    return row["gravity"] + Interval.point(inlet) * row["stress_per_intensity"]


def readout_enclosure(lo, hi, *, flip_first_lift=False):
    """Outward spin readout 2 + 2 Re(z) from the projected cosine formula.

    flip_first_lift negates both components of the first factor, the same
    sheet selection as evaluate().
    """
    x = Interval(Q(lo), Q(hi))
    x2 = x * x
    sixteen = Interval.point(16)
    one = Interval.point(1)
    projection = x2 / (sixteen + x2)
    value = (one, Interval.point(0))
    for sector in range(6):
        c0 = (Q(3, 5), Q(4, 5), Q(0))[sector % 3]
        cosine = (Interval.point(c0) + projection) / (one + projection)
        step = (
            root((one + cosine) / TWO),
            -root((one - cosine) / TWO),
        )
        if flip_first_lift and sector == 0:
            step = (-step[0], -step[1])
        value = multiply(value, step)
    return TWO + TWO * value[0]


def solve_edge_for_inlet(inlet, lo, hi, *, flip_first_lift=False, width=Q(1, 1000000)):
    """Find a stationary offset bracket for a declared inlet.

    Existence holds when the residual enclosures at the bracket ends have
    opposite strict signs and the bracket sits inside a certified branch.
    Local uniqueness stays unresolved: this function does not enclose the
    residual derivative.
    """
    if not isinstance(inlet, Q) or not isinstance(lo, Q) or not isinstance(hi, Q):
        raise ValueError("DECLARED_INLET")
    if lo >= hi or width <= 0:
        raise ValueError("INVALID_OFFSET_INTERVAL")
    certified = certify_s4b_branch(lo, hi)
    if isinstance(certified, Err):
        raise ValueError(certified.error.code)
    left_row = evaluate(lo, flip_first_lift=flip_first_lift)
    right_row = evaluate(hi, flip_first_lift=flip_first_lift)
    left_residual = equation_residual(left_row, inlet)
    right_residual = equation_residual(right_row, inlet)
    left_sign = left_residual.sign()
    right_sign = right_residual.sign()
    if left_sign == 0 or right_sign == 0 or left_sign == right_sign:
        raise ValueError("RESIDUAL_SIGN")
    while hi - lo > width:
        mid = (lo + hi) / 2
        mid_row = evaluate(mid, flip_first_lift=flip_first_lift)
        mid_residual = equation_residual(mid_row, inlet)
        mid_sign = mid_residual.sign()
        if mid_sign == 0:
            break
        if mid_sign == left_sign:
            lo, left_row, left_residual, left_sign = mid, mid_row, mid_residual, mid_sign
        else:
            hi, right_row, right_residual, right_sign = mid, mid_row, mid_residual, mid_sign
    readout = readout_enclosure(lo, hi, flip_first_lift=flip_first_lift)
    return {
        "authority_effect": "None",
        "scope_obligation": "OWE-10711",
        "discharges_obligation": False,
        "capstone": "UNRESOLVED",
        "existence": True,
        "local_uniqueness": "unresolved",
        "uniqueness_gap": "residual derivative is not enclosed",
        "declared_inlet": str(inlet),
        "sheet": "flipped_bond" if flip_first_lift else "sector_wise_short_arc",
        "bracket": [str(lo), str(hi)],
        "residual_signs": [left_sign, right_sign],
        "endpoint_residuals": [left_residual.serial(), right_residual.serial()],
        "endpoint_gravity": [left_row["gravity"].serial(), right_row["gravity"].serial()],
        "endpoint_stress": [
            left_row["stress_per_intensity"].serial(),
            right_row["stress_per_intensity"].serial(),
        ],
        "endpoint_readout": [
            left_row["phase_readout"].serial(),
            right_row["phase_readout"].serial(),
        ],
        "readout_enclosure": readout.serial(),
        "branch_interval": certified.value["interval"],
        "comparison_class": (
            "One declared inlet on the 24-cell family, one interior edge, "
            "branch-certified offset bracket"
        ),
    }


def replay():
    fixtures = json.loads(FIXTURE.read_text())
    a, b = (evaluate(Q(offset)) for offset in fixtures["offsets"])
    expected = fixtures["expected"]
    for row, ranges in zip((a, b), expected, strict=True):
        for name, (lo, hi) in ranges.items():
            value = row[name]
            assert Q(lo) <= value.lo <= value.hi <= Q(hi), name
    assert (b["phase_readout"] - a["phase_readout"]).sign() == 1
    assert (a["opposite_sheet_readout"] - a["phase_readout"]).sign() == 1
    assert all((TWO - row["phase_readout"]).sign() == 1 for row in (a, b))
    loads = [row["candidate_intensity"] for row in (a, b)]
    cross = None
    if all(load is not None and load.sign() == 1 for load in loads):
        cross = (loads[1] - loads[0]) * a["stress_per_intensity"]
    # The certified intervals check positivity and the cross-residual sign.
    # Exact balance follows by defining the inlet intensity as -gravity/stress.
    assert cross is not None and cross.sign() == 1
    return a, b, cross


def report():
    a, b, cross = replay()

    def serialize(value):
        if isinstance(value, Interval):
            return value.serial()
        if isinstance(value, tuple):
            return [serialize(part) for part in value]
        return value

    return {
        "fixtures": [{k: serialize(v) for k, v in row.items()} for row in (a, b)],
        "cross_residual": cross.serial() if cross is not None else None,
        "stationary_pair": bool(cross is not None and cross.sign()),
        "capstone": "UNRESOLVED",
    }


if __name__ == "__main__":
    print(json.dumps(report(), indent=2, sort_keys=True))
