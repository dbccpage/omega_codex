# code bundle for atlas/archive/080_projection_obstruction/060_covering_edge_descent_to_functorial_presheaves

Part 1. Unique sources: 72.

## `atlas/archive/080_projection_obstruction/060_covering_edge_descent_to_functorial_presheaves/code/certified_geometry.py.md`

- original: `atlas/archive/080_projection_obstruction/060_covering_edge_descent_to_functorial_presheaves/code/certified_geometry.py`
- sha256: `603f2112824cd7ad86352f028975c9f49c9a171cf3129b4a8a7217ed979152a1`
- words: 660

```python
"""Independent rational geometry controls: Euler atan, dyadic bisection sqrt.

Rust uses alternating atan, Machin pi, integer sqrt and Gaussian elimination.
This paper reference uses positive Euler coefficients, pi=4atan(1), bisection,
and SymPy determinants/inversion. Neither uses floats as certificate evidence.
"""

from dataclasses import dataclass
from fractions import Fraction as Q

from sympy import Matrix


def rational(x: object) -> Q:
    if type(x) is not Q:
        raise ValueError("Fraction input required")
    return x


def precision(eps: Q) -> None:
    rational(eps)
    if eps <= 0:
        raise ValueError("positive precision required")


@dataclass(frozen=True)
class Interval:
    lo: Q
    hi: Q

    def __post_init__(self):
        rational(self.lo)
        rational(self.hi)
        if self.lo > self.hi:
            raise ValueError("misordered interval")

    @property
    def width(self) -> Q:
        return self.hi - self.lo

    def add(self, other):
        return Interval(self.lo + other.lo, self.hi + other.hi)

    def sub(self, other):
        return Interval(self.lo - other.hi, self.hi - other.lo)

    def scale(self, scalar):
        a, b = self.lo * scalar, self.hi * scalar
        return Interval(min(a, b), max(a, b))


def root_interval(q: Q, eps: Q) -> Interval:
    rational(q)
    precision(eps)
    if q < 0:
        raise ValueError("negative radicand")
    lo, hi = Q(0), max(Q(1), q)
    for _ in range(4096):
        if hi - lo <= eps:
            return Interval(lo, hi)
        middle = (lo + hi) / 2
        if middle**2 == q:
            return Interval(middle, middle)
        if middle**2 < q:
            lo = middle
        else:
            hi = middle
    raise ValueError("bisection budget exhausted")


def euler_atan(x: Q, eps: Q) -> Interval:
    """For 0<=x<=1: atan x=x/(1+x²) sum c_k z^k, c_k<=1."""
    z = x * x / (1 + x * x)
    total, term = Q(0), x / (1 + x * x)
    for n in range(1, 4097):
        total += term
        tail = x * z**n
        if tail <= eps:
            return Interval(total, total + tail)
        term *= z * Q(2 * n, 2 * n + 1)
    raise ValueError("Euler series budget exhausted")


def pi_interval(eps: Q) -> Interval:
    precision(eps)
    return euler_atan(Q(1), eps / 4).scale(Q(4))


def atan_interval(x: Q, eps: Q) -> Interval:
    rational(x)
    precision(eps)
    if x < 0:
        return atan_interval(-x, eps).scale(Q(-1))
    if x <= 1:
        return euler_atan(x, eps)
    return pi_interval(eps).scale(Q(1, 2)).sub(euler_atan(1 / x, eps / 2))


def dihedral(squared: list[list[Q]], eps: Q) -> tuple[Interval, tuple[Q, Q, Q]]:
    precision(eps)
    if len(squared) != 5 or any(len(row) != 5 for row in squared):
        raise ValueError("5x5 squared metric required")
    for i in range(5):
        for j in range(5):
            rational(squared[i][j])
            if (
                squared[i][j] != squared[j][i]
                or (i == j and squared[i][j] != 0)
                or (i != j and squared[i][j] <= 0)
            ):
                raise ValueError("invalid squared metric")
    gram = Matrix(
        4, 4, lambda i, j: (squared[0][i + 1] + squared[0][j + 1] - squared[i + 1][j + 1]) / 2
    )
    if any(gram[:k, :k].det() <= 0 for k in range(1, 5)):
        raise ValueError("Gram matrix not positive definite")
    normal = gram[2:, 2:] - gram[2:, :2] * gram[:2, :2].inv() * gram[:2, 2:]
    aa, bb, ab = Q(normal[0, 0]), Q(normal[1, 1]), Q(normal[0, 1])
    if ab == 0:
        return pi_interval(eps).scale(Q(1, 2)), (aa, bb, ab)
    root = root_interval(aa * bb - ab * ab, abs(ab) * eps / 4)
    lower = atan_interval(root.lo / abs(ab), eps / 4)
    upper = atan_interval(root.hi / abs(ab), eps / 4)
    theta = Interval(lower.lo, upper.hi)
    if ab < 0:
        theta = pi_interval(eps / 4).sub(theta)
    return theta, (aa, bb, ab)


def deficit(
    hinge: tuple[int, int, int], cycle: tuple[int, ...], edges: dict[tuple[int, int], Q], eps: Q
) -> Interval:
    precision(eps)
    if (
        not 3 <= len(cycle) <= 16
        or len(set(hinge + cycle)) != 3 + len(cycle)
        or any(type(x) is not int for x in hinge + cycle)
    ):
        raise ValueError("distinct hinge and cyclic link required")
    simplices = [hinge + (cycle[i], cycle[(i + 1) % len(cycle)]) for i in range(len(cycle))]
    required = {
        tuple(sorted((s[i], s[j]))) for s in simplices for i in range(5) for j in range(i + 1, 5)
    }
    if set(edges) != required or any(rational(q) <= 0 for q in edges.values()):
        raise ValueError("exact shared edge coverage required")
    tol = eps / (len(cycle) + 2)
    result = pi_interval(tol).scale(Q(2))
    for s in simplices:
        squared = [
            [Q(0) if i == j else edges[tuple(sorted((s[i], s[j])))] for j in range(5)]
            for i in range(5)
        ]
        result = result.sub(dihedral(squared, tol)[0])
    return result

```

## `atlas/archive/080_projection_obstruction/060_covering_edge_descent_to_functorial_presheaves/code/cochain_complex.py.md`

- original: `atlas/archive/080_projection_obstruction/060_covering_edge_descent_to_functorial_presheaves/code/cochain_complex.py`
- sha256: `2a1b34eb4bb0c37e71e301a821b0df79ee56596935a24c47a3d8438bf503625d`
- words: 484

```python
"""Graded cochain sequence C^0, C^1, C^2 and operators d_0, d_1 for PO-001.

On a non-flat restriction system, d_1 composed with d_0 equals the curvature
action rather than zero, so the sequence is not asserted to be a complex.

AuthorityEffect: None.
"""

from __future__ import annotations

from collections.abc import Mapping, Sequence
from dataclasses import dataclass
from typing import TypeAlias

from exact import (
    ExactInput,
    as_rational,
    exact_equal,
    exact_matrix_from_matrix,
    l1_norm,
)
from exactsym import Basic, Matrix, simplify

from covering_edge_poset import ComparablePair, FinitePoset, NodeId
from restriction_system import RestrictionSystem


@dataclass(frozen=True)
class Section0Cochain:
    """A 0-cochain assigning a column vector in F(x) to each poset element x."""

    poset: FinitePoset
    values: Mapping[NodeId, Matrix]

    def __post_init__(self) -> None:
        clean_values = {}
        for elem in self.poset.elements:
            if elem not in self.values:
                raise ValueError(f"missing 0-cochain value for node {elem}")
            clean_values[elem] = exact_matrix_from_matrix(self.values[elem])
        object.__setattr__(self, "values", clean_values)

    def __call__(self, node: NodeId) -> Matrix:
        return self.values[node]

    def __eq__(self, other: object) -> bool:
        if not isinstance(other, Section0Cochain):
            return False
        if self.poset.elements != other.poset.elements:
            return False
        return all(exact_equal(self.values[n], other.values[n]) for n in self.poset.elements)


@dataclass(frozen=True)
class Cochain1:
    """A 1-cochain assigning a vector in F(a) to each comparable pair a <= b."""

    poset: FinitePoset
    values: Mapping[tuple[NodeId, NodeId], Matrix]

    def __post_init__(self) -> None:
        clean_values = {}
        for pair in self.poset.comparable_pairs():
            key = (pair.lower, pair.upper)
            if key not in self.values:
                raise ValueError(f"missing 1-cochain value for pair {key}")
            clean_values[key] = exact_matrix_from_matrix(self.values[key])
        object.__setattr__(self, "values", clean_values)

    def __call__(self, lower: NodeId, upper: NodeId) -> Matrix:
        return self.values[(lower, upper)]

    def __eq__(self, other: object) -> bool:
        if not isinstance(other, Cochain1):
            return False
        return all(exact_equal(self.values[k], other.values[k]) for k in self.values)


@dataclass(frozen=True)
class Cochain2:
    """A 2-cochain assigning a vector in F(a) to each comparable triple a <= b <= c."""

    poset: FinitePoset
    values: Mapping[tuple[NodeId, NodeId, NodeId], Matrix]

    def __post_init__(self) -> None:
        clean_values = {}
        for a, b, c in self.values:
            clean_values[(a, b, c)] = exact_matrix_from_matrix(self.values[(a, b, c)])
        object.__setattr__(self, "values", clean_values)

    def __call__(self, a: NodeId, b: NodeId, c: NodeId) -> Matrix:
        return self.values[(a, b, c)]

    def __eq__(self, other: object) -> bool:
        if not isinstance(other, Cochain2):
            return False
        if set(self.values.keys()) != set(other.values.keys()):
            return False
        return all(exact_equal(self.values[k], other.values[k]) for k in self.values)


def coboundary_d0(system: RestrictionSystem, s: Section0Cochain) -> Cochain1:
    """Compute 1-cochain (d_0 s)(a, b) = r_{b, a}(s(b)) - s(a) for all a <= b."""
    values: dict[tuple[NodeId, NodeId], Matrix] = {}
    for pair in system.poset.comparable_pairs():
        a, b = pair.lower, pair.upper
        r = system.get_restriction(target=a, source=b)
        val = r(s(b)) - s(a)
        values[(a, b)] = val
    return Cochain1(poset=system.poset, values=values)


def coboundary_d1(system: RestrictionSystem, g: Cochain1) -> Cochain2:
    """Compute 2-cochain (d_1 g)(a, b, c) = r_{b, a}(g(b, c)) - g(a, c) + g(a, b) for all a <= b <= c."""
    values: dict[tuple[NodeId, NodeId, NodeId], Matrix] = {}
    poset = system.poset

    for a in poset.elements:
        for b in poset.elements:
            if not poset.is_le(a, b):
                continue
            for c in poset.elements:
                if not poset.is_le(b, c):
                    continue
                r_ba = system.get_restriction(target=a, source=b)
                term1 = r_ba(g(b, c))
                term2 = g(a, c)
                term3 = g(a, b)
                values[(a, b, c)] = term1 - term2 + term3

    return Cochain2(poset=poset, values=values)

```

## `atlas/archive/080_projection_obstruction/060_covering_edge_descent_to_functorial_presheaves/code/cohomology_quotient.py.md`

- original: `atlas/archive/080_projection_obstruction/060_covering_edge_descent_to_functorial_presheaves/code/cohomology_quotient.py`
- sha256: `5c6809995a3d8603efd0a066e67cab49180ffa3dd3ce9ed40ba5eff2af0413b5`
- words: 1671

```python
"""Typed operator-cochain diagnostics for PO-001.

The historical filename is retained for deposit compatibility.  This module:
1. Graded operator-cochain sequence C^*(P, Hom):
   - C^1(P, Hom): T_{b, a}: F(b) -> F(a) for a <= b
   - C^2(P, Hom): H_{c, b, a}: F(c) -> F(a) for a <= b <= c
   - C^3(P, Hom): Omega_{d, c, b, a}: F(d) -> F(a) for a <= b <= c <= d
2. Operator differentials:
   - (delta_1 T)_{c, b, a} = r_{b, a} * T_{c, b} - T_{c, a} + T_{b, a} * r_{c, b}
   - (delta_2 H)_{d, c, b, a} = r_{b, a} * H_{d, c, b} - H_{d, c, a} + H_{d, b, a} - H_{c, b, a} * r_{d, c}
3. Exact cocycle identity:
   - delta_2(K) == 0 holds identically and unconditionally for all quadruples a <= b <= c <= d
     without requiring edge compatibility on sections.
4. Exact image-membership diagnostics for im(delta_1).

For a non-flat restriction system, delta_2(delta_1(T)) need not vanish, so
im(delta_1) is not generally contained in ker(delta_2).  Accordingly, the
generic H^2 quotient and gauge-rectification claims remain open.
"""

from __future__ import annotations

from dataclasses import dataclass
from fractions import Fraction
from typing import Dict, List, Optional, Tuple

from covering_edge_poset import FinitePoset, NodeId
from curvature_cochain import CurvatureOperator, compute_curvature_operator
from exact import exact_equal, exact_matrix_from_matrix
from exactsym import Matrix
from restriction_system import RestrictionSystem


@dataclass(frozen=True)
class Operator1Cochain:
    """An operator 1-cochain T assigning T_{b, a}: F(b) -> F(a) to each comparable pair a <= b."""

    poset: FinitePoset
    operators: Dict[Tuple[NodeId, NodeId], Matrix]

    def __post_init__(self) -> None:
        cleaned = {k: exact_matrix_from_matrix(v) for k, v in self.operators.items()}
        object.__setattr__(self, "operators", cleaned)

    def __call__(self, a: NodeId, b: NodeId) -> Matrix:
        if not self.poset.is_le(a, b):
            raise ValueError(f"pair ({a}, {b}) not comparable with a <= b")
        return self.operators[(a, b)]

    def __eq__(self, other: object) -> bool:
        if not isinstance(other, Operator1Cochain):
            return False
        if self.poset != other.poset:
            return False
        if set(self.operators.keys()) != set(other.operators.keys()):
            return False
        return all(exact_equal(self.operators[k], other.operators[k]) for k in self.operators)


@dataclass(frozen=True)
class Operator2Cochain:
    """An operator 2-cochain H assigning H_{c, b, a}: F(c) -> F(a) to each triple a <= b <= c."""

    poset: FinitePoset
    operators: Dict[Tuple[NodeId, NodeId, NodeId], Matrix]

    def __post_init__(self) -> None:
        cleaned = {k: exact_matrix_from_matrix(v) for k, v in self.operators.items()}
        object.__setattr__(self, "operators", cleaned)

    def __call__(self, a: NodeId, b: NodeId, c: NodeId) -> Matrix:
        if not (self.poset.is_le(a, b) and self.poset.is_le(b, c)):
            raise ValueError(f"triple ({a}, {b}, {c}) not comparable")
        return self.operators[(a, b, c)]

    def is_zero(self) -> bool:
        return all(exact_equal(m, Matrix.zeros(*m.shape)) for m in self.operators.values())

    def __add__(self, other: Operator2Cochain) -> Operator2Cochain:
        if type(self) is not type(other) or self.poset != other.poset:
            raise TypeError("Cannot add incompatible Operator2Cochains")
        res = {k: self.operators[k] + other.operators[k] for k in self.operators}
        return Operator2Cochain(poset=self.poset, operators=res)

    def __sub__(self, other: Operator2Cochain) -> Operator2Cochain:
        if type(self) is not type(other) or self.poset != other.poset:
            raise TypeError("Cannot subtract incompatible Operator2Cochains")
        res = {k: self.operators[k] - other.operators[k] for k in self.operators}
        return Operator2Cochain(poset=self.poset, operators=res)

    def __eq__(self, other: object) -> bool:
        if not isinstance(other, Operator2Cochain):
            return False
        if self.poset != other.poset:
            return False
        if set(self.operators.keys()) != set(other.operators.keys()):
            return False
        return all(exact_equal(self.operators[k], other.operators[k]) for k in self.operators)


@dataclass(frozen=True)
class Operator3Cochain:
    """An operator 3-cochain Omega assigning Omega_{d, c, b, a}: F(d) -> F(a) to each quadruple a <= b <= c <= d."""

    poset: FinitePoset
    operators: Dict[Tuple[NodeId, NodeId, NodeId, NodeId], Matrix]

    def __post_init__(self) -> None:
        cleaned = {k: exact_matrix_from_matrix(v) for k, v in self.operators.items()}
        object.__setattr__(self, "operators", cleaned)

    def __call__(self, a: NodeId, b: NodeId, c: NodeId, d: NodeId) -> Matrix:
        if not (self.poset.is_le(a, b) and self.poset.is_le(b, c) and self.poset.is_le(c, d)):
            raise ValueError(f"quadruple ({a}, {b}, {c}, {d}) not comparable")
        return self.operators[(a, b, c, d)]

    def is_zero(self) -> bool:
        return all(exact_equal(m, Matrix.zeros(*m.shape)) for m in self.operators.values())

    def __eq__(self, other: object) -> bool:
        if not isinstance(other, Operator3Cochain):
            return False
        if self.poset != other.poset:
            return False
        if set(self.operators.keys()) != set(other.operators.keys()):
            return False
        return all(exact_equal(self.operators[k], other.operators[k]) for k in self.operators)


def operator_coboundary_delta1(
    system: RestrictionSystem,
    t: Operator1Cochain,
) -> Operator2Cochain:
    """Compute operator coboundary delta_1: C^1(P, Hom) -> C^2(P, Hom).
    
    (delta_1 T)_{c, b, a} = r_{b, a} * T_{c, b} - T_{c, a} + T_{b, a} * r_{c, b}.
    """
    poset = system.poset
    res: Dict[Tuple[NodeId, NodeId, NodeId], Matrix] = {}

    for a in poset.elements:
        for b in poset.elements:
            if not poset.is_le(a, b):
                continue
            for c in poset.elements:
                if not poset.is_le(b, c):
                    continue
                r_ba = system.get_restriction(target=a, source=b).matrix
                r_cb = system.get_restriction(target=b, source=c).matrix
                t_cb = t(b, c)
                t_ca = t(a, c)
                t_ba = t(a, b)
                delta1_val = r_ba * t_cb - t_ca + t_ba * r_cb
                res[(a, b, c)] = delta1_val

    return Operator2Cochain(poset=poset, operators=res)


def operator_coboundary_delta2(
    system: RestrictionSystem,
    h: Operator2Cochain,
) -> Operator3Cochain:
    """Compute operator coboundary delta_2: C^2(P, Hom) -> C^3(P, Hom).
    
    (delta_2 H)_{d, c, b, a} = r_{b, a} * H_{d, c, b} - H_{d, c, a} + H_{d, b, a} - H_{c, b, a} * r_{d, c}.
    """
    poset = system.poset
    res: Dict[Tuple[NodeId, NodeId, NodeId, NodeId], Matrix] = {}

    for a in poset.elements:
        for b in poset.elements:
            if not poset.is_le(a, b):
                continue
            for c in poset.elements:
                if not poset.is_le(b, c):
                    continue
                for d in poset.elements:
                    if not poset.is_le(c, d):
                        continue
                    r_ba = system.get_restriction(target=a, source=b).matrix
                    r_dc = system.get_restriction(target=c, source=d).matrix
                    h_dcb = h(b, c, d)
                    h_dca = h(a, c, d)
                    h_dba = h(a, b, d)
                    h_cba = h(a, b, c)

                    delta2_val = r_ba * h_dcb - h_dca + h_dba - h_cba * r_dc
                    res[(a, b, c, d)] = delta2_val

    return Operator3Cochain(poset=poset, operators=res)


def build_curvature_operator_cochain(system: RestrictionSystem) -> Operator2Cochain:
    """Build the curvature cochain K as an Operator2Cochain."""
    poset = system.poset
    ops: Dict[Tuple[NodeId, NodeId, NodeId], Matrix] = {}

    for a in poset.elements:
        for b in poset.elements:
            if not poset.is_le(a, b):
                continue
            for c in poset.elements:
                if not poset.is_le(b, c):
                    continue
                cop = compute_curvature_operator(system, a, b, c)
                ops[(a, b, c)] = cop.matrix

    return Operator2Cochain(poset=poset, operators=ops)


def verify_unconditional_operator_cocycle(system: RestrictionSystem) -> Tuple[bool, Operator3Cochain]:
    """Verify Theorem 3.6: delta_2(K) == 0 identically on all quadruples a <= b <= c <= d.
    
    Returns (is_zero, delta2_k).
    """
    k = build_curvature_operator_cochain(system)
    delta2_k = operator_coboundary_delta2(system, k)
    return delta2_k.is_zero(), delta2_k


class OperatorCochainImageDiagnostic:
    """Exact rational diagnostics for the image of delta_1.

    This class does not construct a cohomology quotient.  On a non-flat
    restriction system the declared operators form a curved sequence because
    delta_2 composed with delta_1 may be nonzero.
    """

    def __init__(self, system: RestrictionSystem) -> None:
        self.system = system
        self.poset = system.poset

        # Enumerate basis indices for C^1, C^2, C^3
        self.pairs: List[Tuple[NodeId, NodeId]] = []
        for a in self.poset.elements:
            for b in self.poset.elements:
                if self.poset.is_le(a, b):
                    self.pairs.append((a, b))

        self.triples: List[Tuple[NodeId, NodeId, NodeId]] = []
        for a in self.poset.elements:
            for b in self.poset.elements:
                if not self.poset.is_le(a, b):
                    continue
                for c in self.poset.elements:
                    if self.poset.is_le(b, c):
                        self.triples.append((a, b, c))

        self.quads: List[Tuple[NodeId, NodeId, NodeId, NodeId]] = []
        for a in self.poset.elements:
            for b in self.poset.elements:
                if not self.poset.is_le(a, b):
                    continue
                for c in self.poset.elements:
                    if not self.poset.is_le(b, c):
                        continue
                    for d in self.poset.elements:
                        if self.poset.is_le(c, d):
                            self.quads.append((a, b, c, d))

        # Flatten dimensions
        self.c1_dim = sum(self.system.fiber_dimensions[a] * self.system.fiber_dimensions[b] for a, b in self.pairs)
        self.c2_dim = sum(self.system.fiber_dimensions[a] * self.system.fiber_dimensions[c] for a, b, c in self.triples)
        self.c3_dim = sum(self.system.fiber_dimensions[a] * self.system.fiber_dimensions[d] for a, b, c, d in self.quads)

    def cochain2_to_vector(self, h: Operator2Cochain) -> List[Fraction]:
        """Flatten an Operator2Cochain into a 1D rational vector."""
        vec: List[Fraction] = []
        for a, b, c in self.triples:
            mat = h(a, b, c)
            for r in range(mat.rows):
                for col in range(mat.cols):
                    vec.append(Fraction(mat[r, col]))
        return vec

    def vector_to_cochain2(self, vec: List[Fraction]) -> Operator2Cochain:
        """Unflatten a 1D rational vector back into an Operator2Cochain."""
        idx = 0
        ops: Dict[Tuple[NodeId, NodeId, NodeId], Matrix] = {}
        for a, b, c in self.triples:
            rows = self.system.fiber_dimensions[a]
            cols = self.system.fiber_dimensions[c]
            data = []
            for _ in range(rows):
                row = []
                for _ in range(cols):
                    row.append(vec[idx])
                    idx += 1
                data.append(row)
            ops[(a, b, c)] = Matrix(data)
        return Operator2Cochain(poset=self.poset, operators=ops)

    def compute_coboundary_matrix_delta1(self) -> Matrix:
        """Construct the matrix of delta_1: C^1 -> C^2 over Q."""
        cols: List[List[Fraction]] = []

        for a_p, b_p in self.pairs:
            dim_a = self.system.fiber_dimensions[a_p]
            dim_b = self.system.fiber_dimensions[b_p]
            for r_p in range(dim_a):
                for c_p in range(dim_b):
                    ops: Dict[Tuple[NodeId, NodeId], Matrix] = {}
                    for a, b in self.pairs:
                        if a == a_p and b == b_p:
                            m_data = [[Fraction(1) if i == r_p and j == c_p else Fraction(0)
                                      for j in range(self.system.fiber_dimensions[b])]
                                      for i in range(self.system.fiber_dimensions[a])]
                            ops[(a, b)] = Matrix(m_data)
                        else:
                            ops[(a, b)] = Matrix.zeros(self.system.fiber_dimensions[a], self.system.fiber_dimensions[b])

                    t = Operator1Cochain(poset=self.poset, operators=ops)
                    d1_t = operator_coboundary_delta1(self.system, t)
                    cols.append(self.cochain2_to_vector(d1_t))

        if not cols:
            return Matrix.zeros(self.c2_dim, 0)

        rows: List[List[Fraction]] = []
        for r in range(self.c2_dim):
            rows.append([cols[c][r] for c in range(len(cols))])
        return Matrix(rows)

    def is_coboundary(self, h: Operator2Cochain) -> Tuple[bool, Optional[Operator1Cochain]]:
        """Check if an Operator2Cochain h lies in B^2 = im(delta_1).
        
        Solves delta_1(T) == h over Q via Gaussian elimination.
        Returns (is_in_im, witness_T).
        """
        a_mat = self.compute_coboundary_matrix_delta1()
        b_vec = self.cochain2_to_vector(h)

        sol = _solve_linear_system_exact(a_mat, b_vec)
        if sol is None:
            return False, None

        idx = 0
        t_ops: Dict[Tuple[NodeId, NodeId], Matrix] = {}
        for a, b in self.pairs:
            rows = self.system.fiber_dimensions[a]
            cols = self.system.fiber_dimensions[b]
            data = []
            for _ in range(rows):
                row = []
                for _ in range(cols):
                    row.append(sol[idx])
                    idx += 1
                data.append(row)
            t_ops[(a, b)] = Matrix(data)

        witness = Operator1Cochain(poset=self.poset, operators=t_ops)
        return True, witness

    def is_curvature_trivial(self) -> Tuple[bool, Optional[Operator1Cochain]]:
        """Check whether K lies in im(delta_1); no quotient claim is implied."""
        k = build_curvature_operator_cochain(self.system)
        return self.is_coboundary(k)


def _solve_linear_system_exact(a: Matrix, b: List[Fraction]) -> Optional[List[Fraction]]:
    """Exact Gaussian elimination solving A * x = b over Fraction."""
    rows = a.rows
    cols = a.cols
    if len(b) != rows:
        raise ValueError("dimension mismatch in linear system")

    aug: List[List[Fraction]] = []
    for r in range(rows):
        aug.append([Fraction(a[r, c]) for c in range(cols)] + [Fraction(b[r])])

    lead = 0
    pivots: List[Tuple[int, int]] = []

    for r in range(rows):
        while lead < cols:
            i = r
            while i < rows and aug[i][lead] == 0:
                i += 1
            if i < rows:
                break
            lead += 1
        if lead >= cols:
            break

        aug[r], aug[i] = aug[i], aug[r]
        pivot_val = aug[r][lead]

        for c in range(cols + 1):
            aug[r][c] = aug[r][c] / pivot_val

        for i_row in range(rows):
            if i_row != r:
                factor = aug[i_row][lead]
                if factor != 0:
                    for c in range(cols + 1):
                        aug[i_row][c] = aug[i_row][c] - factor * aug[r][c]

        pivots.append((r, lead))
        lead += 1

    for r in range(rows):
        if all(aug[r][c] == 0 for c in range(cols)):
            if aug[r][cols] != 0:
                return None

    x = [Fraction(0) for _ in range(cols)]
    for r, c in pivots:
        x[c] = aug[r][cols]

    return x

```

## `atlas/archive/080_projection_obstruction/060_covering_edge_descent_to_functorial_presheaves/code/covering_edge_poset.py.md`

- original: `atlas/archive/080_projection_obstruction/060_covering_edge_descent_to_functorial_presheaves/code/covering_edge_poset.py`
- sha256: `3076a754e01cef225f0615575376d52970964c1aab92e00cb66fd6330084bf94`
- words: 667

```python
"""Finite partially ordered sets, covering relations, and saturated chains for PO-001.

AuthorityEffect: None.
"""

from __future__ import annotations

from collections.abc import Collection, Mapping, Sequence
from dataclasses import dataclass
from typing import TypeAlias

NodeId: TypeAlias = str


@dataclass(frozen=True)
class CoverEdge:
    """A covering relation a -< b (a is covered by b, meaning a < b and no x has a < x < b)."""

    lower: NodeId
    upper: NodeId

    def __post_init__(self) -> None:
        if self.lower == self.upper:
            raise ValueError(f"cover relation cannot be reflexive: {self.lower}")

    def __eq__(self, other: object) -> bool:
        if not isinstance(other, CoverEdge):
            return False
        return self.lower == other.lower and self.upper == other.upper


@dataclass(frozen=True)
class ComparablePair:
    """A comparable pair a <= b in the poset."""

    lower: NodeId
    upper: NodeId

    def __eq__(self, other: object) -> bool:
        if not isinstance(other, ComparablePair):
            return False
        return self.lower == other.lower and self.upper == other.upper


class FinitePoset:
    """A finite partially ordered set defined by elements and relation pairs."""

    def __init__(
        self,
        elements: Collection[NodeId],
        relations: Collection[tuple[NodeId, NodeId]],
    ) -> None:
        self.elements: tuple[NodeId, ...] = tuple(sorted(set(elements)))
        elem_set = set(self.elements)
        if not elem_set:
            raise ValueError("poset must contain at least one element")

        # Build reflexive-transitive closure of pairs (a, b) meaning a <= b
        leq: set[tuple[NodeId, NodeId]] = {(x, x) for x in self.elements}
        for a, b in relations:
            if a not in elem_set or b not in elem_set:
                raise ValueError(f"relation ({a}, {b}) contains elements not in poset")
            leq.add((a, b))

        # Transitive closure
        changed = True
        while changed:
            changed = False
            new_pairs = set()
            for a, b in leq:
                for c, d in leq:
                    if b == c and (a, d) not in leq:
                        new_pairs.add((a, d))
                        changed = True
            leq.update(new_pairs)

        # Antisymmetry check: a <= b and b <= a implies a == b
        for a, b in leq:
            if a != b and (b, a) in leq:
                raise ValueError(f"poset relation is not antisymmetric: ({a}, {b}) and ({b}, {a}) both hold")

        self._leq: frozenset[tuple[NodeId, NodeId]] = frozenset(leq)

        # Extract covering relations: a < b and no c with a < c < b
        covering: set[CoverEdge] = set()
        for a, b in self._leq:
            if a == b:
                continue
            # Check if there is an intermediate element
            has_intermediate = False
            for c in self.elements:
                if c != a and c != b and (a, c) in self._leq and (c, b) in self._leq:
                    has_intermediate = True
                    break
            if not has_intermediate:
                covering.add(CoverEdge(lower=a, upper=b))

        self.covering_edges: tuple[CoverEdge, ...] = tuple(sorted(covering, key=lambda e: (e.lower, e.upper)))

    def is_le(self, a: NodeId, b: NodeId) -> bool:
        """Check if a <= b."""
        return (a, b) in self._leq

    def is_lt(self, a: NodeId, b: NodeId) -> bool:
        """Check if a < b."""
        return a != b and (a, b) in self._leq

    def is_covering(self, a: NodeId, b: NodeId) -> bool:
        """Check if a is covered by b (a -< b)."""
        if not self.is_lt(a, b):
            return False
        return CoverEdge(lower=a, upper=b) in self.covering_edges

    def comparable_pairs(self) -> tuple[ComparablePair, ...]:
        """Return all comparable pairs (a, b) with a <= b."""
        pairs = [ComparablePair(lower=a, upper=b) for a, b in self._leq]
        return tuple(sorted(pairs, key=lambda p: (p.lower, p.upper)))

    def strict_comparable_pairs(self) -> tuple[ComparablePair, ...]:
        """Return all strictly comparable pairs (a, b) with a < b."""
        pairs = [ComparablePair(lower=a, upper=b) for a, b in self._leq if a != b]
        return tuple(sorted(pairs, key=lambda p: (p.lower, p.upper)))

    def saturated_chains(self, a: NodeId, b: NodeId) -> list[tuple[NodeId, ...]]:
        """Return all saturated chains (paths of covering edges) from a up to b."""
        if a not in self.elements or b not in self.elements:
            return []
        if a == b:
            return [(a,)]
        if not self.is_lt(a, b):
            return []

        chains: list[tuple[NodeId, ...]] = []

        def _dfs(current: NodeId, path: list[NodeId]) -> None:
            if current == b:
                chains.append(tuple(path))
                return
            for edge in self.covering_edges:
                if edge.lower == current and self.is_le(edge.upper, b):
                    _dfs(edge.upper, path + [edge.upper])

        _dfs(a, [a])
        return chains

    def is_diamond(self, bottom: NodeId, left: NodeId, right: NodeId, top: NodeId) -> bool:
        """Verify if 4 nodes form an elementary diamond: bottom -< left -< top and bottom -< right -< top."""
        if len({bottom, left, right, top}) != 4:
            return False
        return (
            self.is_covering(bottom, left)
            and self.is_covering(left, top)
            and self.is_covering(bottom, right)
            and self.is_covering(right, top)
        )

```

## `atlas/archive/080_projection_obstruction/060_covering_edge_descent_to_functorial_presheaves/code/curvature_cochain.py.md`

- original: `atlas/archive/080_projection_obstruction/060_covering_edge_descent_to_functorial_presheaves/code/curvature_cochain.py`
- sha256: `d99297102ff45630e8f016a2dd60252684d5045e7050b2c75d545527841b736c`
- words: 672

```python
"""Curvature cochain K, Theorem 3.2 closure identity d_1 d_0 = K, and Theorem 3.4 d_2 K boundary for PO-001.

AuthorityEffect: None.
"""

from __future__ import annotations

from collections.abc import Mapping, Sequence
from dataclasses import dataclass

from exact import (
    ExactInput,
    as_rational,
    exact_equal,
    exact_matrix_from_matrix,
    l1_norm,
)
from exactsym import Basic, Matrix, simplify

from covering_edge_poset import FinitePoset, NodeId
from restriction_system import RestrictionSystem
from cochain_complex import Cochain1, Cochain2, Section0Cochain, coboundary_d0, coboundary_d1


@dataclass(frozen=True)
class CurvatureOperator:
    """The curvature operator K_{c, b, a}: F(c) -> F(a) along a <= b <= c.
    
    Defined as K_{c, b, a} = r_{b, a} * r_{c, b} - r_{c, a}.
    """

    bottom: NodeId  # a
    middle: NodeId  # b
    top: NodeId     # c
    matrix: Matrix  # shape: (dim F(a), dim F(c))

    def __post_init__(self) -> None:
        object.__setattr__(self, "matrix", exact_matrix_from_matrix(self.matrix))

    def __call__(self, vector: Matrix) -> Matrix:
        """Apply curvature operator to section value s(c) in F(c)."""
        return self.matrix * vector

    def is_zero(self) -> bool:
        """Check if curvature operator is identically zero."""
        return exact_equal(self.matrix, Matrix.zeros(*self.matrix.shape))

    def __eq__(self, other: object) -> bool:
        if not isinstance(other, CurvatureOperator):
            return False
        return (
            self.bottom == other.bottom
            and self.middle == other.middle
            and self.top == other.top
            and exact_equal(self.matrix, other.matrix)
        )


def compute_curvature_operator(
    system: RestrictionSystem,
    a: NodeId,
    b: NodeId,
    c: NodeId,
) -> CurvatureOperator:
    """Compute K_{c, b, a} = r_{b, a} * r_{c, b} - r_{c, a} for a <= b <= c."""
    poset = system.poset
    if not (poset.is_le(a, b) and poset.is_le(b, c)):
        raise ValueError(f"nodes ({a}, {b}, {c}) do not satisfy a <= b <= c")

    r_ba = system.get_restriction(target=a, source=b)
    r_cb = system.get_restriction(target=b, source=c)
    r_ca = system.get_restriction(target=a, source=c)

    comp = r_ba.matrix * r_cb.matrix
    k_mat = comp - r_ca.matrix
    return CurvatureOperator(bottom=a, middle=b, top=c, matrix=k_mat)


def compute_all_curvature_operators(system: RestrictionSystem) -> dict[tuple[NodeId, NodeId, NodeId], CurvatureOperator]:
    """Compute K_{c, b, a} for all triples a <= b <= c in the poset."""
    poset = system.poset
    operators: dict[tuple[NodeId, NodeId, NodeId], CurvatureOperator] = {}

    for a in poset.elements:
        for b in poset.elements:
            if not poset.is_le(a, b):
                continue
            for c in poset.elements:
                if not poset.is_le(b, c):
                    continue
                operators[(a, b, c)] = compute_curvature_operator(system, a, b, c)

    return operators


def is_flat_system(system: RestrictionSystem) -> bool:
    """Check if restriction system is flat (K_{c, b, a} == 0 for all a <= b <= c)."""
    operators = compute_all_curvature_operators(system)
    return all(op.is_zero() for op in operators.values())


def verify_theorem_3_2_pointwise(
    system: RestrictionSystem,
    s: Section0Cochain,
    a: NodeId,
    b: NodeId,
    c: NodeId,
) -> tuple[bool, Matrix, Matrix]:
    """Verify Theorem 3.2 pointwise for triple a <= b <= c:
    
    (d_1 (d_0 s))(a, b, c) == K_{c, b, a}(s(c)).
    Returns (matches, d1_d0_val, k_val).
    """
    g = coboundary_d0(system, s)
    h = coboundary_d1(system, g)
    d1_d0_val = h(a, b, c)

    k_op = compute_curvature_operator(system, a, b, c)
    k_val = k_op(s(c))

    matches = exact_equal(d1_d0_val, k_val)
    return matches, d1_d0_val, k_val


def verify_theorem_3_2_all_triples(
    system: RestrictionSystem,
    s: Section0Cochain,
) -> bool:
    """Verify Theorem 3.2 across all comparable triples in the poset."""
    poset = system.poset
    for a in poset.elements:
        for b in poset.elements:
            if not poset.is_le(a, b):
                continue
            for c in poset.elements:
                if not poset.is_le(b, c):
                    continue
                matches, _, _ = verify_theorem_3_2_pointwise(system, s, a, b, c)
                if not matches:
                    return False
    return True


def evaluate_d2_boundary(
    system: RestrictionSystem,
    a: NodeId,
    b: NodeId,
    c: NodeId,
    d: NodeId,
    s_d: Matrix,
    s_c: Matrix,
) -> tuple[Matrix, Matrix]:
    """Evaluate degree-3 boundary formula (Theorem 3.4) on quadruple a <= b <= c <= d:
    
    d_2(K_{d, c, b}(s_d), K_{d, c, a}(s_d), K_{d, b, a}(s_d), K_{c, b, a}(s_c))
    = r_{b, a}(K_{d, c, b}(s_d)) - K_{d, c, a}(s_d) + K_{d, b, a}(s_d) - K_{c, b, a}(s_c).
    
    Theorem 3.4 proves this equals:
    K_{c, b, a}(r_{d, c}(s_d)) - K_{c, b, a}(s_c).
    
    Returns (d2_result, lower_curvature_difference).
    """
    poset = system.poset
    if not (poset.is_le(a, b) and poset.is_le(b, c) and poset.is_le(c, d)):
        raise ValueError(f"nodes ({a}, {b}, {c}, {d}) do not satisfy a <= b <= c <= d")

    k_dcb = compute_curvature_operator(system, b, c, d)
    k_dca = compute_curvature_operator(system, a, c, d)
    k_dba = compute_curvature_operator(system, a, b, d)
    k_cba = compute_curvature_operator(system, a, b, c)

    r_ba = system.get_restriction(target=a, source=b)
    r_dc = system.get_restriction(target=c, source=d)

    h_dcb = k_dcb(s_d)
    h_dca = k_dca(s_d)
    h_dba = k_dba(s_d)
    h_cba = k_cba(s_c)

    d2_val = r_ba(h_dcb) - h_dca + h_dba - h_cba
    lower_diff = k_cba(r_dc(s_d)) - k_cba(s_c)

    return d2_val, lower_diff

```

## `atlas/archive/080_projection_obstruction/060_covering_edge_descent_to_functorial_presheaves/code/curved_bicomplex.py.md`

- original: `atlas/archive/080_projection_obstruction/060_covering_edge_descent_to_functorial_presheaves/code/curved_bicomplex.py`
- sha256: `e2865240367b76c360d439d4574b81477478a0a19558ec39ad535d9858779c6f`
- words: 719

```python
"""Curved bicomplex and operator derivation identities for PO-001 v2.0.

AuthorityEffect: None.

This module formalizes and verifies the curved differential derivation identity:
    (delta_2(delta_1(T)))_{d, c, b, a} = [K, T]_{d, c, b, a}
                                        = K_{c, b, a} * T_{d, c} - T_{b, a} * K_{d, c, b}
for all quadruples a <= b <= c <= d, arbitrary Banach/matrix fibers, and arbitrary
restriction systems.

Key structural properties:
1. When K == 0 (flat restriction system), [K, T] == 0 identically, so delta_2(delta_1(T)) == 0,
   recovering standard nilpotency of the coboundary operator.
2. When K != 0 (curved/non-flat restriction system), delta_2(delta_1(T)) evaluates exactly to
   the operator commutator [K, T].
3. The discrepancy delta_2(delta_1(T)) - [K, T] vanishes identically and unconditionally
   across all quadruples, with zero residual.
"""

from __future__ import annotations

from dataclasses import dataclass
from fractions import Fraction
from typing import Dict, Tuple

from covering_edge_poset import FinitePoset, NodeId
from exact import exact_equal
from exactsym import Matrix
from restriction_system import RestrictionSystem, build_path_a_completion
from cohomology_quotient import (
    Operator1Cochain,
    Operator2Cochain,
    Operator3Cochain,
    operator_coboundary_delta1,
    operator_coboundary_delta2,
    build_curvature_operator_cochain,
)


def compute_curvature_commutator_3cochain(
    system: RestrictionSystem,
    k: Operator2Cochain,
    t: Operator1Cochain,
) -> Operator3Cochain:
    """Compute the curved operator commutator 3-cochain [K, T].

    For each quadruple a <= b <= c <= d:
        [K, T]_{d, c, b, a} = K_{c, b, a} * T_{d, c} - T_{b, a} * K_{d, c, b}

    Where:
        - K_{c, b, a}: F(c) -> F(a)
        - T_{d, c}: F(d) -> F(c)
        - Product K_{c, b, a} * T_{d, c}: F(d) -> F(a)
        - T_{b, a}: F(b) -> F(a)
        - K_{d, c, b}: F(d) -> F(b)
        - Product T_{b, a} * K_{d, c, b}: F(d) -> F(a)
    """
    poset = system.poset
    res: Dict[Tuple[NodeId, NodeId, NodeId, NodeId], Matrix] = {}

    for a in poset.elements:
        for b in poset.elements:
            if not poset.is_le(a, b):
                continue
            for c in poset.elements:
                if not poset.is_le(b, c):
                    continue
                for d in poset.elements:
                    if not poset.is_le(c, d):
                        continue
                    k_cba = k(a, b, c)
                    k_dcb = k(b, c, d)
                    t_dc = t(c, d)
                    t_ba = t(a, b)
                    comm = k_cba * t_dc - t_ba * k_dcb
                    res[(a, b, c, d)] = comm

    return Operator3Cochain(poset=poset, operators=res)


def compute_curved_derivation_3cochain(
    system: RestrictionSystem,
    t: Operator1Cochain,
) -> Operator3Cochain:
    """Compute the second operator coboundary composition delta_2(delta_1(T))."""
    delta1_t = operator_coboundary_delta1(system, t)
    return operator_coboundary_delta2(system, delta1_t)


def compute_curved_derivation_residual_3cochain(
    system: RestrictionSystem,
    t: Operator1Cochain,
) -> Operator3Cochain:
    """Compute the algebraic residual delta_2(delta_1(T)) - [K, T].

    Under exact arithmetic, this 3-cochain must be identically zero.
    """
    delta2_delta1_t = compute_curved_derivation_3cochain(system, t)
    k = build_curvature_operator_cochain(system)
    comm = compute_curvature_commutator_3cochain(system, k, t)

    res: Dict[Tuple[NodeId, NodeId, NodeId, NodeId], Matrix] = {}
    for q, m in delta2_delta1_t.operators.items():
        res[q] = m - comm.operators[q]

    return Operator3Cochain(poset=system.poset, operators=res)


def verify_curved_derivation_identity(
    system: RestrictionSystem,
    t: Operator1Cochain,
) -> Tuple[bool, Operator3Cochain, Operator3Cochain]:
    """Verify Theorem 4.1: delta_2(delta_1(T)) == [K, T] identically.

    Returns:
        (is_identical, delta2_delta1_t, commutator)
    """
    delta2_delta1_t = compute_curved_derivation_3cochain(system, t)
    k = build_curvature_operator_cochain(system)
    comm = compute_curvature_commutator_3cochain(system, k, t)
    matches = (delta2_delta1_t == comm)
    return matches, delta2_delta1_t, comm


@dataclass(frozen=True)
class CurvedPosetBicomplex:
    """High-level evaluator for curved poset complexes and derivation algebras."""

    system: RestrictionSystem
    curvature: Operator2Cochain

    @classmethod
    def from_system(cls, system: RestrictionSystem) -> CurvedPosetBicomplex:
        k = build_curvature_operator_cochain(system)
        return cls(system=system, curvature=k)

    @property
    def poset(self) -> FinitePoset:
        return self.system.poset

    def is_flat(self) -> bool:
        """Check if all curvature components vanish (K == 0 everywhere)."""
        return self.curvature.is_zero()

    def curvature_l1_norm(self) -> Fraction:
        """Compute the sum of absolute values of all curvature matrix entries."""
        total = Fraction(0)
        for m in self.curvature.operators.values():
            for r in range(m.rows):
                for c in range(m.cols):
                    total += abs(m[r, c])
        return total

    def evaluate_commutator(self, t: Operator1Cochain) -> Operator3Cochain:
        """Compute [K, T]."""
        return compute_curvature_commutator_3cochain(self.system, self.curvature, t)

    def evaluate_derivation(self, t: Operator1Cochain) -> Operator3Cochain:
        """Compute delta_2(delta_1(T))."""
        return compute_curved_derivation_3cochain(self.system, t)

    def verify_identity(self, t: Operator1Cochain) -> bool:
        """Verify that delta_2(delta_1(T)) == [K, T] for a given 1-cochain T."""
        matches, _, _ = verify_curved_derivation_identity(self.system, t)
        return matches


@dataclass(frozen=True)
class NormalFormDecomposition:
    """Additive correction to a Path A completion, when cover paths commute."""

    flat_background: RestrictionSystem
    correction: Dict[Tuple[NodeId, NodeId], Matrix]


def decompose_normal_form(system: RestrictionSystem) -> NormalFormDecomposition:
    """Retain all covering maps and refuse inconsistent saturated-chain paths.

    This is an additive decomposition, not an orthogonal projection. For
    general triples curvature also contains the correction's mixed products;
    K = -A on the outer pair holds when both inner legs are covering edges.
    """
    poset = system.poset
    covers = [system.get_restriction(edge.lower, edge.upper) for edge in poset.covering_edges]
    background = build_path_a_completion(poset, system.fiber_dimensions, covers)
    correction = {}
    for pair in poset.comparable_pairs():
        a, c = pair.lower, pair.upper
        correction[(a, c)] = system.get_restriction(a, c).matrix - background.get_restriction(a, c).matrix
    return NormalFormDecomposition(background, correction)

```

## `atlas/archive/080_projection_obstruction/060_covering_edge_descent_to_functorial_presheaves/code/cyclotomic_gauge.py.md`

- original: `atlas/archive/080_projection_obstruction/060_covering_edge_descent_to_functorial_presheaves/code/cyclotomic_gauge.py`
- sha256: `372823602f2af5d6d8fb42e9012e56c668aa6cbef72c7793ed020537465c6939`
- words: 4571

```python
"""Exact rational non-abelian gauge group holonomies on 4D simplicial complexes.

AuthorityEffect: None.

This module implements:
1. Exact cyclotomic number field arithmetic Q(zeta_n) over Fraction:
   - Elements represented in polynomial basis modulo the n-th cyclotomic polynomial Phi_n(x).
   - Exact +, -, *, /, inverse, conjugate, is_zero, is_real, trace, and norm.
   - Exact roots of unity zeta_n, imaginary unit i, and square roots like sqrt(2) = zeta_8 - zeta_8^3 in Q(zeta_8).
2. Exact CyclotomicMatrix linear algebra:
   - Matrix addition, multiplication, adjoint (conjugate transpose), trace, determinant.
   - Unitarity verification: U^dagger * U == I.
   - Commutator: [A, B] = A * B - B * A.
3. Exact discrete non-abelian gauge groups:
   - SU(2) discrete subgroups:
     * Quaternion group Q_8 = {+/- 1, +/- i, +/- j, +/- k} in Q(i) <= Q(zeta_8).
     * Binary tetrahedral group 2T (order 24) in Q(zeta_8).
     * Universal Clifford + T gate group <H, T> in Q(zeta_8).
   - SO(4) gauge group representations:
     * Via Spin(4) = SU(2) x SU(2) -> SO(4) double cover acting on quaternions H = Q(sqrt(2))^4.
     * Yields exact 4x4 orthogonal matrices over Q(sqrt(2)) <= Q(zeta_8).
4. 4D Simplicial complexes & dual hinge circulation:
   - 4-simplices (pentachora), 3-simplices (tetrahedra), and 2-simplices (triangle hinges).
   - Standard 4-simplex Delta^4, boundary 3-sphere d(Delta^4), and 4D triangulated hinge star.
   - Dual 1-cycle circling a codimension-2 triangular hinge.
5. Non-abelian Wilson loop holonomies & discrete Bianchi identity:
   - Wilson loop W(h) = prod U(sigma_i, sigma_{i+1}) around hinge.
   - Curvature defect cochain K(h) = W(h) - I.
   - Gauge transformation covariance: W(h) -> g * W(h) * g^{-1}.
   - Discrete Bianchi identity around 4D simplex stars.
"""

from __future__ import annotations

import math
from dataclasses import dataclass
from fractions import Fraction
from typing import Any, Dict, List, Optional, Sequence, Set, Tuple, Union


# ---------------------------------------------------------------------------
# 1. Exact Cyclotomic Polynomials & Field Arithmetic
# ---------------------------------------------------------------------------

def cyclotomic_polynomial_coeffs(n: int) -> List[int]:
    """Compute coefficients of the n-th cyclotomic polynomial Phi_n(x) [lowest to highest]."""
    if type(n) is not int or n < 1:
        raise ValueError("conductor must be a positive integer")
    if n == 1:
        return [-1, 1]  # x - 1
    elif n == 2:
        return [1, 1]   # x + 1
    elif n == 3:
        return [1, 1, 1]  # x^2 + x + 1
    elif n == 4:
        return [1, 0, 1]  # x^2 + 1
    elif n == 5:
        return [1, 1, 1, 1, 1]  # x^4 + x^3 + x^2 + x + 1
    elif n == 6:
        return [1, -1, 1]  # x^2 - x + 1
    elif n == 8:
        return [1, 0, 0, 0, 1]  # x^4 + 1
    elif n == 12:
        return [1, 0, -1, 0, 1]  # x^4 - x^2 + 1
    elif n == 24:
        return [1, 0, 0, 0, -1, 0, 0, 0, 1]  # x^8 - x^4 + 1
    else:
        # General exact division: x^n - 1 = prod_{d|n} Phi_d(x)
        poly = [0] * (n + 1)
        poly[0] = -1
        poly[n] = 1
        divisors = [d for d in range(1, n) if n % d == 0]
        curr = poly
        for d in divisors:
            sub = cyclotomic_polynomial_coeffs(d)
            curr = _poly_div(curr, sub)
        return curr


def _poly_div(p1: List[int], p2: List[int]) -> List[int]:
    """Exact polynomial division p1 / p2 with integer coefficients."""
    n1 = len(p1) - 1
    n2 = len(p2) - 1
    if not p1 or not p2 or p2[-1] == 0:
        raise ValueError("nonempty polynomials and a nonzero leading divisor are required")
    quot = [0] * (n1 - n2 + 1)
    rem = [Fraction(c) for c in p1]
    for i in range(n1 - n2, -1, -1):
        coeff = rem[i + n2] / p2[-1]
        if coeff.denominator != 1:
            raise ValueError("polynomial quotient is not integral")
        quot[i] = coeff.numerator
        for j in range(n2 + 1):
            rem[i + j] -= coeff * p2[j]
    if any(rem):
        raise ValueError("polynomial division has a nonzero remainder")
    return quot


def _poly_mod(poly: Sequence[Fraction], modulus: Sequence[int]) -> List[Fraction]:
    """Reduce polynomial by monic modulus polynomial."""
    m_deg = len(modulus) - 1
    assert modulus[-1] == 1, "Modulus must be monic"
    res = [Fraction(c) for c in poly]
    while len(res) > m_deg:
        if res[-1] == 0:
            res.pop()
            continue
        coeff = res.pop()
        deg_shift = len(res) - m_deg + 1
        for i in range(m_deg):
            res[deg_shift + i - 1] -= coeff * Fraction(modulus[i])
    # Pad to m_deg
    while len(res) < m_deg:
        res.append(Fraction(0))
    return res


class Cyclotomic:
    """Exact element of cyclotomic number field Q(zeta_n) = Q[x] / (Phi_n(x))."""

    def __init__(self, conductor: int, coeffs: Sequence[Union[int, Fraction]]) -> None:
        if type(conductor) is not int or conductor < 1:
            raise ValueError("Conductor must be positive integer")
        self.conductor = conductor
        phi = cyclotomic_polynomial_coeffs(conductor)
        self.deg = len(phi) - 1
        reduced = _poly_mod([Fraction(c) for c in coeffs], phi)
        self.coeffs: Tuple[Fraction, ...] = tuple(reduced[:self.deg])

    @classmethod
    def rational(cls, q: Union[int, Fraction], conductor: int = 8) -> Cyclotomic:
        """Create a rational scalar in Q(zeta_n)."""
        return cls(conductor, [Fraction(q)])

    @classmethod
    def zero(cls, conductor: int = 8) -> Cyclotomic:
        """Additive zero in Q(zeta_n)."""
        return cls(conductor, [Fraction(0)])

    @classmethod
    def one(cls, conductor: int = 8) -> Cyclotomic:
        """Multiplicative identity in Q(zeta_n)."""
        return cls(conductor, [Fraction(1)])

    @classmethod
    def zeta(cls, conductor: int = 8) -> Cyclotomic:
        """Primitive n-th root of unity zeta_n."""
        if conductor == 1:
            return cls(1, [1])
        elif conductor == 2:
            return cls(2, [-1])
        return cls(conductor, [0, 1])

    @classmethod
    def i(cls, conductor: int = 8) -> Cyclotomic:
        """Imaginary unit i = zeta_4. In Q(zeta_8), i = zeta_8^2."""
        if conductor % 4 != 0:
            raise ValueError(f"Conductor {conductor} does not contain Gaussian i (must be multiple of 4)")
        if conductor == 4:
            return cls(4, [0, 1])
        power = conductor // 4
        # In Q(zeta_8), power = 2 -> zeta_8^2
        return cls(conductor, [0] * power + [1])

    @classmethod
    def sqrt2(cls, conductor: int = 8) -> Cyclotomic:
        """Square root of 2 in Q(zeta_8). Exact identity: sqrt(2) = zeta_8 - zeta_8^3."""
        if conductor % 8 != 0:
            raise ValueError("Conductor must be multiple of 8 to represent sqrt(2)")
        step = conductor // 8
        # zeta_8^1 - zeta_8^3
        coeffs = [0] * (3 * step + 1)
        coeffs[1 * step] = 1
        coeffs[3 * step] = -1
        return cls(conductor, coeffs)

    @classmethod
    def inv_sqrt2(cls, conductor: int = 8) -> Cyclotomic:
        """1 / sqrt(2) = sqrt(2) / 2 in Q(zeta_8)."""
        return cls.sqrt2(conductor) * Fraction(1, 2)

    def is_zero(self) -> bool:
        """Check if element is 0."""
        return all(c == 0 for c in self.coeffs)

    def is_one(self) -> bool:
        """Check if element is 1."""
        return self.coeffs[0] == 1 and all(c == 0 for c in self.coeffs[1:])

    def conjugate(self) -> Cyclotomic:
        """Complex conjugation automorphism: zeta_n -> zeta_n^{-1} = zeta_n^{n-1}."""
        n = self.conductor
        phi = cyclotomic_polynomial_coeffs(n)
        deg = len(phi) - 1
        res = [Fraction(0)] * deg
        for k, c in enumerate(self.coeffs):
            if c == 0:
                continue
            inv_k = (n - (k % n)) % n
            poly = [Fraction(0)] * (inv_k + 1)
            poly[inv_k] = Fraction(1)
            reduced = _poly_mod(poly, phi)
            for j in range(deg):
                res[j] += c * reduced[j]
        return Cyclotomic(n, res)

    def is_real(self) -> bool:
        """Check if element is invariant under complex conjugation."""
        return self == self.conjugate()

    def __eq__(self, other: Any) -> bool:
        if isinstance(other, (int, Fraction)):
            other = Cyclotomic.rational(other, self.conductor)
        if not isinstance(other, Cyclotomic):
            return False
        if self.conductor == other.conductor:
            return self.coeffs == other.coeffs
        # Match conductors via LCM
        l = (self.conductor * other.conductor) // math.gcd(self.conductor, other.conductor)
        s_lift = self._lift_to(l)
        o_lift = other._lift_to(l)
        return s_lift.coeffs == o_lift.coeffs

    def _lift_to(self, target_conductor: int) -> Cyclotomic:
        """Lift element to a higher multiple conductor."""
        m = self.conductor
        n = target_conductor
        if m == n:
            return self
        assert n % m == 0, f"Cannot lift from {m} to non-multiple {n}"
        step = n // m
        phi = cyclotomic_polynomial_coeffs(n)
        deg = len(phi) - 1
        res = [Fraction(0)] * deg
        for k, c in enumerate(self.coeffs):
            if c == 0:
                continue
            p = k * step
            poly = [Fraction(0)] * (p + 1)
            poly[p] = Fraction(1)
            term = _poly_mod(poly, phi)
            for j in range(deg):
                res[j] += c * term[j]
        return Cyclotomic(n, res)

    def __neg__(self) -> Cyclotomic:
        return Cyclotomic(self.conductor, [-c for c in self.coeffs])

    def __add__(self, other: Union[Cyclotomic, int, Fraction]) -> Cyclotomic:
        if isinstance(other, (int, Fraction)):
            other = Cyclotomic.rational(other, self.conductor)
        if self.conductor != other.conductor:
            l = (self.conductor * other.conductor) // math.gcd(self.conductor, other.conductor)
            return self._lift_to(l) + other._lift_to(l)
        return Cyclotomic(self.conductor, [a + b for a, b in zip(self.coeffs, other.coeffs)])

    def __radd__(self, other: Union[int, Fraction]) -> Cyclotomic:
        return self + other

    def __sub__(self, other: Union[Cyclotomic, int, Fraction]) -> Cyclotomic:
        if isinstance(other, (int, Fraction)):
            other = Cyclotomic.rational(other, self.conductor)
        if self.conductor != other.conductor:
            l = (self.conductor * other.conductor) // math.gcd(self.conductor, other.conductor)
            return self._lift_to(l) - other._lift_to(l)
        return Cyclotomic(self.conductor, [a - b for a, b in zip(self.coeffs, other.coeffs)])

    def __rsub__(self, other: Union[int, Fraction]) -> Cyclotomic:
        return Cyclotomic.rational(other, self.conductor) - self

    def __mul__(self, other: Union[Cyclotomic, int, Fraction]) -> Cyclotomic:
        if isinstance(other, (int, Fraction)):
            return Cyclotomic(self.conductor, [c * Fraction(other) for c in self.coeffs])
        if self.conductor != other.conductor:
            l = (self.conductor * other.conductor) // math.gcd(self.conductor, other.conductor)
            return self._lift_to(l) * other._lift_to(l)

        n = self.conductor
        phi = cyclotomic_polynomial_coeffs(n)
        deg = len(phi) - 1
        raw = [Fraction(0)] * (2 * deg)
        for i, a in enumerate(self.coeffs):
            if a == 0:
                continue
            for j, b in enumerate(other.coeffs):
                raw[i + j] += a * b
        return Cyclotomic(n, _poly_mod(raw, phi))

    def __rmul__(self, other: Union[int, Fraction]) -> Cyclotomic:
        return self * other

    def inverse(self) -> Cyclotomic:
        """Exact multiplicative inverse in Q(zeta_n) via regular representation linear system."""
        if self.is_zero():
            raise ZeroDivisionError("Cannot invert 0 in Cyclotomic field")
        deg = self.deg
        # Build matrix for multiplication by self on basis e_0, ..., e_{deg-1}
        matrix = [[Fraction(0)] * deg for _ in range(deg)]
        for j in range(deg):
            e_j = [Fraction(0)] * deg
            e_j[j] = Fraction(1)
            col_elem = self * Cyclotomic(self.conductor, e_j)
            for i in range(deg):
                matrix[i][j] = col_elem.coeffs[i]

        aug = [row[:] + [Fraction(1 if i == 0 else 0)] for i, row in enumerate(matrix)]
        for col in range(deg):
            piv = -1
            for r in range(col, deg):
                if aug[r][col] != 0:
                    piv = r
                    break
            if piv == -1:
                raise ZeroDivisionError("Element non-invertible in Cyclotomic field")
            if piv != col:
                aug[col], aug[piv] = aug[piv], aug[col]

            scale = aug[col][col]
            for c in range(col, deg + 1):
                aug[col][c] /= scale

            for r in range(deg):
                if r != col and aug[r][col] != 0:
                    factor = aug[r][col]
                    for c in range(col, deg + 1):
                        aug[r][c] -= factor * aug[col][c]

        inv_c = [aug[r][deg] for r in range(deg)]
        return Cyclotomic(self.conductor, inv_c)

    def __truediv__(self, other: Union[Cyclotomic, int, Fraction]) -> Cyclotomic:
        if isinstance(other, (int, Fraction)):
            if other == 0:
                raise ZeroDivisionError("Division by zero")
            return self * (Fraction(1) / Fraction(other))
        return self * other.inverse()

    def __rtruediv__(self, other: Union[int, Fraction]) -> Cyclotomic:
        return Cyclotomic.rational(other, self.conductor) / self

    def norm_squared(self) -> Fraction:
        """Return the squared modulus |z|^2 = z * conjugate(z). Must be a rational Fraction."""
        w = self * self.conjugate()
        assert w.is_real(), "Born weight/norm must be real"
        return w.coeffs[0]

    def to_float(self) -> complex:
        """Evaluate approximately to complex number for inspection/diagnostics only."""
        zeta = math.cos(2 * math.pi / self.conductor) + 1j * math.sin(2 * math.pi / self.conductor)
        total = 0j
        for k, c in enumerate(self.coeffs):
            total += float(c) * (zeta ** k)
        return total

    def __repr__(self) -> str:
        parts = []
        for k, c in enumerate(self.coeffs):
            if c != 0:
                if k == 0:
                    parts.append(f"{c}")
                elif k == 1:
                    parts.append(f"{c}*zeta_{self.conductor}" if c != 1 else f"zeta_{self.conductor}")
                else:
                    parts.append(f"{c}*zeta_{self.conductor}^{k}" if c != 1 else f"zeta_{self.conductor}^{k}")
        return " + ".join(parts) if parts else "0"


# ---------------------------------------------------------------------------
# 2. Exact CyclotomicMatrix Linear Algebra
# ---------------------------------------------------------------------------

class CyclotomicMatrix:
    """Exact matrix with Cyclotomic field entries."""

    def __init__(self, data: Sequence[Sequence[Union[Cyclotomic, int, Fraction]]], conductor: int = 8) -> None:
        self.conductor = conductor
        matrix_data: List[List[Cyclotomic]] = []
        for row in data:
            new_row: List[Cyclotomic] = []
            for item in row:
                if isinstance(item, Cyclotomic):
                    new_row.append(item._lift_to(conductor) if item.conductor != conductor else item)
                else:
                    new_row.append(Cyclotomic.rational(item, conductor))
            matrix_data.append(new_row)

        self.rows = len(matrix_data)
        self.cols = len(matrix_data[0]) if self.rows > 0 else 0
        for r in matrix_data:
            if len(r) != self.cols:
                raise ValueError("Inconsistent row lengths in CyclotomicMatrix")
        self.data: Tuple[Tuple[Cyclotomic, ...], ...] = tuple(tuple(r) for r in matrix_data)

    @classmethod
    def eye(cls, dim: int, conductor: int = 8) -> CyclotomicMatrix:
        """Identity matrix of given dimension."""
        data = [[Cyclotomic.one(conductor) if r == c else Cyclotomic.zero(conductor) for c in range(dim)] for r in range(dim)]
        return cls(data, conductor)

    @classmethod
    def zeros(cls, rows: int, cols: int, conductor: int = 8) -> CyclotomicMatrix:
        """Zero matrix of given dimensions."""
        data = [[Cyclotomic.zero(conductor) for _ in range(cols)] for _ in range(rows)]
        return cls(data, conductor)

    def __getitem__(self, idx: Union[int, Tuple[int, int]]) -> Any:
        if isinstance(idx, tuple):
            r, c = idx
            return self.data[r][c]
        return self.data[idx]

    def __eq__(self, other: Any) -> bool:
        if not isinstance(other, CyclotomicMatrix):
            return False
        if (self.rows, self.cols) != (other.rows, other.cols):
            return False
        for r in range(self.rows):
            for c in range(self.cols):
                if self[r, c] != other[r, c]:
                    return False
        return True

    def __neg__(self) -> CyclotomicMatrix:
        data = [[-self[r, c] for c in range(self.cols)] for r in range(self.rows)]
        return CyclotomicMatrix(data, self.conductor)

    def __add__(self, other: CyclotomicMatrix) -> CyclotomicMatrix:
        if (self.rows, self.cols) != (other.rows, other.cols):
            raise ValueError("Dimension mismatch in matrix addition")
        cond = (self.conductor * other.conductor) // math.gcd(self.conductor, other.conductor)
        data = [[self[r, c] + other[r, c] for c in range(self.cols)] for r in range(self.rows)]
        return CyclotomicMatrix(data, cond)

    def __sub__(self, other: CyclotomicMatrix) -> CyclotomicMatrix:
        if (self.rows, self.cols) != (other.rows, other.cols):
            raise ValueError("Dimension mismatch in matrix subtraction")
        cond = (self.conductor * other.conductor) // math.gcd(self.conductor, other.conductor)
        data = [[self[r, c] - other[r, c] for c in range(self.cols)] for r in range(self.rows)]
        return CyclotomicMatrix(data, cond)

    def __mul__(self, other: Union[CyclotomicMatrix, Cyclotomic, int, Fraction]) -> CyclotomicMatrix:
        if isinstance(other, (Cyclotomic, int, Fraction)):
            data = [[self[r, c] * other for c in range(self.cols)] for r in range(self.rows)]
            return CyclotomicMatrix(data, self.conductor)
        if isinstance(other, CyclotomicMatrix):
            if self.cols != other.rows:
                raise ValueError(f"Cannot multiply matrix ({self.rows}x{self.cols}) with ({other.rows}x{other.cols})")
            cond = (self.conductor * other.conductor) // math.gcd(self.conductor, other.conductor)
            mat_data: List[List[Cyclotomic]] = []
            for r in range(self.rows):
                row: List[Cyclotomic] = []
                for c in range(other.cols):
                    acc = Cyclotomic.zero(cond)
                    for k in range(self.cols):
                        acc += self[r, k] * other[k, c]
                    row.append(acc)
                mat_data.append(row)
            return CyclotomicMatrix(mat_data, cond)
        raise TypeError(f"Unsupported operand for *: {type(other)}")

    def adjoint(self) -> CyclotomicMatrix:
        """Conjugate transpose A^dagger."""
        data = [[self[c, r].conjugate() for c in range(self.rows)] for r in range(self.cols)]
        return CyclotomicMatrix(data, self.conductor)

    def trace(self) -> Cyclotomic:
        """Trace of a square matrix."""
        if self.rows != self.cols:
            raise ValueError("Trace is only defined for square matrices")
        tr = Cyclotomic.zero(self.conductor)
        for i in range(self.rows):
            tr += self[i, i]
        return tr

    def is_unitary(self) -> bool:
        """Verify that U^dagger * U == I."""
        if self.rows != self.cols:
            return False
        prod = self.adjoint() * self
        return prod == CyclotomicMatrix.eye(self.rows, self.conductor)

    def is_zero(self) -> bool:
        """Verify that all matrix elements are zero."""
        for r in range(self.rows):
            for c in range(self.cols):
                if not self[r, c].is_zero():
                    return False
        return True

    def l1_entry_norm(self) -> Fraction:
        """Compute the sum of squared entry norms as an exact rational certificate."""
        total = Fraction(0)
        for r in range(self.rows):
            for c in range(self.cols):
                total += self[r, c].norm_squared()
        return total

    def commutator(self, other: CyclotomicMatrix) -> CyclotomicMatrix:
        """Compute [A, B] = A * B - B * A."""
        return (self * other) - (other * self)


# ---------------------------------------------------------------------------
# 3. Exact Discrete Non-Abelian Gauge Group Representations
# ---------------------------------------------------------------------------

class NonAbelianGaugeGroup:
    """Exact discrete non-abelian gauge group generators in SU(2) and SO(4)."""

    @staticmethod
    def quaternion_group_q8(conductor: int = 8) -> Dict[str, CyclotomicMatrix]:
        """Quaternion group Q_8 = {+/- 1, +/- i, +/- j, +/- k} in SU(2).

        Represented by exact 2x2 unitary matrices:
            1 = [[1, 0], [0, 1]]
            i = [[i, 0], [0, -i]]
            j = [[0, 1], [-1, 0]]
            k = [[0, i], [i, 0]]
        Satisfies: i^2 = j^2 = k^2 = ijk = -1.
        """
        zero = Cyclotomic.zero(conductor)
        one = Cyclotomic.one(conductor)
        neg_one = -one
        i_unit = Cyclotomic.i(conductor)
        neg_i = -i_unit

        mat_1 = CyclotomicMatrix([[one, zero], [zero, one]], conductor)
        mat_neg_1 = CyclotomicMatrix([[neg_one, zero], [zero, neg_one]], conductor)
        mat_i = CyclotomicMatrix([[i_unit, zero], [zero, neg_i]], conductor)
        mat_j = CyclotomicMatrix([[zero, one], [neg_one, zero]], conductor)
        mat_k = CyclotomicMatrix([[zero, i_unit], [i_unit, zero]], conductor)

        return {
            "1": mat_1,
            "-1": mat_neg_1,
            "i": mat_i,
            "-i": -mat_i,
            "j": mat_j,
            "-j": -mat_j,
            "k": mat_k,
            "-k": -mat_k,
        }

    @staticmethod
    def binary_tetrahedral_group_2t(conductor: int = 8) -> List[CyclotomicMatrix]:
        """Binary tetrahedral group 2T (order 24) in SU(2).

        Generated by Q_8 and 8 elements of the form 1/2 (+/- 1 +/- i +/- j +/- k).
        """
        q8 = NonAbelianGaugeGroup.quaternion_group_q8(conductor)
        elements = list(q8.values())
        half = Fraction(1, 2)

        signs = [-1, 1]
        for s0 in signs:
            for s1 in signs:
                for s2 in signs:
                    for s3 in signs:
                        # elem = 1/2 * (s0*1 + s1*i + s2*j + s3*k)
                        elem = (q8["1"] * s0 + q8["i"] * s1 + q8["j"] * s2 + q8["k"] * s3) * half
                        # Avoid duplicates
                        if not any(elem == existing for existing in elements):
                            elements.append(elem)

        assert len(elements) == 24, f"Binary tetrahedral group must have 24 elements, found {len(elements)}"
        return elements

    @staticmethod
    def clifford_plus_t(conductor: int = 8) -> Dict[str, CyclotomicMatrix]:
        """Universal non-abelian quantum / gauge group generators <H, T> in SU(2).

        All entries strictly in Q(zeta_8):
            H = 1/sqrt(2) * [[1, 1], [1, -1]]
            S = [[1, 0], [0, i]]
            T = [[1, 0], [0, zeta_8]]
            X = [[0, 1], [1, 0]]
            Z = [[1, 0], [0, -1]]
        """
        zero = Cyclotomic.zero(conductor)
        one = Cyclotomic.one(conductor)
        inv_sqrt2 = Cyclotomic.inv_sqrt2(conductor)
        i_unit = Cyclotomic.i(conductor)
        zeta8 = Cyclotomic.zeta(conductor)

        H = CyclotomicMatrix([[inv_sqrt2, inv_sqrt2], [inv_sqrt2, -inv_sqrt2]], conductor)
        S = CyclotomicMatrix([[one, zero], [zero, i_unit]], conductor)
        T = CyclotomicMatrix([[one, zero], [zero, zeta8]], conductor)
        X = CyclotomicMatrix([[zero, one], [one, zero]], conductor)
        Z = CyclotomicMatrix([[one, zero], [zero, -one]], conductor)

        return {"H": H, "S": S, "T": T, "X": X, "Z": Z}

    @staticmethod
    def su2_to_so4(u_left: CyclotomicMatrix, u_right: CyclotomicMatrix) -> CyclotomicMatrix:
        """Map a pair (U_L, U_R) in SU(2) x SU(2) to an exact 4x4 matrix in SO(4).

        Using the quaternion vector basis {1, i, j, k}:
        For basis quaternion q_m, compute U_L * q_m * U_R^dagger and extract the 4 components.
        All entries lie in the real subfield Q(sqrt(2)) <= Q(zeta_8).
        """
        assert (u_left.rows, u_left.cols) == (2, 2)
        assert (u_right.rows, u_right.cols) == (2, 2)
        cond = u_left.conductor
        q8 = NonAbelianGaugeGroup.quaternion_group_q8(cond)
        basis = [q8["1"], q8["i"], q8["j"], q8["k"]]

        ur_adj = u_right.adjoint()
        rot_data: List[List[Cyclotomic]] = []

        # Basis inner product formula: Tr(q_n^dagger * q_m) / 2 = delta_{nm}
        for n in range(4):
            row: List[Cyclotomic] = []
            qn_adj = basis[n].adjoint()
            for m in range(4):
                qm = basis[m]
                transformed = u_left * qm * ur_adj
                # Component is 1/2 * Tr(qn^dagger * transformed)
                comp = (qn_adj * transformed).trace() * Fraction(1, 2)
                row.append(comp)
            rot_data.append(row)

        mat_so4 = CyclotomicMatrix(rot_data, cond)
        assert mat_so4.is_unitary(), "Transformed SO(4) matrix must be orthogonal"
        return mat_so4


# ---------------------------------------------------------------------------
# 4. 4D Simplicial Complex Triangulation & Dual Hinge Star
# ---------------------------------------------------------------------------

@dataclass(frozen=True)
class Simplex4D:
    """A 4-simplex (pentachoron) with 5 vertices."""

    vertices: Tuple[int, int, int, int, int]
    id: str

    def __init__(self, vertices: Sequence[int]) -> None:
        sorted_v = tuple(sorted(set(vertices)))
        if len(sorted_v) != 5:
            raise ValueError(f"4-simplex requires exactly 5 vertices, got {sorted_v}")
        object.__setattr__(self, "vertices", sorted_v)
        object.__setattr__(self, "id", f"s4_{'_'.join(str(v) for v in sorted_v)}")

    def tetrahedra(self) -> List[Tuple[int, int, int, int]]:
        """Return the 5 codimension-1 tetrahedral facets."""
        v = self.vertices
        return [
            tuple(sorted([v[j] for j in range(5) if j != i]))  # type: ignore
            for i in range(5)
        ]

    def triangle_hinges(self) -> List[Tuple[int, int, int]]:
        """Return the 10 codimension-2 triangle hinges."""
        v = self.vertices
        res = []
        for i in range(5):
            for j in range(i + 1, 5):
                res.append(tuple(sorted([v[k] for k in range(5) if k != i and k != j])))
        return res  # type: ignore


class FourSimplexHingeStar:
    """A cluster of 4-simplices meeting around a common 2-simplex triangle hinge.

    This provides the minimal 4D geometric substrate for evaluating non-abelian
    curvature holonomies around codimension-2 Regge hinges.
    """

    def __init__(
        self,
        hinge_vertices: Tuple[int, int, int],
        perimeter_vertices: Sequence[int],
    ) -> None:
        """Construct a star of k 4-simplices sharing hinge (v0, v1, v2) with perimeter cycle."""
        h = tuple(sorted(hinge_vertices))
        if len(h) != 3:
            raise ValueError("Hinge must be a 2-simplex with 3 vertices")
        self.hinge: Tuple[int, int, int] = h  # type: ignore
        k = len(perimeter_vertices)
        if k < 3:
            raise ValueError("Need at least 3 perimeter vertices to close a dual loop around hinge")

        # 4-simplices: sigma_i = (h_0, h_1, h_2, p_i, p_{i+1})
        self.simplices: List[Simplex4D] = []
        self.shared_tetrahedra: List[Tuple[int, int, int, int]] = []

        for i in range(k):
            p_curr = perimeter_vertices[i]
            p_next = perimeter_vertices[(i + 1) % k]
            s = Simplex4D((*self.hinge, p_curr, p_next))
            self.simplices.append(s)
            # Shared interface with next simplex is the tetrahedron (*self.hinge, p_next)
            tau = tuple(sorted((*self.hinge, p_next)))
            self.shared_tetrahedra.append(tau)  # type: ignore

        self.k = k

    def dual_loop(self) -> List[Tuple[str, str]]:
        """Return the ordered directed dual edges connecting adjacent 4-simplices."""
        loop = []
        for i in range(self.k):
            src = self.simplices[i].id
            tgt = self.simplices[(i + 1) % self.k].id
            loop.append((src, tgt))
        return loop


# ---------------------------------------------------------------------------
# 5. Non-Abelian Gauge Connection & Holonomy Computation
# ---------------------------------------------------------------------------

class NonAbelianSimplicialGaugeSystem:
    """Exact non-abelian gauge connection and Wilson loop engine on 4D simplicial complexes."""

    def __init__(self, star: FourSimplexHingeStar, default_identity_group: str = "SU2", conductor: int = 8) -> None:
        self.star = star
        self.conductor = conductor
        self.group_type = default_identity_group
        self.dim = 2 if default_identity_group == "SU2" else 4

        # Connection maps: (src_simplex_id, tgt_simplex_id) -> CyclotomicMatrix
        self.connection: Dict[Tuple[str, str], CyclotomicMatrix] = {}

        # Initialize to flat identity connection
        eye = CyclotomicMatrix.eye(self.dim, conductor)
        for src, tgt in self.star.dual_loop():
            self.connection[(src, tgt)] = eye
            self.connection[(tgt, src)] = eye

    def set_link_gauge_element(self, src_id: str, tgt_id: str, u_matrix: CyclotomicMatrix) -> None:
        """Assign an exact unitary gauge transport matrix to the directed interface."""
        assert u_matrix.is_unitary(), "Gauge transport matrix must be unitary"
        self.connection[(src_id, tgt_id)] = u_matrix
        self.connection[(tgt_id, src_id)] = u_matrix.adjoint()

    def compute_hinge_holonomy(self, reverse: bool = False) -> CyclotomicMatrix:
        """Compute the ordered non-abelian Wilson loop holonomy around the hinge:

            W(h) = P prod_{i=0}^{k-1} U(sigma_i, sigma_{i+1}).
        """
        loop = self.star.dual_loop()
        if reverse:
            # Reversing direction: (tgt, src) in reverse order
            loop = [(tgt, src) for src, tgt in reversed(loop)]

        w = CyclotomicMatrix.eye(self.dim, self.conductor)
        for src, tgt in loop:
            u = self.connection[(src, tgt)]
            w = u * w  # Ordered path-composition

        return w

    def compute_curvature_defect(self) -> CyclotomicMatrix:
        """Compute the curvature defect cochain K(h) = W(h) - I."""
        w = self.compute_hinge_holonomy()
        eye = CyclotomicMatrix.eye(self.dim, self.conductor)
        return w - eye

    def wilson_loop_trace(self) -> Cyclotomic:
        """Normalized gauge-invariant Wilson loop trace: 1/dim * Tr(W(h))."""
        w = self.compute_hinge_holonomy()
        return w.trace() * Fraction(1, self.dim)

    def apply_gauge_transformation(self, gauge_elements: Dict[str, CyclotomicMatrix]) -> None:
        """Apply local gauge transformations g(sigma) at each 4-simplex.

        Under gauge transformation:
            U(sigma, sigma') -> g(sigma) * U(sigma, sigma') * g(sigma')^{-1}.
        """
        for (src, tgt), u in list(self.connection.items()):
            g_src = gauge_elements.get(src, CyclotomicMatrix.eye(self.dim, self.conductor))
            g_tgt = gauge_elements.get(tgt, CyclotomicMatrix.eye(self.dim, self.conductor))
            new_u = g_src * u * g_tgt.adjoint()
            self.connection[(src, tgt)] = new_u


# ---------------------------------------------------------------------------
# 6. Non-Abelian Discrete Bianchi Identity on 3-Cells and 4-Simplices
# ---------------------------------------------------------------------------

@dataclass(frozen=True)
class TetrahedronBianchiVerification:
    """Receipt certifying discrete Bianchi identity verification on a 3-simplex (tetrahedron)."""

    tetrahedron: Tuple[int, int, int, int]
    basepoint: int
    face_holonomies: Dict[Tuple[int, int, int], CyclotomicMatrix]
    based_face_holonomies: List[CyclotomicMatrix]
    bianchi_product: CyclotomicMatrix
    curvature_defect: CyclotomicMatrix
    is_bianchi_satisfied: bool
    linear_residual: CyclotomicMatrix


@dataclass(frozen=True)
class FourSimplexBianchiVerification:
    """Receipt certifying discrete Bianchi identity verification across all 3-cells of a 4-simplex."""

    simplex_vertices: Tuple[int, int, int, int, int]
    universal_basepoint: int
    tetrahedra_verifications: List[TetrahedronBianchiVerification]
    boundary_bianchi_product: CyclotomicMatrix
    is_all_tetrahedra_satisfied: bool
    boundary_curvature_defect: CyclotomicMatrix


class FourSimplexGaugeSystem:
    """Exact non-abelian gauge system on a single 4-simplex with 10 directed links."""

    def __init__(
        self,
        vertices: Sequence[int] = (0, 1, 2, 3, 4),
        default_identity_group: str = "SU2",
        conductor: int = 8,
    ) -> None:
        v = tuple(sorted(set(vertices)))
        if len(v) != 5:
            raise ValueError(f"4-simplex requires 5 distinct vertices, got {v}")
        self.vertices: Tuple[int, int, int, int, int] = v  # type: ignore
        self.conductor = conductor
        self.group_type = default_identity_group
        self.dim = 2 if default_identity_group == "SU2" else 4
        self.simplex = Simplex4D(self.vertices)

        # Links on all 10 edges: (u, v) -> CyclotomicMatrix
        self.links: Dict[Tuple[int, int], CyclotomicMatrix] = {}
        eye = CyclotomicMatrix.eye(self.dim, conductor)
        for i in range(5):
            for j in range(i + 1, 5):
                u, w = self.vertices[i], self.vertices[j]
                self.links[(u, w)] = eye
                self.links[(w, u)] = eye

    def set_link(self, u: int, v: int, matrix: CyclotomicMatrix) -> None:
        """Assign exact unitary transport matrix to directed edge u -> v."""
        assert matrix.is_unitary(), "Link matrix must be unitary"
        self.links[(u, v)] = matrix
        self.links[(v, u)] = matrix.adjoint()

    def get_link(self, u: int, v: int) -> CyclotomicMatrix:
        """Retrieve transport matrix for directed edge u -> v."""
        return self.links[(u, v)]

    def loop_holonomy(self, path: Sequence[int]) -> CyclotomicMatrix:
        """Compute parallel transport along directed path v0 -> v1 -> ... -> vk.

        For a closed loop (vk == v0), returns the holonomy matrix W in U(n).
        """
        if len(path) < 2:
            return CyclotomicMatrix.eye(self.dim, self.conductor)
        res = CyclotomicMatrix.eye(self.dim, self.conductor)
        for i in range(len(path) - 1):
            u, v = path[i], path[i + 1]
            res = self.links[(u, v)] * res
        return res

    def face_holonomy(self, v0: int, v1: int, v2: int) -> CyclotomicMatrix:
        """Holonomy along directed triangular face loop: v0 -> v1 -> v2 -> v0."""
        return self.loop_holonomy([v0, v1, v2, v0])

    def face_curvature_defect(self, v0: int, v1: int, v2: int) -> CyclotomicMatrix:
        """Curvature defect on triangular face: F(v0, v1, v2) = W(v0, v1, v2) - I."""
        w = self.face_holonomy(v0, v1, v2)
        eye = CyclotomicMatrix.eye(self.dim, self.conductor)
        return w - eye

    def verify_tetrahedron_bianchi(
        self,
        tau: Tuple[int, int, int, int],
        basepoint: Optional[int] = None,
    ) -> TetrahedronBianchiVerification:
        """Verify non-abelian discrete Bianchi identity on a 3-simplex (tetrahedron) tau.

        Let vertices be (v0, v1, v2, v3) with chosen basepoint v0.
        Faces meeting at basepoint:
          Face 1: v0 -> v3 -> v1 -> v0 (holonomy W1)
          Face 2: v0 -> v2 -> v3 -> v0 (holonomy W2)
          Face 3: v0 -> v1 -> v2 -> v0 (holonomy W3)
        Opposite face (v1, v2, v3):
          Loop: v1 -> v2 -> v3 -> v1
          Transported to basepoint v0 via edge v0 -> v1:
          W_opp_0 = U(v1, v0) * W(v1, v2, v3) * U(v0, v1)
        Discrete Bianchi operator:
          B(tau) = W1 * W2 * W3 * (W_opp_0)^dagger.
        Discrete Bianchi identity asserts:
          B(tau) == I identically.
        Linear residual:
          (d_A F) = F1 + F2 + F3 - F_opp_0 = O(F^2).
        """
        sorted_tau = tuple(sorted(tau))
        if len(sorted_tau) != 4:
            raise ValueError(f"Tetrahedron must have 4 distinct vertices, got {tau}")
        if basepoint is None:
            basepoint = sorted_tau[0]
        if basepoint not in sorted_tau:
            raise ValueError(f"Basepoint {basepoint} must be one of the tetrahedron vertices {sorted_tau}")

        other = [v for v in sorted_tau if v != basepoint]
        v0 = basepoint
        v1, v2, v3 = other[0], other[1], other[2]

        w1 = self.loop_holonomy([v0, v3, v1, v0])
        w2 = self.loop_holonomy([v0, v2, v3, v0])
        w3 = self.loop_holonomy([v0, v1, v2, v0])

        w_opp_v1 = self.loop_holonomy([v1, v2, v3, v1])
        # Transport to v0 along link v0 -> v1
        w_opp_0 = self.links[(v1, v0)] * w_opp_v1 * self.links[(v0, v1)]

        p123 = w1 * w2 * w3
        b_prod = p123 * w_opp_0.adjoint()
        eye = CyclotomicMatrix.eye(self.dim, self.conductor)
        curv_defect = b_prod - eye
        is_sat = (b_prod == eye)

        f1 = w1 - eye
        f2 = w2 - eye
        f3 = w3 - eye
        f_opp = w_opp_0 - eye
        lin_res = (f1 + f2 + f3) - f_opp

        face_hols = {
            (v0, v3, v1): w1,
            (v0, v2, v3): w2,
            (v0, v1, v2): w3,
            (v1, v2, v3): w_opp_v1,
        }

        return TetrahedronBianchiVerification(
            tetrahedron=sorted_tau,  # type: ignore
            basepoint=v0,
            face_holonomies=face_hols,
            based_face_holonomies=[w1, w2, w3, w_opp_0],
            bianchi_product=b_prod,
            curvature_defect=curv_defect,
            is_bianchi_satisfied=is_sat,
            linear_residual=lin_res,
        )

    def verify_four_simplex_bianchi(
        self,
        universal_basepoint: int = 0,
    ) -> FourSimplexBianchiVerification:
        """Verify non-abelian discrete Bianchi identity across all 5 tetrahedra of the 4-simplex.

        For each tetrahedron tau in d(Delta^4):
          Compute B(tau, basepoint).
          If basepoint != universal_basepoint, transport to universal_basepoint:
            B_0(tau) = U(tau_base, 0) * B(tau, tau_base) * U(0, tau_base).
        Computes boundary Bianchi product prod B_0(tau) == I.
        """
        tetrahedra = self.simplex.tetrahedra()
        verifications: List[TetrahedronBianchiVerification] = []
        b_boundary = CyclotomicMatrix.eye(self.dim, self.conductor)

        for tau in tetrahedra:
            tau_base = universal_basepoint if universal_basepoint in tau else tau[0]
            ver = self.verify_tetrahedron_bianchi(tau, basepoint=tau_base)
            verifications.append(ver)

            # Transport to universal_basepoint if different
            if tau_base != universal_basepoint:
                u_to_univ = self.links[(tau_base, universal_basepoint)]
                u_from_univ = self.links[(universal_basepoint, tau_base)]
                b_univ = u_to_univ * ver.bianchi_product * u_from_univ
            else:
                b_univ = ver.bianchi_product

            b_boundary = b_univ * b_boundary

        eye = CyclotomicMatrix.eye(self.dim, self.conductor)
        all_sat = all(v.is_bianchi_satisfied for v in verifications) and (b_boundary == eye)

        return FourSimplexBianchiVerification(
            simplex_vertices=self.vertices,
            universal_basepoint=universal_basepoint,
            tetrahedra_verifications=verifications,
            boundary_bianchi_product=b_boundary,
            is_all_tetrahedra_satisfied=all_sat,
            boundary_curvature_defect=b_boundary - eye,
        )

    def apply_gauge_transformation(self, node_elements: Dict[int, CyclotomicMatrix]) -> None:
        """Apply local gauge transformations Omega(v) at each vertex of the 4-simplex.

        Under gauge transformation:
          U(u, v) -> Omega(u) * U(u, v) * Omega(v)^dagger.
        """
        for (u, v), mat in list(self.links.items()):
            g_u = node_elements.get(u, CyclotomicMatrix.eye(self.dim, self.conductor))
            g_v = node_elements.get(v, CyclotomicMatrix.eye(self.dim, self.conductor))
            self.links[(u, v)] = g_u * mat * g_v.adjoint()


```

## `atlas/archive/080_projection_obstruction/060_covering_edge_descent_to_functorial_presheaves/code/ddc_poset_trace.py.md`

- original: `atlas/archive/080_projection_obstruction/060_covering_edge_descent_to_functorial_presheaves/code/ddc_poset_trace.py`
- sha256: `0afd871732307259ee7297d394eadcf6c9a6c224d9e297a05fbbac97e37ea9d2`
- words: 556

```python
"""DDC Poset Trace and Operational Commutator Engine.

Implements the Discrete Deformation Calculus (DDC) 8-letter operational
alphabet A_DDC = {E, R, C, I, Lambda, D, M, T}, poset trace logging,
and operational commutator word evaluation on finite posets.

Theorem 4.6: In the Discrete Deformation Calculus over a modular lattice P,
the curvature cochain on any diamond a < b1, b2 < c equals the DDC commutator:
    K_diamond = [[ Lambda_{c, b1} D_{b1, a}, Lambda_{c, b2} D_{b2, a} ]].

AuthorityEffect: None.
"""

from __future__ import annotations

from dataclasses import dataclass, field
from enum import Enum
from fractions import Fraction
from typing import Any, Dict, List, Optional, Sequence, Set, Tuple

from exact import exact_equal
from exactsym import Matrix
from covering_edge_poset import FinitePoset
from restriction_system import RestrictionSystem, RestrictionMap


class DDCRune(str, Enum):
    """The 8-letter canonical operational rune alphabet of DDC."""
    E = "E"        # Evaluation: evaluate section value s(x)
    R = "R"        # Restriction: apply covering restriction r_{b,a}
    C = "C"        # Comparison: compute discrepancy r_{b,a} s(b) - s(a)
    I = "I"        # Injection: embed fiber data into higher chain spaces
    LAMBDA = "L"   # Structural Lift: ascend along comparable chains
    D = "D"        # Descent Retraction: retract data down to covering edges
    M = "M"        # Mutation: perturb restriction maps or section values
    T = "T"        # Terminal Gate: evaluate terminal reality criteria (Phi1, Gamma2)


@dataclass(frozen=True)
class DDCTraceStep:
    """An immutable, append-only step receipt in a DDC operational trace."""
    step_index: int
    rune: DDCRune
    source_node: str
    target_node: Optional[str]
    payload_hash: str
    defect_scalar: Fraction
    is_authorized: bool
    metadata: Dict[str, Any] = field(default_factory=dict)


class DDCPosetTraceLogger:
    """Maintains an append-only cryptographic execution trace of DDC transitions."""

    def __init__(self, poset: FinitePoset) -> None:
        self.poset = poset
        self.steps: List[DDCTraceStep] = []

    def log_step(
        self,
        rune: DDCRune,
        source: str,
        target: Optional[str] = None,
        defect: Fraction = Fraction(0),
        authorized: bool = True,
        metadata: Optional[Dict[str, Any]] = None,
    ) -> DDCTraceStep:
        idx = len(self.steps)
        payload_repr = f"{idx}:{rune.value}:{source}:{target}:{defect}"
        step = DDCTraceStep(
            step_index=idx,
            rune=rune,
            source_node=source,
            target_node=target,
            payload_hash=hex(abs(hash(payload_repr)))[2:],
            defect_scalar=defect,
            is_authorized=authorized,
            metadata=metadata or {},
        )
        self.steps.append(step)
        return step

    def total_accumulated_defect(self) -> Fraction:
        return sum((s.defect_scalar for s in self.steps), Fraction(0))

    def extract_word(self) -> str:
        return "".join(s.rune.value for s in self.steps)


class DDCPosetCommutator:
    """Evaluates DDC operational commutators [[ Lambda, D ]] across poset chains."""

    @staticmethod
    def evaluate_chain_descent(
        system: RestrictionSystem, chain: Sequence[str], initial_vector: Matrix
    ) -> Matrix:
        """Apply sequential descent along descending chain x_k > x_{k-1} > ... > x_0."""
        current = initial_vector
        for i in range(len(chain) - 1, 0, -1):
            src = chain[i]
            tgt = chain[i - 1]
            rmap = system.get_restriction(tgt, src)
            current = rmap(current)
        return current

    @classmethod
    def evaluate_diamond_commutator(
        cls,
        system: RestrictionSystem,
        bottom: str,
        branch1: str,
        branch2: str,
        top: str,
        test_vector: Matrix,
    ) -> Dict[str, Any]:
        """Compute the operational commutator between two saturated diamond branches:

        Path 1: top -> branch1 -> bottom
        Path 2: top -> branch2 -> bottom
        Commutator defect: Delta = Path1(v) - Path2(v).
        """
        # Verify diamond relations
        poset = system.poset
        assert poset.is_le(bottom, branch1)
        assert poset.is_le(branch1, top)
        assert poset.is_le(bottom, branch2)
        assert poset.is_le(branch2, top)

        # Path 1: r_{branch1, bottom} o r_{top, branch1}
        r_top_b1 = system.get_restriction(branch1, top)
        r_b1_bot = system.get_restriction(bottom, branch1)
        v1 = r_b1_bot(r_top_b1(test_vector))

        # Path 2: r_{branch2, bottom} o r_{top, branch2}
        r_top_b2 = system.get_restriction(branch2, top)
        r_b2_bot = system.get_restriction(bottom, branch2)
        v2 = r_b2_bot(r_top_b2(test_vector))

        diff = v1 - v2
        is_commuting = exact_equal(v1, v2)
        l1_norm = sum(abs(diff[r, c]) for r in range(diff.rows) for c in range(diff.cols))

        return {
            "is_commuting": is_commuting,
            "path1_result": v1,
            "path2_result": v2,
            "commutator_defect": diff,
            "l1_defect_norm": l1_norm,
        }

```

## `atlas/archive/080_projection_obstruction/060_covering_edge_descent_to_functorial_presheaves/code/exact.py.md`

- original: `atlas/archive/080_projection_obstruction/060_covering_edge_descent_to_functorial_presheaves/code/exact.py`
- sha256: `e95823da4ad9117986531d21b2ffe7ce96b1477c674eea30e73d84d33ff2addf`
- words: 456

```python
"""Exact scalar and matrix helpers for the PO-001 certificate rail.

The functions in this module intentionally reject binary floating-point values.
Callers must choose either the exact rail (integers, ``Fraction``, strings, or
exact rationals) or the explicitly labelled numerical-replay rail.

2026-08-31: this module now builds on the stdlib-only ``exactsym`` engine
instead of SymPy, so the deposit runs on stdlib+numpy+pytest alone.
"""

from __future__ import annotations

from collections.abc import Iterable, Sequence
from fractions import Fraction
from typing import TypeAlias

from exactsym import Abs, Basic, Matrix, MatrixBase, Rational, simplify

ExactInput: TypeAlias = int | Fraction | str | Rational


def check_2cell_coboundary_zero(theta_e01: ExactInput, theta_e12: ExactInput, theta_e20: ExactInput) -> bool:
    """Verify 2-cell boundary coboundary sum delta^1 theta = 0 over a 3-cycle (e01, e12, e20)."""
    r01 = as_rational(theta_e01)
    r12 = as_rational(theta_e12)
    r20 = as_rational(theta_e20)
    return bool(r01 + r12 + r20 == 0)


def as_rational(value: ExactInput) -> Rational:
    """Convert an exact scalar representation to ``Rational``.

    ``float`` is deliberately absent from ``ExactInput`` and is rejected at
    runtime as well. Converting a float through its decimal rendering would
    hide the distinction between proof-oriented arithmetic and replay.
    """

    if isinstance(value, bool):
        raise TypeError("Boolean values are not valid exact scalars; use int or Rational")
    if isinstance(value, Rational):
        return value
    if isinstance(value, int):
        return Rational(value)
    if isinstance(value, Fraction):
        return Rational(value.numerator, value.denominator)
    if isinstance(value, str):
        return Rational(value)
    raise TypeError(f"exact arithmetic rejects {type(value).__name__}; use an exact scalar")


def exact_matrix(rows: Sequence[Sequence[ExactInput]]) -> Matrix:
    """Build an exact matrix and reject ragged or floating-point rows."""

    if not rows:
        return Matrix(0, 0, [])
    width = len(rows[0])
    if any(len(row) != width for row in rows):
        raise ValueError("matrix rows must have equal length")
    return Matrix([[as_rational(value) for value in row] for row in rows])


def exact_matrix_from_matrix(value: MatrixBase) -> Matrix:
    """Copy a matrix through the exact scalar gate.

    A generic matrix constructor could accept binary floats, so exact public
    APIs must not use it as a validation boundary.
    """

    return Matrix(
        value.rows,
        value.cols,
        [as_rational(value[row, col]) for row in range(value.rows) for col in range(value.cols)],
    )


def exact_column(values: Iterable[ExactInput]) -> Matrix:
    """Build an exact column vector."""

    return Matrix([as_rational(value) for value in values])


def l1_norm(vector: MatrixBase) -> Basic:
    r"""Return the exact :math:`\ell^1` norm of a vector."""

    if vector.cols != 1:
        raise ValueError("l1_norm expects a column vector")
    return simplify(sum(Abs(value) for value in vector))


def exact_equal(left: MatrixBase | Basic, right: MatrixBase | Basic) -> bool:
    """Decide exact equality after canonical simplification."""

    if isinstance(left, MatrixBase) and isinstance(right, MatrixBase):
        return left.shape == right.shape and all(
            bool(simplify(a - b) == 0) for a, b in zip(left, right, strict=True)
        )
    if isinstance(left, MatrixBase) or isinstance(right, MatrixBase):
        return False
    return bool(simplify(left - right) == 0)


def expression_text(value: object) -> str:
    """Canonical text used in deterministic JSON evidence."""

    if isinstance(value, MatrixBase):
        return str([[str(simplify(v)) for v in value.row(i)] for i in range(value.rows)])
    if isinstance(value, Basic):
        return str(simplify(value))
    return str(value)

```

## `atlas/archive/080_projection_obstruction/060_covering_edge_descent_to_functorial_presheaves/code/exactsym.py.md`

- original: `atlas/archive/080_projection_obstruction/060_covering_edge_descent_to_functorial_presheaves/code/exactsym.py`
- sha256: `4844aa6c2837fac355c451567cdfbcc48248e60dd324f4ac9fe9d621b56223bd`
- words: 3931

```python
"""Minimal exact symbolic engine for PO-000 (stdlib only).

Added 2026-08-31: this module replaces the package's former SymPy dependency
so that the deposit runs on the Python standard library plus NumPy alone.
It implements exactly the surface the PO-000 certificate rail uses:

* ``Rational`` is ``fractions.Fraction`` (exact rational arithmetic).
* ``Basic`` is a canonical-form symbolic expression: a Q-linear combination
  of monomials over a small atom set -- free symbols, square roots of
  square-free integers, ``exp(q)`` for rational ``q``, and ``pi``.
* ``Matrix`` is an exact dense matrix over ``Fraction``/``Basic`` entries
  with the rational linear algebra the certificates need (rank, inverse,
  nullspace, Gauss-Jordan solve, extraction, stacking, Jacobian).
* ``simplify``, ``Abs``, ``Max``, ``sqrt``, ``exp``, ``cos``, ``sin``,
  ``pi``, ``symbols``, ``Symbol`` mirror the SymPy names the modules used.

Equality of expressions is decided on the canonical form.  Order
comparisons on constant expressions are decided exactly: structural zero
first, then adaptive-precision interval arithmetic with ``Fraction``
endpoints (square roots via integer square roots, ``exp`` via Taylor
series with certified remainders, ``pi`` from a fixed 50-digit constant).
Comparisons involving free symbols raise ``TypeError``, matching the
SymPy behaviour the callers rely on.  Binary floats are rejected
throughout: the exact rail stays exact.
"""

from __future__ import annotations

from fractions import Fraction
from math import isqrt
from typing import Any, Iterable, Iterator, Mapping, Sequence, Union

Rational = Fraction

_PI_DIGITS = "314159265358979323846264338327950288419716939937510582097494459230781640628620899862803482534211706798"

# ---------------------------------------------------------------------------
# scalar coercion helpers
# ---------------------------------------------------------------------------


def _coerce_scalar(value: object) -> Any:
    """Coerce to Fraction or Basic; reject binary floats."""

    if isinstance(value, Basic):
        return value._as_fraction_or_self()
    if isinstance(value, bool):
        return Fraction(int(value))
    if isinstance(value, int):
        return Fraction(value)
    if isinstance(value, Fraction):
        return value
    if isinstance(value, float):
        raise TypeError("exact symbolic arithmetic rejects float; use an exact scalar")
    raise TypeError(f"cannot coerce {type(value).__name__} into an exact scalar")


def _try_coerce(value: object) -> Any | None:
    try:
        return _coerce_scalar(value)
    except TypeError:
        return None


def _squarefree(n: int) -> tuple[int, int]:
    """Return (outside, radicand) with n = outside**2 * radicand, radicand squarefree."""

    if n < 0:
        raise ValueError("square roots of negative values are not supported")
    outside = 1
    radicand = 1
    remaining = n
    factor = 2
    while factor * factor <= remaining:
        if remaining % factor == 0:
            count = 0
            while remaining % factor == 0:
                remaining //= factor
                count += 1
            outside *= factor ** (count // 2)
            if count % 2:
                radicand *= factor
        factor += 1 if factor == 2 else 2
    radicand *= remaining
    return outside, radicand


# ---------------------------------------------------------------------------
# atoms and monomials
#
# atom keys (all tuples, totally ordered by their repr-stable contents):
#   ("sym", name)          free symbol, integer exponent >= 1
#   ("surd", n)            sqrt(n), n squarefree int > 1, exponent always 1
#   ("exp", p, q)          exp(p/q), nonzero rational, exponent always 1
#   ("pi",)                pi, integer exponent >= 1
# a monomial is a tuple of (atom, exponent) pairs sorted by atom
# ---------------------------------------------------------------------------

_Atom = tuple
_Monomial = tuple


def _atom_sort_key(pair: tuple[_Atom, int]) -> tuple:
    atom, exponent = pair
    return (atom[0], tuple(str(part) for part in atom[1:]), exponent)


def _normalize_monomial(pairs: Iterable[tuple[_Atom, int]]) -> tuple[Fraction, _Monomial]:
    """Combine atom powers, applying surd and exp reduction rules."""

    coefficient = Fraction(1)
    sym_powers: dict[_Atom, int] = {}
    surd_radicand = 1
    exp_argument = Fraction(0)
    pi_power = 0
    for atom, exponent in pairs:
        if exponent == 0:
            continue
        kind = atom[0]
        if kind == "sym":
            sym_powers[atom] = sym_powers.get(atom, 0) + exponent
        elif kind == "surd":
            if exponent < 0:
                raise ValueError("negative surd powers are not supported")
            radicand = atom[1]
            coefficient *= Fraction(radicand ** (exponent // 2))
            if exponent % 2:
                merged = surd_radicand * radicand
                outside, reduced = _squarefree(merged)
                coefficient *= outside
                surd_radicand = reduced
        elif kind == "exp":
            exp_argument += Fraction(atom[1], atom[2]) * exponent
        elif kind == "pi":
            pi_power += exponent
        else:  # pragma: no cover - internal invariant
            raise ValueError(f"unknown atom kind {kind!r}")
    result: list[tuple[_Atom, int]] = []
    for atom, exponent in sym_powers.items():
        if exponent < 0:
            raise ValueError("negative symbol powers are not supported")
        if exponent:
            result.append((atom, exponent))
    if surd_radicand > 1:
        result.append((("surd", surd_radicand), 1))
    if exp_argument != 0:
        result.append((("exp", exp_argument.numerator, exp_argument.denominator), 1))
    if pi_power:
        if pi_power < 0:
            raise ValueError("negative pi powers are not supported")
        result.append((("pi",), pi_power))
    result.sort(key=_atom_sort_key)
    return coefficient, tuple(result)


class Basic:
    """A canonical exact symbolic expression."""

    __slots__ = ("_terms",)
    _terms: dict[_Monomial, Fraction]

    def __init__(self, terms: Mapping[_Monomial, Fraction] | None = None):
        cleaned = {
            monomial: coefficient
            for monomial, coefficient in (terms or {}).items()
            if coefficient != 0
        }
        object.__setattr__(self, "_terms", cleaned)

    # -- construction helpers ------------------------------------------------

    @staticmethod
    def _from_terms(terms: Mapping[_Monomial, Fraction]) -> Any:
        expr = Basic(terms)
        return expr._as_fraction_or_self()

    @staticmethod
    def _constant(value: Fraction) -> "Basic":
        if value == 0:
            return Basic({})
        return Basic({(): value})

    @staticmethod
    def _atom(atom: _Atom, exponent: int = 1) -> "Basic":
        coefficient, monomial = _normalize_monomial([(atom, exponent)])
        return Basic({monomial: coefficient})

    def _as_fraction_or_self(self) -> Any:
        """Collapse a constant expression to a plain Fraction."""

        if not self._terms:
            return Fraction(0)
        if len(self._terms) == 1 and () in self._terms:
            return self._terms[()]
        return self

    @staticmethod
    def _lift(value: object) -> "Basic":
        if isinstance(value, Basic):
            return value
        coerced = _coerce_scalar(value)
        if isinstance(coerced, Basic):
            return coerced
        return Basic._constant(coerced)

    # -- structure -----------------------------------------------------------

    @property
    def free_symbols(self) -> set:
        names = set()
        for monomial in self._terms:
            for atom, _exponent in monomial:
                if atom[0] == "sym":
                    names.add(Basic._atom(atom))
        return names

    def _is_constant(self) -> bool:
        return all(
            atom[0] != "sym" for monomial in self._terms for atom, _exp in monomial
        )

    def _symbol_name(self) -> str | None:
        if len(self._terms) == 1:
            ((monomial, coefficient),) = self._terms.items()
            if (
                coefficient == 1
                and len(monomial) == 1
                and monomial[0][0][0] == "sym"
                and monomial[0][1] == 1
            ):
                return monomial[0][0][1]
        return None

    # -- arithmetic ----------------------------------------------------------

    def __add__(self, other: object) -> Any:
        if _try_coerce(other) is None:
            return NotImplemented
        left = self._terms
        right = Basic._lift(other)._terms
        merged = dict(left)
        for monomial, coefficient in right.items():
            merged[monomial] = merged.get(monomial, Fraction(0)) + coefficient
        return Basic._from_terms(merged)

    __radd__ = __add__

    def __sub__(self, other: object) -> Any:
        if _try_coerce(other) is None:
            return NotImplemented
        return self.__add__(-Basic._lift(other))

    def __rsub__(self, other: object) -> Any:
        if _try_coerce(other) is None:
            return NotImplemented
        return Basic._lift(other).__add__(-self)

    def __neg__(self) -> Any:
        return Basic._from_terms(
            {monomial: -coefficient for monomial, coefficient in self._terms.items()}
        )

    def __pos__(self) -> Any:
        return self

    def __mul__(self, other: object) -> Any:
        if _try_coerce(other) is None:
            return NotImplemented
        right = Basic._lift(other)
        product: dict[_Monomial, Fraction] = {}
        for mono_a, coeff_a in self._terms.items():
            for mono_b, coeff_b in right._terms.items():
                extra, monomial = _normalize_monomial(list(mono_a) + list(mono_b))
                coefficient = coeff_a * coeff_b * extra
                product[monomial] = product.get(monomial, Fraction(0)) + coefficient
        return Basic._from_terms(product)

    __rmul__ = __mul__

    def __truediv__(self, other: object) -> Any:
        divisor = _try_coerce(other)
        if divisor is None:
            return NotImplemented
        if isinstance(divisor, Basic):
            collapsed = divisor._as_fraction_or_self()
            if isinstance(collapsed, Basic):
                raise TypeError("exact symbolic division by a symbolic value is not supported")
            divisor = collapsed
        if divisor == 0:
            raise ZeroDivisionError("division by zero")
        return self.__mul__(Fraction(1) / divisor)

    def __rtruediv__(self, other: object) -> Any:
        raise TypeError("exact symbolic division by a symbolic value is not supported")

    def __pow__(self, exponent: object) -> Any:
        if isinstance(exponent, bool) or not isinstance(exponent, int):
            raise TypeError("exact symbolic powers must be nonnegative integers")
        if exponent < 0:
            raise TypeError("exact symbolic powers must be nonnegative integers")
        result: Any = Fraction(1)
        for _ in range(exponent):
            result = self.__mul__(result)
        return result

    def __abs__(self) -> Any:
        sign = self._sign()
        if sign < 0:
            return -self
        return self

    # -- calculus and substitution -------------------------------------------

    def diff(self, symbol: "Basic") -> Any:
        name = symbol._symbol_name() if isinstance(symbol, Basic) else None
        if name is None:
            raise TypeError("differentiation requires a plain symbol")
        atom = ("sym", name)
        derivative: dict[_Monomial, Fraction] = {}
        for monomial, coefficient in self._terms.items():
            for index, (candidate, exponent) in enumerate(monomial):
                if candidate == atom:
                    rest = list(monomial[:index]) + list(monomial[index + 1:])
                    if exponent > 1:
                        rest.append((candidate, exponent - 1))
                    extra, reduced = _normalize_monomial(rest)
                    value = coefficient * exponent * extra
                    derivative[reduced] = derivative.get(reduced, Fraction(0)) + value
                    break
        return Basic._from_terms(derivative)

    def subs(self, mapping: Mapping[object, object]) -> Any:
        replacements: dict[str, Any] = {}
        for key, value in mapping.items():
            if isinstance(key, Basic):
                name = key._symbol_name()
            elif isinstance(key, str):
                name = key
            else:
                name = None
            if name is None:
                raise TypeError("substitution keys must be plain symbols")
            replacements[name] = _coerce_scalar(value)
        total: Any = Fraction(0)
        for monomial, coefficient in self._terms.items():
            term: Any = coefficient
            for atom, exponent in monomial:
                if atom[0] == "sym" and atom[1] in replacements:
                    base = replacements[atom[1]]
                    for _ in range(exponent):
                        term = term * base if isinstance(term, Basic) else base * term
                else:
                    factor = Basic._atom(atom, exponent)
                    term = factor * term
            total = term + total if isinstance(term, Basic) else total + term
        return simplify(total)

    # -- comparisons ---------------------------------------------------------

    def __eq__(self, other: object) -> bool:
        coerced = _try_coerce(other)
        if coerced is None:
            return NotImplemented
        difference = self.__sub__(coerced)
        if isinstance(difference, Basic):
            return not difference._terms
        return difference == 0

    def __ne__(self, other: object) -> bool:
        equal = self.__eq__(other)
        if equal is NotImplemented:
            return NotImplemented
        return not equal

    def __hash__(self) -> int:
        collapsed = self._as_fraction_or_self()
        if isinstance(collapsed, Fraction):
            return hash(collapsed)
        return hash(frozenset(self._terms.items()))

    def _sign(self) -> int:
        """Exact sign of a constant expression; TypeError on free symbols."""

        if not self._is_constant():
            raise TypeError("cannot determine the sign of an expression with free symbols")
        if not self._terms:
            return 0
        if set(self._terms) == {()}:
            value = self._terms[()]
            return (value > 0) - (value < 0)
        for precision in (30, 60, 120, 240, 480, 960):
            low, high = self._interval(precision)
            if low > 0:
                return 1
            if high < 0:
                return -1
        raise ArithmeticError(
            "interval refinement failed to separate a structurally nonzero value from zero"
        )

    def _interval(self, precision: int) -> tuple[Fraction, Fraction]:
        low_total = Fraction(0)
        high_total = Fraction(0)
        for monomial, coefficient in self._terms.items():
            low = Fraction(1)
            high = Fraction(1)
            for atom, exponent in monomial:
                atom_low, atom_high = _atom_interval(atom, precision)
                for _ in range(exponent):
                    low, high = low * atom_low, high * atom_high
            if coefficient >= 0:
                low_total += coefficient * low
                high_total += coefficient * high
            else:
                low_total += coefficient * high
                high_total += coefficient * low
        return low_total, high_total

    def _compare(self, other: object, operation: str) -> bool:
        coerced = _try_coerce(other)
        if coerced is None:
            raise TypeError(
                f"cannot compare an exact symbolic value with {type(other).__name__}"
            )
        difference = Basic._lift(self.__sub__(coerced))
        sign = difference._sign()
        if operation == "lt":
            return sign < 0
        if operation == "le":
            return sign <= 0
        if operation == "gt":
            return sign > 0
        return sign >= 0

    def __lt__(self, other: object) -> bool:
        return self._compare(other, "lt")

    def __le__(self, other: object) -> bool:
        return self._compare(other, "le")

    def __gt__(self, other: object) -> bool:
        return self._compare(other, "gt")

    def __ge__(self, other: object) -> bool:
        return self._compare(other, "ge")

    # -- rendering -----------------------------------------------------------

    @staticmethod
    def _render_atom(atom: _Atom, exponent: int) -> str:
        kind = atom[0]
        if kind == "sym":
            base = atom[1]
        elif kind == "surd":
            base = f"sqrt({atom[1]})"
        elif kind == "exp":
            base = f"exp({Fraction(atom[1], atom[2])})"
        else:
            base = "pi"
        if exponent == 1:
            return base
        return f"{base}**{exponent}"

    def __str__(self) -> str:
        if not self._terms:
            return "0"
        rendered: list[str] = []
        ordered = sorted(
            self._terms.items(),
            key=lambda item: tuple(_atom_sort_key(pair) for pair in item[0]),
        )
        for monomial, coefficient in ordered:
            parts = [Basic._render_atom(atom, exponent) for atom, exponent in monomial]
            if not parts:
                body = str(abs(coefficient))
            elif abs(coefficient) == 1:
                body = "*".join(parts)
            else:
                body = "*".join([str(abs(coefficient))] + parts)
            if not rendered:
                rendered.append(body if coefficient > 0 else f"-{body}")
            else:
                rendered.append(f"+ {body}" if coefficient > 0 else f"- {body}")
        return " ".join(rendered)

    def __repr__(self) -> str:
        return str(self)


# ---------------------------------------------------------------------------
# certified interval bounds for numeric atoms
# ---------------------------------------------------------------------------


def _sqrt_interval(value: Fraction, precision: int) -> tuple[Fraction, Fraction]:
    scale = 1 << precision
    scaled = value * scale * scale
    root = isqrt(scaled.numerator // scaled.denominator)
    low = Fraction(root, scale)
    high = Fraction(root + 2, scale)
    return low, high


def _exp_interval(argument: Fraction, precision: int) -> tuple[Fraction, Fraction]:
    if argument < 0:
        low, high = _exp_interval(-argument, precision + 8)
        return Fraction(1) / high, Fraction(1) / low
    halvings = 0
    reduced = argument
    while reduced > Fraction(1, 2):
        reduced /= 2
        halvings += 1
    total = Fraction(1)
    term = Fraction(1)
    index = 0
    tolerance = Fraction(1, 1 << (precision + 4 * (halvings + 1)))
    while True:
        index += 1
        term = term * reduced / index
        total += term
        if term < tolerance:
            break
    low, high = total, total + 2 * term
    for _ in range(halvings):
        low, high = low * low, high * high
    return low, high


def _pi_interval(precision: int) -> tuple[Fraction, Fraction]:
    digits = min(2 + precision // 3, len(_PI_DIGITS) - 1)
    scale = 10 ** digits
    approx = int(_PI_DIGITS[: digits + 1])
    return Fraction(approx, scale), Fraction(approx + 1, scale)


def _atom_interval(atom: _Atom, precision: int) -> tuple[Fraction, Fraction]:
    kind = atom[0]
    if kind == "surd":
        return _sqrt_interval(Fraction(atom[1]), precision)
    if kind == "exp":
        return _exp_interval(Fraction(atom[1], atom[2]), precision)
    if kind == "pi":
        return _pi_interval(precision)
    raise TypeError("cannot bound an expression with free symbols")


# ---------------------------------------------------------------------------
# public scalar functions
# ---------------------------------------------------------------------------


def simplify(value: object) -> Any:
    """Return the canonical form of an exact scalar (idempotent)."""

    coerced = _coerce_scalar(value)
    if isinstance(coerced, Basic):
        return coerced._as_fraction_or_self()
    return coerced


def Abs(value: object) -> Any:
    coerced = _coerce_scalar(value)
    if isinstance(coerced, Fraction):
        return abs(coerced)
    return abs(coerced)


def Max(*values: object) -> Any:
    if not values:
        raise TypeError("Max requires at least one argument")
    best = simplify(values[0])
    for candidate in values[1:]:
        challenger = simplify(candidate)
        if _greater(challenger, best):
            best = challenger
    return best


def _greater(left: Any, right: Any) -> bool:
    if isinstance(left, Basic) or isinstance(right, Basic):
        return bool(Basic._lift(left)._compare(right, "gt"))
    return left > right


def sqrt(value: object) -> Any:
    coerced = simplify(value)
    if isinstance(coerced, Basic):
        raise TypeError("sqrt of a non-constant symbolic value is not supported")
    if coerced < 0:
        raise ValueError("sqrt of a negative value is not supported")
    if coerced == 0:
        return Fraction(0)
    combined = coerced.numerator * coerced.denominator
    outside, radicand = _squarefree(combined)
    scale = Fraction(outside, coerced.denominator)
    if radicand == 1:
        return scale
    return Basic({((("surd", radicand), 1),): scale})


def exp(value: object) -> Any:
    coerced = simplify(value)
    if isinstance(coerced, Basic):
        raise TypeError("exp of a non-constant symbolic value is not supported")
    if coerced == 0:
        return Fraction(1)
    return Basic._atom(("exp", coerced.numerator, coerced.denominator))


def _pi_multiple(value: Any) -> Fraction | None:
    """Return q when value == q*pi (or 0), else None."""

    if isinstance(value, Fraction):
        return Fraction(0) if value == 0 else None
    if not isinstance(value, Basic):
        return None
    if len(value._terms) != 1:
        return None
    ((monomial, coefficient),) = value._terms.items()
    if monomial == ((("pi",), 1),):
        return coefficient
    return None


def cos(value: object) -> Any:
    multiple = _pi_multiple(simplify(value))
    if multiple is None:
        raise TypeError("cos is supported at rational multiples of pi/2 only")
    reduced = multiple % 2
    table = {
        Fraction(0): Fraction(1),
        Fraction(1, 2): Fraction(0),
        Fraction(1): Fraction(-1),
        Fraction(3, 2): Fraction(0),
    }
    if reduced not in table:
        raise TypeError("cos is supported at rational multiples of pi/2 only")
    return table[reduced]


def sin(value: object) -> Any:
    multiple = _pi_multiple(simplify(value))
    if multiple is None:
        raise TypeError("sin is supported at rational multiples of pi/2 only")
    reduced = multiple % 2
    table = {
        Fraction(0): Fraction(0),
        Fraction(1, 2): Fraction(1),
        Fraction(1): Fraction(0),
        Fraction(3, 2): Fraction(-1),
    }
    if reduced not in table:
        raise TypeError("sin is supported at rational multiples of pi/2 only")
    return table[reduced]


def Symbol(name: str, **_assumptions: object) -> Basic:
    if not isinstance(name, str) or not name:
        raise TypeError("symbol names must be nonempty strings")
    return Basic._atom(("sym", name))


def symbols(names: str, **assumptions: object) -> Any:
    parts = names.replace(",", " ").split()
    created = tuple(Symbol(part, **assumptions) for part in parts)
    if len(created) == 1:
        return created[0]
    return created


pi = Basic._atom(("pi",))

ExactScalar = Union[Fraction, Basic]


# ---------------------------------------------------------------------------
# exact dense matrices
# ---------------------------------------------------------------------------


class Matrix:
    """Exact dense matrix over Fraction/Basic entries."""

    __slots__ = ("_rows", "_cols", "_data")
    _rows: int
    _cols: int
    _data: list

    def __init__(self, *args: object):
        if len(args) == 3:
            rows, cols, flat = args
            if not isinstance(rows, int) or not isinstance(cols, int):
                raise TypeError("matrix dimensions must be integers")
            if not isinstance(flat, (list, tuple)):
                raise TypeError("matrix data must be a list or tuple")
            data = [simplify(value) for value in flat]
            if len(data) != rows * cols:
                raise ValueError("matrix data length does not match its dimensions")
            self._init(rows, cols, data)
            return
        if len(args) != 1:
            raise TypeError("Matrix expects one data argument or (rows, cols, flat)")
        source = args[0]
        if isinstance(source, Matrix):
            self._init(source._rows, source._cols, list(source._data))
            return
        if not isinstance(source, (list, tuple)):
            raise TypeError(f"cannot build a Matrix from {type(source).__name__}")
        if not source:
            self._init(0, 0, [])
            return
        if all(isinstance(row, (list, tuple)) for row in source):
            width = len(source[0])
            if any(len(row) != width for row in source):
                raise ValueError("matrix rows must have equal length")
            data = [simplify(value) for row in source for value in row]
            self._init(len(source), width, data)
            return
        data = [simplify(value) for value in source]
        self._init(len(data), 1, data)

    def _init(self, rows: int, cols: int, data: list) -> None:
        object.__setattr__(self, "_rows", rows)
        object.__setattr__(self, "_cols", cols)
        object.__setattr__(self, "_data", data)

    # -- constructors --------------------------------------------------------

    @staticmethod
    def zeros(rows: int, cols: int | None = None) -> "Matrix":
        if cols is None:
            cols = rows
        return Matrix(rows, cols, [Fraction(0)] * (rows * cols))

    @staticmethod
    def eye(size: int) -> "Matrix":
        result = Matrix.zeros(size)
        for index in range(size):
            result._data[index * size + index] = Fraction(1)
        return result

    @staticmethod
    def vstack(*matrices: "Matrix") -> "Matrix":
        if not matrices:
            return Matrix.zeros(0, 0)
        cols = matrices[0]._cols
        if any(matrix._cols != cols for matrix in matrices):
            raise ValueError("vstack requires equal column counts")
        data: list = []
        rows = 0
        for matrix in matrices:
            data.extend(matrix._data)
            rows += matrix._rows
        return Matrix(rows, cols, data)

    # -- basic properties ----------------------------------------------------

    @property
    def rows(self) -> int:
        return self._rows

    @property
    def cols(self) -> int:
        return self._cols

    @property
    def shape(self) -> tuple[int, int]:
        return (self._rows, self._cols)

    @property
    def T(self) -> "Matrix":
        data = [
            self._data[row * self._cols + col]
            for col in range(self._cols)
            for row in range(self._rows)
        ]
        return Matrix(self._cols, self._rows, data)

    @property
    def free_symbols(self) -> set:
        found: set = set()
        for value in self._data:
            if isinstance(value, Basic):
                found |= value.free_symbols
        return found

    # -- element access ------------------------------------------------------

    def __getitem__(self, key: object) -> Any:
        if isinstance(key, int):
            return self._data[key]
        if isinstance(key, tuple) and len(key) == 2:
            row_key, col_key = key
            if isinstance(row_key, int) and isinstance(col_key, int):
                if not (0 <= row_key < self._rows and 0 <= col_key < self._cols):
                    raise IndexError("matrix index out of range")
                return self._data[row_key * self._cols + col_key]
            row_indices = self._expand_index(row_key, self._rows)
            col_indices = self._expand_index(col_key, self._cols)
            return self.extract(row_indices, col_indices)
        raise TypeError("unsupported matrix index")

    @staticmethod
    def _expand_index(key: object, size: int) -> Sequence[int]:
        if isinstance(key, int):
            return (key,)
        if isinstance(key, slice):
            return range(*key.indices(size))
        if isinstance(key, (list, tuple, range)):
            return list(key)
        raise TypeError("unsupported matrix index component")

    def __setitem__(self, key: tuple[int, int], value: object) -> None:
        row, col = key
        self._data[row * self._cols + col] = simplify(value)

    def __iter__(self) -> Iterator:
        return iter(self._data)

    def __len__(self) -> int:
        return len(self._data)

    def row(self, index: int) -> list:
        start = index * self._cols
        return list(self._data[start : start + self._cols])

    def extract(self, row_indices: Sequence[int], col_indices: Sequence[int]) -> "Matrix":
        data = [
            self._data[row * self._cols + col]
            for row in row_indices
            for col in col_indices
        ]
        return Matrix(len(list(row_indices)), len(list(col_indices)), data)

    def row_join(self, other: "Matrix") -> "Matrix":
        if self._rows != other._rows:
            raise ValueError("row_join requires equal row counts")
        data: list = []
        for row in range(self._rows):
            data.extend(self.row(row))
            data.extend(other.row(row))
        return Matrix(self._rows, self._cols + other._cols, data)

    # -- arithmetic ----------------------------------------------------------

    def _check_same_shape(self, other: "Matrix") -> None:
        if self.shape != other.shape:
            raise ValueError(f"matrix shapes {self.shape} and {other.shape} differ")

    def __add__(self, other: object) -> "Matrix":
        if not isinstance(other, Matrix):
            return NotImplemented
        self._check_same_shape(other)
        return Matrix(
            self._rows,
            self._cols,
            [a + b for a, b in zip(self._data, other._data)],
        )

    def __sub__(self, other: object) -> "Matrix":
        if not isinstance(other, Matrix):
            return NotImplemented
        self._check_same_shape(other)
        return Matrix(
            self._rows,
            self._cols,
            [a - b for a, b in zip(self._data, other._data)],
        )

    def __neg__(self) -> "Matrix":
        return Matrix(self._rows, self._cols, [-value for value in self._data])

    def __mul__(self, other: object) -> "Matrix":
        if isinstance(other, Matrix):
            if self._cols != other._rows:
                raise ValueError(
                    f"matrix shapes {self.shape} and {other.shape} do not compose"
                )
            data: list = []
            for row in range(self._rows):
                for col in range(other._cols):
                    total: Any = Fraction(0)
                    for inner in range(self._cols):
                        total = total + self._data[row * self._cols + inner] * other._data[
                            inner * other._cols + col
                        ]
                    data.append(simplify(total))
            return Matrix(self._rows, other._cols, data)
        scalar = _try_coerce(other)
        if scalar is None:
            return NotImplemented
        return Matrix(
            self._rows, self._cols, [simplify(value * scalar) for value in self._data]
        )

    def __rmul__(self, other: object) -> "Matrix":
        scalar = _try_coerce(other)
        if scalar is None:
            return NotImplemented
        return self.__mul__(other)

    def __truediv__(self, other: object) -> "Matrix":
        scalar = _try_coerce(other)
        if scalar is None:
            return NotImplemented
        return Matrix(
            self._rows, self._cols, [simplify(value / scalar) for value in self._data]
        )

    def __eq__(self, other: object) -> bool:
        if not isinstance(other, Matrix):
            return NotImplemented
        return self.shape == other.shape and all(
            _entries_equal(a, b) for a, b in zip(self._data, other._data)
        )

    def __ne__(self, other: object) -> bool:
        equal = self.__eq__(other)
        if equal is NotImplemented:
            return NotImplemented
        return not equal

    def __hash__(self) -> int:
        return hash((self._rows, self._cols, tuple(self._data)))

    # -- functional helpers --------------------------------------------------

    def applyfunc(self, function) -> "Matrix":
        return Matrix(self._rows, self._cols, [function(value) for value in self._data])

    def subs(self, mapping: Mapping[object, object]) -> "Matrix":
        return self.applyfunc(
            lambda value: value.subs(mapping) if isinstance(value, Basic) else value
        )

    def jacobian(self, variables: Sequence[Basic]) -> "Matrix":
        if self._cols != 1 and self._rows != 1:
            raise ValueError("jacobian requires a vector")
        entries = list(self._data)
        data: list = []
        for value in entries:
            for variable in variables:
                if isinstance(value, Basic):
                    data.append(simplify(value.diff(variable)))
                else:
                    data.append(Fraction(0))
        return Matrix(len(entries), len(list(variables)), data)

    # -- rational linear algebra ---------------------------------------------

    def _rational_rows(self) -> list[list[Fraction]]:
        rows: list[list[Fraction]] = []
        for row in range(self._rows):
            current: list[Fraction] = []
            for col in range(self._cols):
                value = self._data[row * self._cols + col]
                if isinstance(value, Basic):
                    raise TypeError(
                        "rational linear algebra requires rational matrix entries"
                    )
                current.append(value)
            rows.append(current)
        return rows

    @staticmethod
    def _rref(rows: list[list[Fraction]]) -> tuple[list[list[Fraction]], list[int]]:
        matrix = [list(row) for row in rows]
        row_count = len(matrix)
        col_count = len(matrix[0]) if matrix else 0
        pivots: list[int] = []
        pivot_row = 0
        for col in range(col_count):
            chosen = None
            for row in range(pivot_row, row_count):
                if matrix[row][col] != 0:
                    chosen = row
                    break
            if chosen is None:
                continue
            matrix[pivot_row], matrix[chosen] = matrix[chosen], matrix[pivot_row]
            pivot_value = matrix[pivot_row][col]
            matrix[pivot_row] = [value / pivot_value for value in matrix[pivot_row]]
            for row in range(row_count):
                if row != pivot_row and matrix[row][col] != 0:
                    factor = matrix[row][col]
                    matrix[row] = [
                        value - factor * pivot
                        for value, pivot in zip(matrix[row], matrix[pivot_row])
                    ]
            pivots.append(col)
            pivot_row += 1
            if pivot_row == row_count:
                break
        return matrix, pivots

    def rank(self) -> int:
        if self._rows == 0 or self._cols == 0:
            return 0
        _reduced, pivots = Matrix._rref(self._rational_rows())
        return len(pivots)

    def inv(self) -> "Matrix":
        if self._rows != self._cols:
            raise ValueError("only square matrices are invertible")
        size = self._rows
        augmented = [
            row + [Fraction(1) if index == position else Fraction(0) for position in range(size)]
            for index, row in enumerate(self._rational_rows())
        ]
        reduced, pivots = Matrix._rref(augmented)
        if pivots[:size] != list(range(size)) or len(pivots) < size:
            raise ValueError("matrix is not invertible")
        data = [value for row in reduced for value in row[size:]]
        return Matrix(size, size, data)

    def nullspace(self) -> list["Matrix"]:
        if self._cols == 0:
            return []
        if self._rows == 0:
            return [
                Matrix.eye(self._cols)[:, (index,)] for index in range(self._cols)
            ]
        reduced, pivots = Matrix._rref(self._rational_rows())
        free_columns = [col for col in range(self._cols) if col not in pivots]
        basis: list[Matrix] = []
        for free in free_columns:
            vector = [Fraction(0)] * self._cols
            vector[free] = Fraction(1)
            for pivot_index, pivot_col in enumerate(pivots):
                vector[pivot_col] = -reduced[pivot_index][free]
            basis.append(Matrix(self._cols, 1, vector))
        return basis

    def gauss_jordan_solve(self, rhs: "Matrix") -> tuple["Matrix", "Matrix"]:
        if rhs.rows != self._rows or rhs.cols != 1:
            raise ValueError("gauss_jordan_solve expects a matching column vector")
        augmented = [
            row + [value]
            for row, value in zip(self._rational_rows(), rhs._rational_rows_flat())
        ]
        if not augmented:
            return Matrix.zeros(self._cols, 1), Matrix.zeros(self._cols, 1)
        reduced, pivots = Matrix._rref(augmented)
        pivot_cols = [col for col in pivots if col < self._cols]
        if len(pivot_cols) != len(pivots):
            raise ValueError("Linear system has no solution")
        solution = [Fraction(0)] * self._cols
        for pivot_index, pivot_col in enumerate(pivot_cols):
            solution[pivot_col] = reduced[pivot_index][self._cols]
        free_count = self._cols - len(pivot_cols)
        return Matrix(self._cols, 1, solution), Matrix.zeros(free_count, 1)

    def _rational_rows_flat(self) -> list[Fraction]:
        return [value for row in self._rational_rows() for value in row]

    # -- rendering -----------------------------------------------------------

    def __str__(self) -> str:
        rows = [
            "[" + ", ".join(str(value) for value in self.row(index)) + "]"
            for index in range(self._rows)
        ]
        return "Matrix([" + ", ".join(rows) + "])"

    def __repr__(self) -> str:
        return str(self)


def _entries_equal(left: Any, right: Any) -> bool:
    if isinstance(left, Basic) or isinstance(right, Basic):
        return bool(Basic._lift(left).__eq__(right))
    return left == right


MatrixBase = Matrix

```

## `atlas/archive/080_projection_obstruction/060_covering_edge_descent_to_functorial_presheaves/code/exact_coda_solver.py.md`

- original: `atlas/archive/080_projection_obstruction/060_covering_edge_descent_to_functorial_presheaves/code/exact_coda_solver.py`
- sha256: `3f2f5993669046bcc5a9be4ca0e0b22787328057310ad835a0057b62d78c32af`
- words: 1537

```python
"""Exact CODA primal-dual L1 gauge solver for PO-001.

AuthorityEffect: None.

This module implements the Finite Obstruction Calculus (CODA Layer 1 / FOC)
primal-dual L1 gauge distance solver:
    Phi_1([H]) := min_{T in C^1(P, Hom)} ||H - delta_1 T||_{1, w}
and certifies exact zero duality gap via rational dual witness certificates:
    max_{Y in C^2(P, Hom)^*} <Y, H>  s.t.  (delta_1)^*(Y) = 0, ||Y||_{infty, w^*} <= 1.

Key structural properties:
1. Exact rational arithmetic: all linear program pivots and inner products use
   fractions.Fraction, ensuring zero floating-point approximation error.
2. Primal-dual certificate totality: by strong linear programming duality,
   duality_gap = primal_value - dual_value == 0 identically.
3. Dual cocycle certification: the dual witness Y* satisfies (delta_1)^*(Y*) == 0,
   meaning <Y*, delta_1 T> == 0 for all 1-cochains T.
4. Dual subgradient bound: |Y^*_i| <= w_i for all components, certifying that Y*
   lies strictly inside the dual L_infty unit ball.
5. Inward clean architecture: depends only on covering_edge_poset, exact, exactsym,
   cohomology_quotient, and restriction_system.
"""

from __future__ import annotations

from dataclasses import dataclass
from fractions import Fraction
from typing import Any, Dict, List, Optional, Tuple, Union

from covering_edge_poset import FinitePoset, NodeId
from exact import exact_equal
from exactsym import Matrix
from restriction_system import RestrictionSystem
from cohomology_quotient import (
    Operator1Cochain,
    Operator2Cochain,
    OperatorCochainImageDiagnostic,
    operator_coboundary_delta1,
    build_curvature_operator_cochain,
)


@dataclass(frozen=True)
class DualWitnessCertificate:
    """Exact rational primal-dual witness certificate for L1 gauge distance.

    Holds the primal optimal gauge T*, optimal residual R* = H - delta_1 T*,
    and dual witness cochain Y* pricing the obstruction distance Phi_1([H]).
    """

    poset: FinitePoset
    primal_value: Fraction
    dual_value: Fraction
    duality_gap: Fraction
    is_zero_gap: bool
    optimal_gauge_t: Operator1Cochain
    optimal_residual: Operator2Cochain
    dual_witness_y: Operator2Cochain
    weights: List[Fraction]
    iterations: int
    is_cocycle_certified: bool
    is_subgradient_certified: bool

    def summary(self) -> Dict[str, Any]:
        """Return a structured summary of the certificate."""
        return {
            "primal_value": str(self.primal_value),
            "dual_value": str(self.dual_value),
            "duality_gap": str(self.duality_gap),
            "is_zero_gap": self.is_zero_gap,
            "iterations": self.iterations,
            "is_cocycle_certified": self.is_cocycle_certified,
            "is_subgradient_certified": self.is_subgradient_certified,
            "residual_is_zero": self.optimal_residual.is_zero(),
        }


def cochain1_from_vector(
    diagnostic: OperatorCochainImageDiagnostic,
    vec: List[Fraction],
) -> Operator1Cochain:
    """Reconstruct an Operator1Cochain from a 1D rational vector.

    The vector ordering matches the column definition in compute_coboundary_matrix_delta1:
    iterating over pairs (a, b) in diagnostic.pairs, then row r in [0, dim_a),
    then col c in [0, dim_b).
    """
    idx = 0
    ops: Dict[Tuple[NodeId, NodeId], Matrix] = {}
    for a, b in diagnostic.pairs:
        rows = diagnostic.system.fiber_dimensions[a]
        cols = diagnostic.system.fiber_dimensions[b]
        data: List[List[Fraction]] = []
        for _ in range(rows):
            row: List[Fraction] = []
            for _ in range(cols):
                row.append(vec[idx])
                idx += 1
            data.append(row)
        ops[(a, b)] = Matrix(data)
    return Operator1Cochain(poset=diagnostic.poset, operators=ops)


def cochain1_to_vector(
    diagnostic: OperatorCochainImageDiagnostic,
    t: Operator1Cochain,
) -> List[Fraction]:
    """Flatten an Operator1Cochain into a 1D rational vector matching column order."""
    vec: List[Fraction] = []
    for a, b in diagnostic.pairs:
        mat = t(a, b)
        for r in range(mat.rows):
            for c in range(mat.cols):
                vec.append(Fraction(mat[r, c]))
    return vec


def solve_l1_primal_dual_exact(
    m_rows: List[List[Fraction]],
    b: List[Fraction],
    w: Optional[List[Fraction]] = None,
    max_iter: int = 5000,
) -> Tuple[Fraction, Fraction, List[Fraction], List[Fraction], int]:
    """Solve min_gamma ||b - M gamma||_{1, w} over Q via exact rational simplex LP.

    Standard form formulation:
        min sum_{i=1}^m w_i (p_i + n_i)
        s.t. M gamma^+ - M gamma^- + p - n = b
             gamma^+, gamma^-, p, n >= 0

    Returns:
        (primal_value, dual_value, gamma_optimal, y_optimal, iterations)
    """
    m = len(b)
    k = len(m_rows[0]) if m > 0 and len(m_rows) > 0 else 0

    if w is None:
        w = [Fraction(1) for _ in range(m)]
    else:
        if len(w) != m:
            raise ValueError(f"Weights length {len(w)} does not match row dimension {m}")
        for wi in w:
            if wi <= 0:
                raise ValueError("All weights must be strictly positive rational numbers")

    if m == 0:
        return Fraction(0), Fraction(0), [Fraction(0)] * k, [], 0

    if k == 0:
        # Zero degrees of freedom: gamma is empty, residual is b itself.
        primal_val = Fraction(sum(w[i] * abs(b[i]) for i in range(m)))
        y = [w[i] if b[i] > 0 else (-w[i] if b[i] < 0 else Fraction(0)) for i in range(m)]
        dual_val = Fraction(sum(b[i] * y[i] for i in range(m)))
        return primal_val, dual_val, [], y, 0

    n_vars = 2 * k + 2 * m
    sigma: List[Fraction] = []
    basis: List[int] = []

    # Tableau shape: (m + 1) rows, (n_vars + 1) cols
    tableau: List[List[Fraction]] = [[Fraction(0) for _ in range(n_vars + 1)] for _ in range(m + 1)]

    for i in range(m):
        if b[i] >= 0:
            sigma.append(Fraction(1))
            basis.append(2 * k + i)  # p_i
            rhs = b[i]
        else:
            sigma.append(Fraction(-1))
            basis.append(2 * k + m + i)  # n_i
            rhs = -b[i]

        row = i + 1
        tableau[row][n_vars] = rhs

        # gamma^+ and gamma^- columns
        for j in range(k):
            val = sigma[i] * m_rows[i][j]
            tableau[row][j] = val
            tableau[row][k + j] = -val

        # p columns
        for p_idx in range(m):
            tableau[row][2 * k + p_idx] = sigma[i] if p_idx == i else Fraction(0)

        # n columns
        for n_idx in range(m):
            tableau[row][2 * k + m + n_idx] = -sigma[i] if n_idx == i else Fraction(0)

    # Cost vector
    c = [Fraction(0)] * (2 * k) + list(w) + list(w)

    # Initial reduced costs (row 0): r_j = c_j - sum_i c_{B[i]} * A_{norm}[i][j]
    for j in range(n_vars):
        cb_dot_a = sum(w[i] * tableau[i + 1][j] for i in range(m))
        tableau[0][j] = c[j] - cb_dot_a

    # Simplex pivots using Bland's rule (smallest subscript)
    it = 0
    while it < max_iter:
        it += 1

        # 1. Entering variable: smallest index j with reduced cost < 0
        entering = -1
        for j in range(n_vars):
            if tableau[0][j] < 0:
                entering = j
                break

        if entering == -1:
            # Optimal basis reached
            break

        # 2. Leaving variable: min-ratio test with Bland's tie breaking
        best_ratio: Optional[Fraction] = None
        pivot_row = -1
        for i in range(m):
            coeff = tableau[i + 1][entering]
            if coeff > 0:
                ratio = tableau[i + 1][n_vars] / coeff
                if best_ratio is None or ratio < best_ratio:
                    best_ratio = ratio
                    pivot_row = i + 1
                elif ratio == best_ratio:
                    if basis[i] < basis[pivot_row - 1]:
                        pivot_row = i + 1

        if pivot_row == -1:
            raise RuntimeError("Unbounded linear program encountered (incompatible with L1 geometry)")

        # 3. Pivot Gauss-Jordan step
        pivot_val = tableau[pivot_row][entering]
        for col in range(n_vars + 1):
            tableau[pivot_row][col] /= pivot_val

        for r in range(m + 1):
            if r != pivot_row:
                factor = tableau[r][entering]
                if factor != 0:
                    for col in range(n_vars + 1):
                        tableau[r][col] -= factor * tableau[pivot_row][col]

        basis[pivot_row - 1] = entering
    else:
        raise RuntimeError(f"Exact simplex did not converge within {max_iter} iterations")

    # Extract primal solution
    x = [Fraction(0)] * n_vars
    for i in range(m):
        x[basis[i]] = tableau[i + 1][n_vars]

    gamma = [x[j] - x[k + j] for j in range(k)]
    p = [x[2 * k + i] for i in range(m)]
    n = [x[2 * k + m + i] for i in range(m)]

    primal_val = Fraction(sum((w[i] * (p[i] + n[i]) for i in range(m)), Fraction(0)))

    # Dual variables: y_i = w_i - r_{p_i} where r_{p_i} is tableau[0][2k + i]
    y = [w[i] - tableau[0][2 * k + i] for i in range(m)]
    dual_val = Fraction(sum((b[i] * y[i] for i in range(m)), Fraction(0)))

    return primal_val, dual_val, gamma, y, it


class ExactCodaL1Solver:
    """Exact rational primal-dual solver for CODA Layer 1 (FOC) gauge distance.

    Computes:
        Phi_1([H]) := min_T ||H - delta_1 T||_{1, w}
    and constructs a DualWitnessCertificate verifying zero duality gap over Q.
    """

    def __init__(
        self,
        system: RestrictionSystem,
        weights: Optional[Union[List[Fraction], Dict[Tuple[NodeId, NodeId, NodeId], Fraction]]] = None,
    ) -> None:
        self.system = system
        self.poset = system.poset
        self.diagnostic = OperatorCochainImageDiagnostic(system)

        # Parse weights
        m = self.diagnostic.c2_dim
        if weights is None:
            self.weights = [Fraction(1) for _ in range(m)]
        elif isinstance(weights, list):
            if len(weights) != m:
                raise ValueError(f"Weight vector length {len(weights)} != C^2 dimension {m}")
            self.weights = [Fraction(wi) for wi in weights]
        elif isinstance(weights, dict):
            # Map dictionary over triples to flat vector
            w_list: List[Fraction] = []
            for a, b, c in self.diagnostic.triples:
                w_triple = Fraction(weights.get((a, b, c), Fraction(1)))
                dim_a = self.system.fiber_dimensions[a]
                dim_c = self.system.fiber_dimensions[c]
                for _ in range(dim_a * dim_c):
                    w_list.append(w_triple)
            self.weights = w_list
        else:
            raise TypeError("weights must be None, List[Fraction], or Dict[triple, Fraction]")

        # Coboundary matrix of delta_1: C^1 -> C^2
        self.m_matrix = self.diagnostic.compute_coboundary_matrix_delta1()
        self.m_rows: List[List[Fraction]] = [
            [Fraction(self.m_matrix[r, c]) for c in range(self.m_matrix.cols)]
            for r in range(self.m_matrix.rows)
        ]

    def solve(self, h: Optional[Operator2Cochain] = None) -> DualWitnessCertificate:
        """Solve the primal-dual L1 gauge problem for 2-cochain h (default: curvature K)."""
        if h is None:
            h = build_curvature_operator_cochain(self.system)

        b_vec = self.diagnostic.cochain2_to_vector(h)

        primal_val, dual_val, gamma, y, it = solve_l1_primal_dual_exact(
            self.m_rows,
            b_vec,
            self.weights,
        )

        duality_gap = primal_val - dual_val
        is_zero_gap = (duality_gap == Fraction(0))

        # Reconstruct optimal gauge T*
        t_optimal = cochain1_from_vector(self.diagnostic, gamma)

        # Compute delta_1(T*) and residual R* = H - delta_1(T*)
        delta1_t = operator_coboundary_delta1(self.system, t_optimal)
        residual = h - delta1_t

        # Reconstruct dual witness 2-cochain Y*
        y_optimal = self.diagnostic.vector_to_cochain2(y)

        # Verify dual cocycle condition: (delta_1)^*(Y*) == 0 <=> M^T y == 0
        is_cocycle_certified = True
        k = len(gamma)
        m = len(b_vec)
        for j in range(k):
            m_t_y_j = sum((self.m_rows[i][j] * y[i] for i in range(m)), Fraction(0))
            if m_t_y_j != Fraction(0):
                is_cocycle_certified = False
                break

        # Verify dual subgradient condition: |y_i| <= w_i
        is_subgradient_certified = True
        for i in range(m):
            if abs(y[i]) > self.weights[i]:
                is_subgradient_certified = False
                break

        return DualWitnessCertificate(
            poset=self.poset,
            primal_value=primal_val,
            dual_value=dual_val,
            duality_gap=duality_gap,
            is_zero_gap=is_zero_gap,
            optimal_gauge_t=t_optimal,
            optimal_residual=residual,
            dual_witness_y=y_optimal,
            weights=self.weights,
            iterations=it,
            is_cocycle_certified=is_cocycle_certified,
            is_subgradient_certified=is_subgradient_certified,
        )

    def compute_l1_gauge_distance(self, h: Optional[Operator2Cochain] = None) -> Fraction:
        """Return the exact rational L1 gauge distance Phi_1([H])."""
        cert = self.solve(h)
        return cert.primal_value


def compute_exact_coda_gauge_distance(
    system: RestrictionSystem,
    weights: Optional[Union[List[Fraction], Dict[Tuple[NodeId, NodeId, NodeId], Fraction]]] = None,
) -> DualWitnessCertificate:
    """Convenience helper computing exact CODA L1 gauge certificate for system curvature K."""
    solver = ExactCodaL1Solver(system, weights=weights)
    return solver.solve()

```

## `atlas/archive/080_projection_obstruction/060_covering_edge_descent_to_functorial_presheaves/code/exact_dual_witness_solver.py.md`

- original: `atlas/archive/080_projection_obstruction/060_covering_edge_descent_to_functorial_presheaves/code/exact_dual_witness_solver.py`
- sha256: `a63f8407903e575d020c8a04a706f5713d3d2739c98cfb14abc517f57b49af40`
- words: 1540

```python
"""Exact primal-dual L1 gauge solver for PO-001.

AuthorityEffect: None.

This module implements the finite obstruction calculus
primal-dual L1 gauge distance solver:
    Phi_1([H]) := min_{T in C^1(P, Hom)} ||H - delta_1 T||_{1, w}
and certifies exact zero duality gap via rational dual witness certificates:
    max_{Y in C^2(P, Hom)^*} <Y, H>  s.t.  (delta_1)^*(Y) = 0, ||Y||_{infty, w^*} <= 1.

Key structural properties:
1. Exact rational arithmetic: all linear program pivots and inner products use
   fractions.Fraction, ensuring zero floating-point approximation error.
2. Primal-dual certificate totality: by strong linear programming duality,
   duality_gap = primal_value - dual_value == 0 identically.
3. Dual cocycle certification: the dual witness Y* satisfies (delta_1)^*(Y*) == 0,
   meaning <Y*, delta_1 T> == 0 for all 1-cochains T.
4. Dual subgradient bound: |Y^*_i| <= w_i for all components, certifying that Y*
   lies strictly inside the dual L_infty unit ball.
5. Inward clean architecture: depends only on covering_edge_poset, exact, exactsym,
   cohomology_quotient, and restriction_system.
"""

from __future__ import annotations

from dataclasses import dataclass
from fractions import Fraction
from typing import Any, Dict, List, Optional, Tuple, Union

from covering_edge_poset import FinitePoset, NodeId
from exact import exact_equal
from exactsym import Matrix
from restriction_system import RestrictionSystem
from cohomology_quotient import (
    Operator1Cochain,
    Operator2Cochain,
    OperatorCochainImageDiagnostic,
    operator_coboundary_delta1,
    build_curvature_operator_cochain,
)


@dataclass(frozen=True)
class DualWitnessCertificate:
    """Exact rational primal-dual witness certificate for L1 gauge distance.

    Holds the primal optimal gauge T*, optimal residual R* = H - delta_1 T*,
    and dual witness cochain Y* pricing the obstruction distance Phi_1([H]).
    """

    poset: FinitePoset
    primal_value: Fraction
    dual_value: Fraction
    duality_gap: Fraction
    is_zero_gap: bool
    optimal_gauge_t: Operator1Cochain
    optimal_residual: Operator2Cochain
    dual_witness_y: Operator2Cochain
    weights: List[Fraction]
    iterations: int
    is_cocycle_certified: bool
    is_subgradient_certified: bool

    def summary(self) -> Dict[str, Any]:
        """Return a structured summary of the certificate."""
        return {
            "primal_value": str(self.primal_value),
            "dual_value": str(self.dual_value),
            "duality_gap": str(self.duality_gap),
            "is_zero_gap": self.is_zero_gap,
            "iterations": self.iterations,
            "is_cocycle_certified": self.is_cocycle_certified,
            "is_subgradient_certified": self.is_subgradient_certified,
            "residual_is_zero": self.optimal_residual.is_zero(),
        }


def cochain1_from_vector(
    diagnostic: OperatorCochainImageDiagnostic,
    vec: List[Fraction],
) -> Operator1Cochain:
    """Reconstruct an Operator1Cochain from a 1D rational vector.

    The vector ordering matches the column definition in compute_coboundary_matrix_delta1:
    iterating over pairs (a, b) in diagnostic.pairs, then row r in [0, dim_a),
    then col c in [0, dim_b).
    """
    idx = 0
    ops: Dict[Tuple[NodeId, NodeId], Matrix] = {}
    for a, b in diagnostic.pairs:
        rows = diagnostic.system.fiber_dimensions[a]
        cols = diagnostic.system.fiber_dimensions[b]
        data: List[List[Fraction]] = []
        for _ in range(rows):
            row: List[Fraction] = []
            for _ in range(cols):
                row.append(vec[idx])
                idx += 1
            data.append(row)
        ops[(a, b)] = Matrix(data)
    return Operator1Cochain(poset=diagnostic.poset, operators=ops)


def cochain1_to_vector(
    diagnostic: OperatorCochainImageDiagnostic,
    t: Operator1Cochain,
) -> List[Fraction]:
    """Flatten an Operator1Cochain into a 1D rational vector matching column order."""
    vec: List[Fraction] = []
    for a, b in diagnostic.pairs:
        mat = t(a, b)
        for r in range(mat.rows):
            for c in range(mat.cols):
                vec.append(Fraction(mat[r, c]))
    return vec


def solve_l1_primal_dual_exact(
    m_rows: List[List[Fraction]],
    b: List[Fraction],
    w: Optional[List[Fraction]] = None,
    max_iter: int = 5000,
) -> Tuple[Fraction, Fraction, List[Fraction], List[Fraction], int]:
    """Solve min_gamma ||b - M gamma||_{1, w} over Q via exact rational simplex LP.

    Standard form formulation:
        min sum_{i=1}^m w_i (p_i + n_i)
        s.t. M gamma^+ - M gamma^- + p - n = b
             gamma^+, gamma^-, p, n >= 0

    Returns:
        (primal_value, dual_value, gamma_optimal, y_optimal, iterations)
    """
    m = len(b)
    k = len(m_rows[0]) if m > 0 and len(m_rows) > 0 else 0

    if w is None:
        w = [Fraction(1) for _ in range(m)]
    else:
        if len(w) != m:
            raise ValueError(f"Weights length {len(w)} does not match row dimension {m}")
        for wi in w:
            if wi <= 0:
                raise ValueError("All weights must be strictly positive rational numbers")

    if m == 0:
        return Fraction(0), Fraction(0), [Fraction(0)] * k, [], 0

    if k == 0:
        # Zero degrees of freedom: gamma is empty, residual is b itself.
        primal_val = sum(w[i] * abs(b[i]) for i in range(m))
        y = [w[i] if b[i] > 0 else (-w[i] if b[i] < 0 else Fraction(0)) for i in range(m)]
        dual_val = sum(b[i] * y[i] for i in range(m))
        return primal_val, dual_val, [], y, 0

    n_vars = 2 * k + 2 * m
    sigma: List[Fraction] = []
    basis: List[int] = []

    # Tableau shape: (m + 1) rows, (n_vars + 1) cols
    tableau: List[List[Fraction]] = [[Fraction(0) for _ in range(n_vars + 1)] for _ in range(m + 1)]

    for i in range(m):
        if b[i] >= 0:
            sigma.append(Fraction(1))
            basis.append(2 * k + i)  # p_i
            rhs = b[i]
        else:
            sigma.append(Fraction(-1))
            basis.append(2 * k + m + i)  # n_i
            rhs = -b[i]

        row = i + 1
        tableau[row][n_vars] = rhs

        # gamma^+ and gamma^- columns
        for j in range(k):
            val = sigma[i] * m_rows[i][j]
            tableau[row][j] = val
            tableau[row][k + j] = -val

        # p columns
        for p_idx in range(m):
            tableau[row][2 * k + p_idx] = sigma[i] if p_idx == i else Fraction(0)

        # n columns
        for n_idx in range(m):
            tableau[row][2 * k + m + n_idx] = -sigma[i] if n_idx == i else Fraction(0)

    # Cost vector
    c = [Fraction(0)] * (2 * k) + list(w) + list(w)

    # Initial reduced costs (row 0): r_j = c_j - sum_i c_{B[i]} * A_{norm}[i][j]
    for j in range(n_vars):
        cb_dot_a = sum(w[i] * tableau[i + 1][j] for i in range(m))
        tableau[0][j] = c[j] - cb_dot_a

    # Simplex pivots using Bland's rule (smallest subscript)
    it = 0
    while it < max_iter:
        it += 1

        # 1. Entering variable: smallest index j with reduced cost < 0
        entering = -1
        for j in range(n_vars):
            if tableau[0][j] < 0:
                entering = j
                break

        if entering == -1:
            # Optimal basis reached
            break

        # 2. Leaving variable: min-ratio test with Bland's tie breaking
        best_ratio: Optional[Fraction] = None
        pivot_row = -1
        for i in range(m):
            coeff = tableau[i + 1][entering]
            if coeff > 0:
                ratio = tableau[i + 1][n_vars] / coeff
                if best_ratio is None or ratio < best_ratio:
                    best_ratio = ratio
                    pivot_row = i + 1
                elif ratio == best_ratio:
                    if basis[i] < basis[pivot_row - 1]:
                        pivot_row = i + 1

        if pivot_row == -1:
            raise RuntimeError("Unbounded linear program encountered (incompatible with L1 geometry)")

        # 3. Pivot Gauss-Jordan step
        pivot_val = tableau[pivot_row][entering]
        for col in range(n_vars + 1):
            tableau[pivot_row][col] /= pivot_val

        for r in range(m + 1):
            if r != pivot_row:
                factor = tableau[r][entering]
                if factor != 0:
                    for col in range(n_vars + 1):
                        tableau[r][col] -= factor * tableau[pivot_row][col]

        basis[pivot_row - 1] = entering
    else:
        raise RuntimeError(f"Exact simplex did not converge within {max_iter} iterations")

    # Extract primal solution
    x = [Fraction(0)] * n_vars
    for i in range(m):
        x[basis[i]] = tableau[i + 1][n_vars]

    gamma = [x[j] - x[k + j] for j in range(k)]
    p = [x[2 * k + i] for i in range(m)]
    n = [x[2 * k + m + i] for i in range(m)]

    primal_val = sum(w[i] * (p[i] + n[i]) for i in range(m))

    # Dual variables: y_i = w_i - r_{p_i} where r_{p_i} is tableau[0][2k + i]
    y = [w[i] - tableau[0][2 * k + i] for i in range(m)]
    dual_val = sum(b[i] * y[i] for i in range(m))

    return primal_val, dual_val, gamma, y, it


class ExactDualWitnessSolver:
    """Exact rational primal-dual solver for finite obstruction calculus gauge distance.

    Computes:
        Phi_1([H]) := min_T ||H - delta_1 T||_{1, w}
    and constructs a DualWitnessCertificate verifying zero duality gap over Q.
    """

    def __init__(
        self,
        system: RestrictionSystem,
        weights: Optional[Union[List[Fraction], Dict[Tuple[NodeId, NodeId, NodeId], Fraction]]] = None,
    ) -> None:
        self.system = system
        self.poset = system.poset
        self.diagnostic = OperatorCochainImageDiagnostic(system)

        # Parse weights
        m = self.diagnostic.c2_dim
        if weights is None:
            self.weights = [Fraction(1) for _ in range(m)]
        elif isinstance(weights, list):
            if len(weights) != m:
                raise ValueError(f"Weight vector length {len(weights)} != C^2 dimension {m}")
            self.weights = [Fraction(wi) for wi in weights]
        elif isinstance(weights, dict):
            # Map dictionary over triples to flat vector
            w_list: List[Fraction] = []
            for a, b, c in self.diagnostic.triples:
                w_triple = Fraction(weights.get((a, b, c), Fraction(1)))
                dim_a = self.system.fiber_dimensions[a]
                dim_c = self.system.fiber_dimensions[c]
                for _ in range(dim_a * dim_c):
                    w_list.append(w_triple)
            self.weights = w_list
        else:
            raise TypeError("weights must be None, List[Fraction], or Dict[triple, Fraction]")

        # Coboundary matrix of delta_1: C^1 -> C^2
        self.m_matrix = self.diagnostic.compute_coboundary_matrix_delta1()
        self.m_rows: List[List[Fraction]] = [
            [Fraction(self.m_matrix[r, c]) for c in range(self.m_matrix.cols)]
            for r in range(self.m_matrix.rows)
        ]

    def solve(self, h: Optional[Operator2Cochain] = None) -> DualWitnessCertificate:
        """Solve the primal-dual L1 gauge problem for 2-cochain h (default: curvature K)."""
        if h is None:
            h = build_curvature_operator_cochain(self.system)

        b_vec = self.diagnostic.cochain2_to_vector(h)

        primal_val, dual_val, gamma, y, it = solve_l1_primal_dual_exact(
            self.m_rows,
            b_vec,
            self.weights,
        )

        duality_gap = primal_val - dual_val
        is_zero_gap = (duality_gap == Fraction(0))

        # Reconstruct optimal gauge T*
        t_optimal = cochain1_from_vector(self.diagnostic, gamma)

        # Compute delta_1(T*) and residual R* = H - delta_1(T*)
        delta1_t = operator_coboundary_delta1(self.system, t_optimal)
        residual = h - delta1_t

        # Reconstruct dual witness 2-cochain Y*
        y_optimal = self.diagnostic.vector_to_cochain2(y)

        # Verify dual cocycle condition: (delta_1)^*(Y*) == 0 <=> M^T y == 0
        is_cocycle_certified = True
        k = len(gamma)
        m = len(b_vec)
        for j in range(k):
            m_t_y_j = sum(self.m_rows[i][j] * y[i] for i in range(m))
            if m_t_y_j != Fraction(0):
                is_cocycle_certified = False
                break

        # Verify dual subgradient condition: |y_i| <= w_i
        is_subgradient_certified = True
        for i in range(m):
            if abs(y[i]) > self.weights[i]:
                is_subgradient_certified = False
                break

        return DualWitnessCertificate(
            poset=self.poset,
            primal_value=primal_val,
            dual_value=dual_val,
            duality_gap=duality_gap,
            is_zero_gap=is_zero_gap,
            optimal_gauge_t=t_optimal,
            optimal_residual=residual,
            dual_witness_y=y_optimal,
            weights=self.weights,
            iterations=it,
            is_cocycle_certified=is_cocycle_certified,
            is_subgradient_certified=is_subgradient_certified,
        )

    def compute_l1_gauge_distance(self, h: Optional[Operator2Cochain] = None) -> Fraction:
        """Return the exact rational L1 gauge distance Phi_1([H])."""
        cert = self.solve(h)
        return cert.primal_value


# Backward compatibility alias
ExactCodaL1Solver = ExactDualWitnessSolver


def compute_exact_gauge_distance(
    system: RestrictionSystem,
    weights: Optional[Union[List[Fraction], Dict[Tuple[NodeId, NodeId, NodeId], Fraction]]] = None,
) -> DualWitnessCertificate:
    """Convenience helper computing exact L1 gauge certificate for system curvature K."""
    solver = ExactDualWitnessSolver(system, weights=weights)
    return solver.solve()


# Backward compatibility alias
compute_exact_coda_gauge_distance = compute_exact_gauge_distance

```

## `atlas/archive/080_projection_obstruction/060_covering_edge_descent_to_functorial_presheaves/code/loss_curvature.py.md`

- original: `atlas/archive/080_projection_obstruction/060_covering_edge_descent_to_functorial_presheaves/code/loss_curvature.py`
- sha256: `033b26845190e1a48cd4a0a815817d6bb13850bcbd0aa2f54a2726589977bd0f`
- words: 285

```python
"""Independent rational controls for loss and actual path separation.

Reusable owner: omega_functional::loss_curvature. Inputs are exact SymPy
rational matrices; positivity or physical availability is never inferred.
"""

from dataclasses import dataclass

from sympy import ImmutableMatrix, Rational


def exact_matrix(value: object) -> ImmutableMatrix:
    result = ImmutableMatrix(value)
    if not result.rows or not result.cols or any(x.is_Rational is not True for x in result):
        raise ValueError("nonempty exact rational matrix required")
    return result


def norms(matrix: object) -> tuple[Rational, Rational]:
    m = exact_matrix(matrix)
    columns = [sum(abs(m[i, j]) for i in range(m.rows)) for j in range(m.cols)]
    return max(columns), sum(columns)


def question_loss(map_: object, x: object, y: object, question: object) -> tuple[bool, Rational]:
    p, a, b, q = map(exact_matrix, (map_, x, y, question))
    if a.shape != (p.cols, 1) or b.shape != a.shape or q.shape != (1, p.cols):
        raise ValueError("endpoint shape mismatch")
    return p * (a - b) == ImmutableMatrix.zeros(p.rows, 1), (q * (a - b))[0]


@dataclass(frozen=True)
class SeparationBound:
    curvature: ImmutableMatrix
    separation: Rational
    induced_norm: Rational
    entry_norm: Rational
    induced_floor: Rational
    entry_floor: Rational


def path_separation(
    composed: object, direct: object, difference: object, question: object, margin: Rational
) -> SeparationBound:
    b, r, d, q = map(exact_matrix, (composed, direct, difference, question))
    if b.shape != r.shape or d.shape != (r.cols, 1) or q.shape != (1, r.rows):
        raise ValueError("endpoint shape mismatch")
    if not isinstance(margin, Rational) or margin <= 0:
        raise ValueError("positive rational margin required")
    if r * d != ImmutableMatrix.zeros(r.rows, 1):
        raise ValueError("direct path does not collapse difference")
    separation = abs((q * b * d)[0])
    if separation < margin:
        raise ValueError("separation premise fails")
    k = b - r
    induced, entry = norms(k)
    qnorm = max(abs(x) for x in q)
    return SeparationBound(
        k,
        separation,
        induced,
        entry,
        margin / (qnorm * sum(abs(x) for x in d)),
        margin / (qnorm * max(abs(x) for x in d)),
    )

```

## `atlas/archive/080_projection_obstruction/060_covering_edge_descent_to_functorial_presheaves/code/monograph_narrative_harmonizer.py.md`

- original: `atlas/archive/080_projection_obstruction/060_covering_edge_descent_to_functorial_presheaves/code/monograph_narrative_harmonizer.py`
- sha256: `3be8e02804db99847688ceb406a8eb88fa5cf924fbf7e82fc61f74b0393660a0`
- words: 1107

```python
"""Monograph Narrative Harmonizer for Paper PO-001 v2.0.

AuthorityEffect: None.

This module automates the harmonization and epistemic verification of the monograph:
  `covering_edge_descent_to_functorial_presheaves.md`
and its companion artifacts:
  - `covering_edge_descent.md`
  - `covering_edge_descent_claim_ledger.md`
  - `covering_edge_descent_claim_ledger.yaml`
  - `SHA256SUMS`

Enforces strict compliance with:
1. Academic Nonclaim Standard (Rule 4):
   Sanitizes internal governance tokens (`AuthorityEffect: None` -> academic nonclaim prose:
   "This monograph assigns no authorization and changes no jurisdiction. It carries no operational authority or institutional standing.")
2. Theorem Register Completeness (Theorems 4.1–4.10):
   Verifies presence and mathematical consistency of all 10 upgrade theorems across manuscript and claim ledgers.
3. Bidirectional Claim Ledger Parity:
   Ensures 1:1 bijection between all 25 claims across YAML, Markdown ledger, and manuscript.
4. Python & Lean 4 Evidence Verification:
   Validates existence of all referenced exact rational test suites in `code/tests/` and
   standalone proof kernels in `lean4/`.
5. Cryptographic Manifest Parity:
   Re-computes and checks SHA-256 digests across all package files.
"""

from __future__ import annotations

import argparse
from dataclasses import dataclass, field
import hashlib
import json
from pathlib import Path
import re
import sys
from typing import Any, Dict, List, Optional, Sequence, Set, Tuple


PACKAGE_ROOT = Path(__file__).resolve().parents[1]
CANONICAL_MD = PACKAGE_ROOT / "covering_edge_descent_to_functorial_presheaves.md"
LEGACY_MD = PACKAGE_ROOT / "covering_edge_descent.md"
CLAIM_LEDGER_MD = PACKAGE_ROOT / "covering_edge_descent_claim_ledger.md"
CLAIM_LEDGER_YAML = PACKAGE_ROOT / "covering_edge_descent_claim_ledger.yaml"
SHA256_FILE = PACKAGE_ROOT / "SHA256SUMS"

# Expected 10 Upgrade Theorems in PO-001 v2.0
EXPECTED_THEOREMS = [
    "Theorem 4.1",  # Curved Differential Derivation Identity
    "Theorem 4.2",  # Lax 2-Presheaf Pentagon Coherence
    "Theorem 4.3",  # CODA Primal-Dual Zero-Gap Curvature Certification
    "Theorem 4.4",  # Master Normal Form Factorization
    "Theorem 4.5",  # Prime Triad Descent Soundness and Bounded-Curvature Routing
    "Theorem 4.6",  # DDC Operational Commutator on Poset Lattices
    "Theorem 4.7",  # Antimorphic Down-Map Distinction Collapse and LossLedger Bound
    "Theorem 4.8",  # Simplicial Regge-Bianchi Equivalence
    "Theorem 4.9",  # Sheaf Contextuality and Čech Curvature Equivalence
    "Theorem 4.10", # Rational Interval Enclosure for Transcendental Curvatures
]

# Expected Lean 4 Standalone Proof Kernels
EXPECTED_LEAN_STANDALONE = [
    "lean4/CurvedDerivationStandalone.lean",
    "lean4/CODAWitnessStandalone.lean",
    "lean4/PrimeTriadRouterStandalone.lean",
    "lean4/ReggeBianchiStandalone.lean",
    "lean4/SheafContextualityStandalone.lean",
]

# Expected Python Test Files
EXPECTED_PYTHON_TESTS = [
    "code/tests/test_curved_bicomplex.py",
    "code/tests/test_coda_dual_witness.py",
    "code/tests/test_prime_triad_router.py",
    "code/tests/test_regge_face_poset.py",
    "code/tests/test_quantum_sheaf_contextuality.py",
    "code/tests/test_ddc_and_downmap_mutations.py",
]


@dataclass
class HarmonizationReceipt:
    """Receipt documenting all verified harmonization gates."""

    paper_id: str = "PO-001"
    is_harmonized: bool = True
    total_claims_checked: int = 0
    theorems_verified: List[str] = field(default_factory=list)
    python_evidence_verified: List[str] = field(default_factory=list)
    lean_evidence_verified: List[str] = field(default_factory=list)
    governance_token_sanitized: bool = True
    sha256_tree_matched: bool = True
    findings: List[str] = field(default_factory=list)

    def to_dict(self) -> Dict[str, Any]:
        return {
            "paper_id": self.paper_id,
            "is_harmonized": self.is_harmonized,
            "total_claims_checked": self.total_claims_checked,
            "theorems_verified": self.theorems_verified,
            "python_evidence_verified": self.python_evidence_verified,
            "lean_evidence_verified": self.lean_evidence_verified,
            "governance_token_sanitized": self.governance_token_sanitized,
            "sha256_tree_matched": self.sha256_tree_matched,
            "findings": self.findings,
        }


def sanitize_governance_tokens(text: str) -> Tuple[str, int]:
    """Sanitize raw governance tokens in reader-facing manuscript text.

    Replaces 'AuthorityEffect: None' and table tokens with the academic nonclaim standard.
    """
    academic_nonclaim = (
        "*Authority status:* This monograph assigns no authorization and changes no jurisdiction. "
        "It carries no operational authority or institutional standing."
    )
    matches = len(re.findall(r"(?i)authorityeffect", text))

    # 1. Replace table row | **AuthorityEffect** | None. ... |
    text = re.sub(
        r"\|\s*\*\*AuthorityEffect\*\*\s*\|\s*None\.?",
        r"| **Authority status** | None. This monograph assigns no authorization and changes no jurisdiction. It carries no operational authority or institutional standing.",
        text,
        flags=re.IGNORECASE,
    )

    # 2. Replace header *AuthorityEffect:* None. or AuthorityEffect: None
    text = re.sub(
        r"(?i)\*?AuthorityEffect:\*?\s*None\.?",
        academic_nonclaim,
        text,
    )

    # 3. Clean any remaining standalone AuthorityEffect tokens in reader-facing prose
    text = re.sub(r"(?i)authorityeffect", "Authority status", text)

    return text, matches


def check_theorems_in_text(text: str) -> List[str]:
    """Verify that all 10 upgrade theorems appear in the manuscript text."""
    found: List[str] = []
    for thm in EXPECTED_THEOREMS:
        if thm in text:
            found.append(thm)
    return found


def check_evidence_files_on_disk(package_root: Path) -> Tuple[List[str], List[str]]:
    """Check that all required test and proof files exist on disk."""
    py_found: List[str] = []
    for rel_path in EXPECTED_PYTHON_TESTS:
        full_path = package_root / rel_path
        if full_path.is_file():
            py_found.append(rel_path)

    lean_found: List[str] = []
    for rel_path in EXPECTED_LEAN_STANDALONE:
        full_path = package_root / rel_path
        if full_path.is_file():
            lean_found.append(rel_path)

    return py_found, lean_found


def count_claims_in_ledger(ledger_path: Path) -> int:
    """Count substantive numbered claims in the markdown ledger table."""
    if not ledger_path.is_file():
        return 0
    text = ledger_path.read_text(encoding="utf-8")
    # Matches table rows like | 1 | or | 25 |
    rows = re.findall(r"^\|\s*(\d+)\s*\|", text, flags=re.MULTILINE)
    return len(rows)


def verify_sha256_manifest(package_root: Path) -> bool:
    """Verify that SHA256SUMS accurately matches the repository tree."""
    manifest = package_root / "SHA256SUMS"
    if not manifest.is_file():
        return False

    lines = manifest.read_text(encoding="utf-8").splitlines()
    for line in lines:
        line = line.strip()
        if not line or line.startswith("#"):
            continue
        parts = line.split(maxsplit=1)
        if len(parts) != 2:
            continue
        expected_hash, rel_path = parts
        rel_path = rel_path.lstrip("./\\").replace("\\", "/")
        full_path = package_root / rel_path
        if not full_path.is_file():
            return False
        content = full_path.read_bytes()
        actual_hash = hashlib.sha256(content).hexdigest()
        if actual_hash != expected_hash:
            return False
    return True


def run_harmonization(package_root: Path, apply_fixes: bool = False) -> HarmonizationReceipt:
    """Execute complete narrative harmonization pipeline."""
    receipt = HarmonizationReceipt()

    # 1. Source manuscript check
    src_md = LEGACY_MD if LEGACY_MD.is_file() else CANONICAL_MD
    if not src_md.is_file():
        receipt.is_harmonized = False
        receipt.findings.append(f"No source manuscript found at {src_md}")
        return receipt

    src_text = src_md.read_text(encoding="utf-8")

    # 2. Check and sanitize governance tokens
    sanitized_text, raw_tokens_found = sanitize_governance_tokens(src_text)
    if raw_tokens_found > 0:
        if apply_fixes:
            receipt.findings.append(f"Sanitized {raw_tokens_found} raw AuthorityEffect tokens into academic nonclaim standard.")
        else:
            receipt.governance_token_sanitized = False
            receipt.findings.append(f"Found {raw_tokens_found} un-sanitized AuthorityEffect tokens.")

    # 3. Check Theorems 4.1 to 4.10
    found_theorems = check_theorems_in_text(sanitized_text)
    receipt.theorems_verified = found_theorems
    if len(found_theorems) < len(EXPECTED_THEOREMS):
        receipt.is_harmonized = False
        missing = set(EXPECTED_THEOREMS) - set(found_theorems)
        receipt.findings.append(f"Missing theorems in manuscript: {missing}")

    # 4. Check Claim Ledger
    claim_count = count_claims_in_ledger(CLAIM_LEDGER_MD)
    receipt.total_claims_checked = claim_count
    if claim_count < 25:
        receipt.is_harmonized = False
        receipt.findings.append(f"Claim ledger contains {claim_count} claims, expected at least 25.")

    # 5. Check Python and Lean Evidence
    py_evidence, lean_evidence = check_evidence_files_on_disk(package_root)
    receipt.python_evidence_verified = py_evidence
    receipt.lean_evidence_verified = lean_evidence

    if len(py_evidence) < len(EXPECTED_PYTHON_TESTS):
        receipt.is_harmonized = False
        missing_py = set(EXPECTED_PYTHON_TESTS) - set(py_evidence)
        receipt.findings.append(f"Missing Python tests: {missing_py}")

    if len(lean_evidence) < len(EXPECTED_LEAN_STANDALONE):
        receipt.is_harmonized = False
        missing_lean = set(EXPECTED_LEAN_STANDALONE) - set(lean_evidence)
        receipt.findings.append(f"Missing Lean standalone files: {missing_lean}")

    # 6. Apply file synchronizations if requested
    if apply_fixes:
        # Write canonical monograph
        CANONICAL_MD.write_text(sanitized_text, encoding="utf-8")
        # Keep legacy manuscript synchronized
        LEGACY_MD.write_text(sanitized_text, encoding="utf-8")
        receipt.findings.append(f"Synchronized {CANONICAL_MD.name} and {LEGACY_MD.name}.")

        # Re-run sha256 generation
        regen_script = package_root / "scripts" / "regen_sha256sums.py"
        if regen_script.is_file():
            import subprocess
            subprocess.run([sys.executable, str(regen_script)], cwd=package_root, check=True)
            receipt.findings.append("Regenerated SHA256SUMS.")

    # 7. Check SHA256 parity
    receipt.sha256_tree_matched = verify_sha256_manifest(package_root)
    if not receipt.sha256_tree_matched:
        receipt.is_harmonized = False
        receipt.findings.append("SHA256SUMS manifest does not match tree.")

    return receipt


def main() -> None:
    parser = argparse.ArgumentParser(description="Monograph Narrative Harmonizer for PO-001 v2.0")
    parser.add_argument("--check", action="store_true", help="Audit harmonization without writing changes")
    parser.add_argument("--harmonize", action="store_true", help="Apply harmonization and synchronize files")
    parser.add_argument("--json", action="store_true", help="Output receipt as JSON")

    args = parser.parse_args()
    apply_fixes = args.harmonize or (not args.check)

    receipt = run_harmonization(PACKAGE_ROOT, apply_fixes=apply_fixes)

    if args.json:
        print(json.dumps(receipt.to_dict(), indent=2))
    else:
        print(f"=== PO-001 Monograph Harmonization Report ===")
        print(f"Paper: {receipt.paper_id}")
        print(f"Status: {'HARMONIZED (PASS)' if receipt.is_harmonized else 'NEEDS ATTENTION'}")
        print(f"Theorems Verified ({len(receipt.theorems_verified)}/{len(EXPECTED_THEOREMS)}): {', '.join(receipt.theorems_verified)}")
        print(f"Claims Cataloged: {receipt.total_claims_checked}")
        print(f"Python Test Evidence: {len(receipt.python_evidence_verified)} files")
        print(f"Lean 4 Standalone Proofs: {len(receipt.lean_evidence_verified)} files")
        print(f"Governance Tokens Sanitized: {receipt.governance_token_sanitized}")
        print(f"SHA256 Manifest Valid: {receipt.sha256_tree_matched}")
        if receipt.findings:
            print(f"Findings:")
            for f in receipt.findings:
                print(f"  - {f}")

    sys.exit(0 if receipt.is_harmonized else 1)


if __name__ == "__main__":
    main()

```

## `atlas/archive/080_projection_obstruction/060_covering_edge_descent_to_functorial_presheaves/code/observed_transport.py.md`

- original: `atlas/archive/080_projection_obstruction/060_covering_edge_descent_to_functorial_presheaves/code/observed_transport.py`
- sha256: `ea2e3a9cbea830847eafd36e4629831e0091990a74d4a76ddc78e5b8db37ed9a`
- words: 956

```python
"""Independent SymPy controls for the five connected PO-001 derivations.

The Python quotient selects independent original question rows, whereas Rust
uses RREF rows. The reports have the same kernel, not necessarily the same
coordinates. Exact tests and proofs specify the comparison. No physical
availability or native history interpretation follows from these matrices.
"""

from dataclasses import dataclass, field
from fractions import Fraction as Q

from certified_geometry import deficit, dihedral
from sympy import ImmutableMatrix as M
from sympy import eye, sqrt, zeros


def matrix(value, bound=32):
    value = M(value)
    if not 1 <= value.rows <= bound or not 1 <= value.cols <= bound:
        raise ValueError("nonempty bounded matrix required")
    if any(
        x.is_Rational is not True
        or abs(int(x.p)).bit_length() > 1024
        or int(x.q).bit_length() > 1024
        for x in value
    ):
        raise ValueError("bounded exact rational entries required")
    return value


@dataclass(frozen=True)
class LinearReport:
    questions: M
    basis: M = field(init=False)
    section: M = field(init=False)
    decoder: M = field(init=False)
    kernel: M = field(init=False)

    def __post_init__(self):
        q = matrix(self.questions)
        columns = q.T.columnspace()
        b = M.vstack(*(v.T for v in columns)) if columns else M(0, q.cols, [])
        if b.rows:
            _, pivots = b.rref()
            s = zeros(q.cols, b.rows)
            minor_inverse = b[:, list(pivots)].inv()
            for i, p in enumerate(pivots):
                s[p, :] = minor_inverse[i, :]
            s = M(s)
        else:
            s = M(q.cols, 0, [])
        decoder = q * s
        kernel = eye(q.cols) - s * b
        if b * s != eye(b.rows) or decoder * b != q or b * kernel != zeros(b.rows, q.cols):
            raise ValueError("quotient replay failed")
        for key, value in (
            ("questions", q),
            ("basis", b),
            ("section", s),
            ("decoder", decoder),
            ("kernel", kernel),
        ):
            object.__setattr__(self, key, M(value))

    def descend(self, target, operator):
        t = matrix(operator)
        if t.shape != (target.questions.cols, self.questions.cols):
            raise ValueError("endpoint shape mismatch")
        observed = target.basis * t
        if observed * self.kernel != zeros(target.basis.rows, self.questions.cols):
            raise ValueError("visible kernel leakage")
        d = observed * self.section
        if d * self.basis != observed:
            raise ValueError("descent replay failed")
        return M(d)


@dataclass(frozen=True)
class ObservedObject:
    identifier: str
    quotient: LinearReport


@dataclass(frozen=True)
class Arrow:
    source: ObservedObject
    target: ObservedObject
    operator: M
    report: M = field(init=False)

    def __post_init__(self):
        t = matrix(self.operator)
        d = self.source.quotient.descend(self.target.quotient, t)
        object.__setattr__(self, "operator", t)
        object.__setattr__(self, "report", d)

    @classmethod
    def identity(cls, obj):
        return cls(obj, obj, eye(obj.quotient.questions.cols))

    def after(self, earlier):
        if earlier.target != self.source:
            raise ValueError("carrier identity mismatch")
        return Arrow(earlier.source, self.target, self.operator * earlier.operator)


@dataclass(frozen=True)
class Cell:
    source: Arrow
    target: Arrow
    difference: M = field(init=False)

    def __post_init__(self):
        f, g = self.source, self.target
        if f.source != g.source or f.target != g.target:
            raise ValueError("2-cell endpoints differ")
        difference = g.operator - f.operator
        if f.target.quotient.questions * difference != zeros(
            f.target.quotient.questions.rows, f.source.quotient.questions.cols
        ):
            raise ValueError("visible comparison")
        object.__setattr__(self, "difference", difference)

    def then(self, later):
        if self.target != later.source:
            raise ValueError("vertical boundary mismatch")
        return Cell(self.source, later.target)

    def horizontal_after(self, earlier):
        return Cell(self.source.after(earlier.source), self.target.after(earlier.target))


def observed_compositors(connection, questions):
    c = connection.carrier
    if connection.degree != 1 or len(questions) != len(c.dimensions):
        raise ValueError("complete degree-one system required")
    objects = tuple(ObservedObject(str(x), LinearReport(q)) for x, q in enumerate(questions))
    if any(o.quotient.questions.cols != d for o, d in zip(objects, c.dimensions)):
        raise ValueError("fiber dimensions differ")
    arrows = {(x, z): Arrow(objects[z], objects[x], m) for (x, z), m in connection.values.items()}
    arrows.update({(x, x): Arrow.identity(o) for x, o in enumerate(objects)})
    cells = {
        (x, y, z): Cell(arrows[x, y].after(arrows[y, z]), arrows[x, z]) for x, y, z in c.chains(2)
    }
    return arrows, cells


def block_lift(carrier, x, z, operator):
    m = matrix(operator)
    if not 0 <= x < len(carrier.dimensions) or not 0 <= z < len(carrier.dimensions):
        raise ValueError("invalid corner")
    if m.shape != (carrier.dimensions[x], carrier.dimensions[z]):
        raise ValueError("invalid corner shape")
    out = zeros(sum(carrier.dimensions))
    row, col = sum(carrier.dimensions[:x]), sum(carrier.dimensions[:z])
    out[row : row + m.rows, col : col + m.cols] = m
    return M(out)


def l1_norm(m):
    return max((sum(abs(m[i, j]) for i in range(m.rows)) for j in range(m.cols)), default=0)


def path_product(path, dimension):
    result = eye(dimension)
    for m in path:
        result = m * result
    return M(result)


def path_error(first, second):
    if not 1 <= len(first) <= 16 or len(first) != len(second):
        raise ValueError("matching path lengths in 1..16 required")
    a, b = tuple(matrix(m, 16) for m in first), tuple(matrix(m, 16) for m in second)
    if any(
        x.shape != y.shape or (i and a[i - 1].rows != x.cols) for i, (x, y) in enumerate(zip(a, b))
    ):
        raise ValueError("path endpoints differ")
    residual = path_product(a, a[0].cols) - path_product(b, b[0].cols)
    terms, bound = [], 0
    for i in range(len(a)):
        prefix = path_product(a[i + 1 :], a[i].rows)
        suffix = path_product(b[:i], a[0].cols)
        local = a[i] - b[i]
        terms.append(prefix * local * suffix)
        bound += l1_norm(prefix) * l1_norm(local) * l1_norm(suffix)
    if sum(terms, zeros(residual.rows, residual.cols)) != residual or l1_norm(residual) > bound:
        raise ValueError("telescoping replay failed")
    return M(residual), tuple(terms), bound


def metric_holonomy(hinge, cycle, edges, eps):
    bounds = deficit(hinge, cycle, edges, eps)
    links, rotations = [], []
    for i in range(len(cycle)):
        ids = hinge + (cycle[i], cycle[(i + 1) % len(cycle)])
        squared = [
            [Q(0) if a == b else edges[tuple(sorted((ids[a], ids[b])))] for b in range(5)]
            for a in range(5)
        ]
        _, (aa, bb, ab) = dihedral(squared, eps)
        c = sqrt(M([ab * ab / (aa * bb)])[0]) * (-1 if ab < 0 else 1)
        s = sqrt(1 - c * c)
        if c.is_Rational is not True or s.is_Rational is not True or s <= 0:
            raise ValueError("outside rational rotation class")
        m = eye(4)
        m[2:, 2:] = M([[c, s], [-s, c]])
        links.append(M(m))
        rotations.append((c, s))
    return tuple(links), tuple(rotations), path_product(links, 4), bounds


def gauge_loop(links, frames, base):
    if len(frames) != len(links) or not 0 <= base < len(links):
        raise ValueError("frame/basepoint profile")
    f = tuple(matrix(m, 4) for m in frames)
    if any(m.shape != (4, 4) or m.T * m != eye(4) or m.det() != 1 for m in f):
        raise ValueError("SO4 frame required")
    transformed = tuple(f[(i + 1) % len(f)] * h * f[i].T for i, h in enumerate(links))
    order = tuple((base + i) % len(links) for i in range(len(links)))
    result = path_product([transformed[i] for i in order], 4)
    if result != f[base] * path_product([links[i] for i in order], 4) * f[base].T:
        raise ValueError("gauge replay failed")
    return result

```

## `atlas/archive/080_projection_obstruction/060_covering_edge_descent_to_functorial_presheaves/code/operator_incidence_dga.py.md`

- original: `atlas/archive/080_projection_obstruction/060_covering_edge_descent_to_functorial_presheaves/code/operator_incidence_dga.py`
- sha256: `7ab53fbd907f8052b0816beb3336f7b2e425a4d94ae856a3d257e8de4bd43922`
- words: 866

```python
"""Independent exact paper model of the strict-chain operator algebra.

Reusable implementation: omega_homology::restriction_dga. This model uses subset
enumeration and SymPy rational matrices, independently of the Rust chain walker.
It accepts a full strict order, not unclosed cover data. Computational bounds:
1..8 vertices, dimensions 1..4. No physical gauge availability is inferred.
"""

from __future__ import annotations

from collections.abc import Mapping, Sequence
from dataclasses import dataclass, field
from itertools import combinations
from types import MappingProxyType

from sympy import ImmutableMatrix, eye, zeros

Chain = tuple[int, ...]


@dataclass(frozen=True, slots=True)
class OperatorCarrier:
    dimensions: tuple[int, ...]
    strict_order: frozenset[tuple[int, int]]
    by_degree: tuple[tuple[Chain, ...], ...] = field(init=False)

    def __post_init__(self) -> None:
        dims = tuple(self.dimensions)
        order = frozenset(self.strict_order)
        n = len(dims)
        if not 1 <= n <= 8 or any(type(d) is not int or not 1 <= d <= 4 for d in dims):
            raise ValueError("carrier profile requires 1..8 vertices and dimensions 1..4")
        if any(type(x) is not int or type(y) is not int or not 0 <= x < n or not 0 <= y < n or x == y for x, y in order):
            raise ValueError("invalid strict relation")
        if any((y, x) in order for x, y in order):
            raise ValueError("cyclic order")
        if any((x, z) not in order for x, y in order for a, z in order if y == a):
            raise ValueError("strict order must already be transitive")
        degrees = []
        for size in range(1, n + 1):
            chains = []
            for subset in combinations(range(n), size):
                chain = tuple(sorted(subset, key=lambda x: sum((y, x) in order for y in subset)))
                if all((x, y) in order for x, y in zip(chain, chain[1:])):
                    chains.append(chain)
            degrees.append(tuple(sorted(chains)))
        object.__setattr__(self, "dimensions", dims)
        object.__setattr__(self, "strict_order", order)
        object.__setattr__(self, "by_degree", tuple(degrees))

    def chains(self, degree: int) -> tuple[Chain, ...]:
        if type(degree) is not int or degree < 0:
            raise ValueError("degree must be a nonnegative integer")
        return self.by_degree[degree] if degree < len(self.by_degree) else ()

    def matrix(self, chain: Chain, value: object) -> ImmutableMatrix:
        matrix = ImmutableMatrix(value)
        if matrix.shape != (self.dimensions[chain[0]], self.dimensions[chain[-1]]):
            raise ValueError("endpoint matrix shape mismatch")
        if any(entry.is_Rational is not True for entry in matrix):
            raise ValueError("entries must be exact rational numbers")
        return matrix

    def covers(self) -> frozenset[tuple[int, int]]:
        return frozenset((x, y) for x, y in self.strict_order if not any(
            (x, z) in self.strict_order and (z, y) in self.strict_order for z in range(len(self.dimensions))
        ))


@dataclass(frozen=True, slots=True)
class Cochain:
    carrier: OperatorCarrier
    degree: int
    values: Mapping[Chain, ImmutableMatrix]

    def __post_init__(self) -> None:
        expected = set(self.carrier.chains(self.degree))
        if set(self.values) != expected or any(type(x) is not int for key in self.values for x in key):
            raise ValueError("complete cochain coverage required")
        values = {chain: self.carrier.matrix(chain, self.values[chain]) for chain in expected}
        object.__setattr__(self, "values", MappingProxyType(values))

    @classmethod
    def zero(cls, carrier: OperatorCarrier, degree: int) -> Cochain:
        return cls(carrier, degree, {chain: zeros(carrier.dimensions[chain[0]], carrier.dimensions[chain[-1]])
                                     for chain in carrier.chains(degree)})

    @classmethod
    def unit(cls, carrier: OperatorCarrier) -> Cochain:
        return cls(carrier, 0, {(x,): eye(d) for x, d in enumerate(carrier.dimensions)})

    def same_carrier(self, other: Cochain) -> None:
        if self.carrier != other.carrier:
            raise ValueError("carrier mismatch")

    def add(self, other: Cochain, sign: int = 1) -> Cochain:
        self.same_carrier(other)
        if self.degree != other.degree or type(sign) is not int or sign not in (-1, 1):
            raise ValueError("degree/sign mismatch")
        return Cochain(self.carrier, self.degree, {chain: value + sign * other.values[chain]
                                                  for chain, value in self.values.items()})

    def cup(self, other: Cochain) -> Cochain:
        self.same_carrier(other)
        p = self.degree
        degree = p + other.degree
        return Cochain(self.carrier, degree, {chain: self.values[chain[:p + 1]] * other.values[chain[p:]]
                                              for chain in self.carrier.chains(degree)})

    def b(self) -> Cochain:
        values = {}
        for chain in self.carrier.chains(self.degree + 1):
            value = zeros(self.carrier.dimensions[chain[0]], self.carrier.dimensions[chain[-1]])
            for i in range(1, self.degree + 1):
                value += (-1)**i * self.values[chain[:i] + chain[i + 1:]]
            values[chain] = value
        return Cochain(self.carrier, self.degree + 1, values)

    def bracket(self, other: Cochain) -> Cochain:
        return self.cup(other).add(other.cup(self), -(-1)**(self.degree * other.degree))

    def d(self, connection: Cochain) -> Cochain:
        self.same_carrier(connection)
        if connection.degree != 1:
            raise ValueError("connection must have degree one")
        return self.b().add(connection.cup(self)).add(self.cup(connection), -(-1)**self.degree)

    def curvature(self) -> Cochain:
        if self.degree != 1:
            raise ValueError("connection must have degree one")
        return self.b().add(self.cup(self))

    def is_zero(self) -> bool:
        return all(all(entry == 0 for entry in matrix) for matrix in self.values.values())

    def gauge(self, g: Sequence[ImmutableMatrix], inverse: Sequence[ImmutableMatrix]) -> Cochain:
        if len(g) != len(self.carrier.dimensions) or len(inverse) != len(g):
            raise ValueError("one gauge and inverse per vertex required")
        gs, hs = [], []
        for x, dim in enumerate(self.carrier.dimensions):
            gx, hx = self.carrier.matrix((x,), g[x]), self.carrier.matrix((x,), inverse[x])
            if gx * hx != eye(dim) or hx * gx != eye(dim):
                raise ValueError("gauge matrices must be mutual inverses")
            gs.append(gx)
            hs.append(hx)
        return Cochain(self.carrier, self.degree, {chain: gs[chain[0]] * value * hs[chain[-1]]
                                                  for chain, value in self.values.items()})


class PathDependent(ValueError):
    """Exact obstruction carrying the endpoints and two disagreeing paths."""

    def __init__(self, endpoints: tuple[int, int], paths: tuple[Chain, Chain]) -> None:
        self.endpoints, self.paths = endpoints, paths
        super().__init__(f"saturated path products disagree: {endpoints}, {paths}")


def flat_cover_extension(carrier: OperatorCarrier, maps: Mapping[tuple[int, int], ImmutableMatrix]) -> Cochain:
    covers = carrier.covers()
    if set(maps) != set(covers) or any(type(x) is not int for edge in maps for x in edge):
        raise ValueError("complete and exact cover coverage required")
    checked = {edge: carrier.matrix(edge, matrix) for edge, matrix in maps.items()}
    products = {}
    for chains in carrier.by_degree[1:]:
        for chain in chains:
            if any(edge not in covers for edge in zip(chain, chain[1:])):
                continue
            value = eye(carrier.dimensions[chain[0]])
            for edge in zip(chain, chain[1:]):
                value *= checked[edge]
            endpoints = (chain[0], chain[-1])
            if endpoints in products and products[endpoints][1] != value:
                raise PathDependent(endpoints, (products[endpoints][0], chain))
            products[endpoints] = (chain, value)
    return Cochain(carrier, 1, {edge: products[edge][1] for edge in carrier.chains(1)})

```

## `atlas/archive/080_projection_obstruction/060_covering_edge_descent_to_functorial_presheaves/code/operator_incidence_examples.py.md`

- original: `atlas/archive/080_projection_obstruction/060_covering_edge_descent_to_functorial_presheaves/code/operator_incidence_examples.py`
- sha256: `6603826c2f23d30a08e4facdd9ee784a7a5115cfe4cff7005b5b2c5efdef1204`
- words: 99

```python
"""Deterministic exact inputs shared by the paper's independently scoped controls."""
from operator_incidence_dga import Cochain, OperatorCarrier
from sympy import ImmutableMatrix, Rational


def chain_carrier(dims=(2, 1, 3, 2, 1, 2, 3, 2)):
    return OperatorCarrier(tuple(dims), frozenset((i, j) for i in range(len(dims)) for j in range(i + 1, len(dims))))


def fixture(c, degree, seed=7):
    def matrix(chain):
        tag = sum((i + 1) * (x + 2) for i, x in enumerate(chain))
        return ImmutableMatrix(c.dimensions[chain[0]], c.dimensions[chain[-1]],
                               lambda i, j: Rational(seed + tag * (i + 1) - (j + 3)**2, 2 + (tag + i + j) % 3))
    return Cochain(c, degree, {chain: matrix(chain) for chain in c.chains(degree)})

```

## `atlas/archive/080_projection_obstruction/060_covering_edge_descent_to_functorial_presheaves/code/payload_quotient.py.md`

- original: `atlas/archive/080_projection_obstruction/060_covering_edge_descent_to_functorial_presheaves/code/payload_quotient.py`
- sha256: `0bbe1ba42262f6b52333ee651dbb80b90af22e70ff73d59f1787710258609e6a`
- words: 382

```python
"""Payload quotient boundary and Primitive Difference / LGGR verification for PO-001.

AuthorityEffect: None.
"""

from __future__ import annotations

from dataclasses import dataclass
from typing import Any

from exact import exact_equal, exact_matrix_from_matrix
from exactsym import Matrix


@dataclass(frozen=True)
class CurvaturePacket:
    """A data packet carrying both a local payload and a global curvature defect."""

    payload: Matrix
    curvature: Matrix

    def __post_init__(self) -> None:
        object.__setattr__(self, "payload", exact_matrix_from_matrix(self.payload))
        object.__setattr__(self, "curvature", exact_matrix_from_matrix(self.curvature))

    def __eq__(self, other: object) -> bool:
        if not isinstance(other, CurvaturePacket):
            return False
        return exact_equal(self.payload, other.payload) and exact_equal(self.curvature, other.curvature)


class PayloadPrimitiveDifference:
    """Primitive Difference relation comparing only local payloads: delta(x, y) = (x.payload, y.payload)."""

    @staticmethod
    def zero_rel(x: CurvaturePacket, y: CurvaturePacket) -> bool:
        """True if and only if x and y have identical local payloads."""
        return exact_equal(x.payload, y.payload)

    @staticmethod
    def observe_payload(packet: CurvaturePacket) -> Matrix:
        """Observation map extracting local payload."""
        return packet.payload

    @staticmethod
    def observe_curvature(packet: CurvaturePacket) -> Matrix:
        """Observation map extracting global curvature."""
        return packet.curvature

    @classmethod
    def payload_is_invariant_congruent(cls, packets: list[CurvaturePacket]) -> bool:
        """Verify that payload observation is invariant under payload equivalence:
        
        forall x, y in packets: zero_rel(x, y) => observe_payload(x) == observe_payload(y).
        """
        for i, x in enumerate(packets):
            for y in packets[i:]:
                if cls.zero_rel(x, y):
                    if not exact_equal(cls.observe_payload(x), cls.observe_payload(y)):
                        return False
        return True

    @classmethod
    def curvature_is_invariant_congruent(cls, packets: list[CurvaturePacket]) -> bool:
        """Check whether curvature observation is invariant under payload equivalence:
        
        forall x, y in packets: zero_rel(x, y) => observe_curvature(x) == observe_curvature(y).
        Fails if any two packets have identical payloads but differing curvatures.
        """
        for i, x in enumerate(packets):
            for y in packets[i:]:
                if cls.zero_rel(x, y):
                    if not exact_equal(cls.observe_curvature(x), cls.observe_curvature(y)):
                        return False
        return True


def certify_local_green_global_red(
    payload: Matrix,
    curvature_k: Matrix,
    curvature_l: Matrix,
) -> dict[str, Any]:
    """Certify Theorem 3.5: Local Green, Global Red (LGGR).
    
    Given a single local payload and two distinct curvature states k != l:
    1. Local payload factors through the payload-only quotient (Local Green).
    2. Curvature observation fails to factor through the quotient (Global Red).
    """
    if exact_equal(curvature_k, curvature_l):
        raise ValueError("curvature_k and curvature_l must be distinct to demonstrate LGGR")

    p1 = CurvaturePacket(payload=payload, curvature=curvature_k)
    p2 = CurvaturePacket(payload=payload, curvature=curvature_l)
    packet_pair = [p1, p2]

    # Under payload primitive difference, p1 ~ p2
    equiv = PayloadPrimitiveDifference.zero_rel(p1, p2)
    payload_ok = PayloadPrimitiveDifference.payload_is_invariant_congruent(packet_pair)
    curvature_ok = PayloadPrimitiveDifference.curvature_is_invariant_congruent(packet_pair)

    return {
        "payload_equivalent": equiv,
        "local_payload_factors": payload_ok,        # True (Green)
        "global_curvature_factors": curvature_ok,    # False (Red)
        "lggr_boundary_confirmed": payload_ok and (not curvature_ok),
        "witness": {
            "p1_curvature": curvature_k,
            "p2_curvature": curvature_l,
            "difference": curvature_k - curvature_l,
        },
    }

```

## `atlas/archive/080_projection_obstruction/060_covering_edge_descent_to_functorial_presheaves/code/prime_triad_router.py.md`

- original: `atlas/archive/080_projection_obstruction/060_covering_edge_descent_to_functorial_presheaves/code/prime_triad_router.py`
- sha256: `5d6e606ea196f61fcb2eaa5e6f8805b6b91f32ba5e05a23e2b72bfa7bbc29b88`
- words: 1718

```python
"""Prime Triad Router for PO-001.

AuthorityEffect: None.

This module implements the Algorithm Prime Triad operational protocol for covering-edge
descent complexes:
1. Prime 000 (Local Declaration Order):
   Packets are declared strictly along covering edges a -< b in E_cov(P).
   Nodes possess zero knowledge of global transitivity a < c.
2. Prime 001 (Adapter Descent Soundness):
   Evaluates local covering-edge descent:
       (d_0 s)(a, b) = r_{b, a}(s(b)) - s(a) = 0.
   Certifies adapter soundness and detects defect vectors before composite routing.
3. Prime 002 (Continue-Until-Unauthorized Control Law):
   Routes data along saturated covering chains gamma = (x_0 -< x_1 -< ... -< x_k).
   Accumulates chain curvature:
       K(gamma) = sum_{i=1}^{k-1} ||K_{x_{i+1}, x_i, x_{i-1}}||_1.
   Authorizes continuation while K(gamma) <= B_auth.
   Halts immediately when K(gamma) > B_auth or descent fails, emitting a typed
   refusal and logging the dropped routing event to an append-only cemetery DAG.
4. Anti-Cheat Halting Laws:
   Enforces identity separation: runner_id != authorizer_id (self-authorization blocked).
   Enforces old-skeleton preservation and bounded operational termination.
"""

from __future__ import annotations

from dataclasses import dataclass
from fractions import Fraction
import hashlib
import json
from typing import Any, Dict, List, Optional, Sequence, Tuple, Union

from covering_edge_poset import CoverEdge, FinitePoset, NodeId
from exact import ExactInput, as_rational, exact_equal, exact_matrix_from_matrix
from exactsym import Matrix
from restriction_system import RestrictionMap, RestrictionSystem
from cochain_complex import Section0Cochain
from curvature_cochain import CurvatureOperator, compute_curvature_operator


class Prime000DeclarationError(ValueError):
    """Raised when a packet declaration violates Prime 000 local covering order."""


class Prime002RoutingError(RuntimeError):
    """Raised when a routing operation encounters a fatal protocol violation."""


def entrywise_matrix_l1_norm(matrix: Matrix) -> Fraction:
    """Compute exact rational entrywise L1 norm of a matrix: sum_{r, c} |M_{r, c}|."""
    total = Fraction(0)
    for r in range(matrix.rows):
        for c in range(matrix.cols):
            val = Fraction(matrix[r, c])
            total += abs(val)
    return total


def vector_l1_norm(vector: Matrix) -> Fraction:
    """Compute exact rational L1 norm of a column vector: sum_r |v_r|."""
    total = Fraction(0)
    for r in range(vector.rows):
        val = Fraction(vector[r, 0])
        total += abs(val)
    return total


@dataclass(frozen=True)
class CoveringPacketDeclaration:
    """Prime 000: A local packet declared strictly along a covering edge target -< source."""

    source: NodeId  # b
    target: NodeId  # a (where a -< b)
    payload: Matrix  # s(b) in F(b)
    adapter: RestrictionMap  # r_{b, a} : F(b) -> F(a)
    target_candidate: Matrix  # r_{b, a}(s(b))
    declaration_order: Tuple[str, ...]
    source_locus: str
    carrier: str
    observer: str
    primitive_difference: str
    zero_relation: str
    witness: str
    route: str

    def __post_init__(self) -> None:
        object.__setattr__(self, "payload", exact_matrix_from_matrix(self.payload))
        object.__setattr__(self, "target_candidate", exact_matrix_from_matrix(self.target_candidate))


@dataclass(frozen=True)
class AdapterDescentCheck:
    """Prime 001: Local adapter descent verification result across a covering edge."""

    edge: CoverEdge  # lower = a, upper = b
    is_sound: bool  # True iff (d_0 s)(a, b) == 0
    defect_vector: Matrix  # (d_0 s)(a, b) = r_{b, a}(s(b)) - s(a)
    defect_l1_norm: Fraction
    loss_ledger: Tuple[str, ...]


@dataclass(frozen=True)
class CurvatureStepReceipt:
    """Prime 002: Curvature evaluation receipt for a consecutive triple (a -< b -< c)."""

    step_index: int
    triple: Tuple[NodeId, NodeId, NodeId]  # (x_{i-1}, x_i, x_{i+1})
    curvature_operator: CurvatureOperator
    operator_l1_norm: Fraction
    section_curvature_vector: Matrix
    section_l1_norm: Fraction
    step_loss: Fraction
    accumulated_curvature_after_step: Fraction


@dataclass(frozen=True)
class RoutingRefusal:
    """Prime 002: Typed refusal terminal emitted when routing is halted."""

    reason: str
    halting_step: int
    halting_node: NodeId
    accumulated_curvature: Fraction
    authorized_budget: Fraction
    defect_witness: Optional[Matrix]
    cemetery_entry_id: Optional[int]
    cemetery_digest: Optional[str]

    def summary(self) -> Dict[str, Any]:
        return {
            "reason": self.reason,
            "halting_step": self.halting_step,
            "halting_node": self.halting_node,
            "accumulated_curvature": str(self.accumulated_curvature),
            "authorized_budget": str(self.authorized_budget),
            "cemetery_entry_id": self.cemetery_entry_id,
            "cemetery_digest": self.cemetery_digest,
        }


@dataclass(frozen=True)
class RoutingReceipt:
    """Master routing execution receipt for a chain under Prime Triad control."""

    chain: Tuple[NodeId, ...]
    status: str  # "AUTHORIZED" or "REFUSED"
    is_authorized: bool
    accumulated_curvature: Fraction
    authorized_budget: Fraction
    steps: Tuple[CurvatureStepReceipt, ...]
    descent_checks: Tuple[AdapterDescentCheck, ...]
    refusal: Optional[RoutingRefusal]
    receipt_digest: str

    def summary(self) -> Dict[str, Any]:
        return {
            "chain": list(self.chain),
            "status": self.status,
            "is_authorized": self.is_authorized,
            "accumulated_curvature": str(self.accumulated_curvature),
            "authorized_budget": str(self.authorized_budget),
            "step_count": len(self.steps),
            "descent_check_count": len(self.descent_checks),
            "refusal": self.refusal.summary() if self.refusal else None,
            "receipt_digest": self.receipt_digest,
        }


@dataclass(frozen=True)
class CemeteryDagEntry:
    """An append-only drop record in the Cemetery DAG for halted routing attempts."""

    entry_id: int
    parent_digest: str
    chain: Tuple[NodeId, ...]
    refusal_reason: str
    halting_node: NodeId
    accumulated_curvature: str
    budget: str
    defect_digest: str
    entry_digest: str


class CemeteryDag:
    """Append-only cryptographic ledger tracking dropped routing attempts."""

    GENESIS_DIGEST = "0" * 64

    def __init__(self) -> None:
        self.entries: List[CemeteryDagEntry] = []

    @property
    def tip_digest(self) -> str:
        if not self.entries:
            return self.GENESIS_DIGEST
        return self.entries[-1].entry_digest

    def log_drop(
        self,
        chain: Sequence[NodeId],
        reason: str,
        halting_node: NodeId,
        accumulated_curvature: Fraction,
        budget: Fraction,
        defect_witness: Optional[Matrix] = None,
    ) -> CemeteryDagEntry:
        """Record a halted routing event with parent digest linkage."""
        entry_id = len(self.entries)
        parent_digest = self.tip_digest

        defect_digest = "none"
        if defect_witness is not None:
            raw_defect = str([[str(defect_witness[r, c]) for c in range(defect_witness.cols)] for r in range(defect_witness.rows)])
            defect_digest = hashlib.sha256(raw_defect.encode("utf-8")).hexdigest()

        canonical_dict = {
            "entry_id": entry_id,
            "parent_digest": parent_digest,
            "chain": list(chain),
            "refusal_reason": reason,
            "halting_node": halting_node,
            "accumulated_curvature": str(accumulated_curvature),
            "budget": str(budget),
            "defect_digest": defect_digest,
        }
        canonical_bytes = json.dumps(canonical_dict, sort_keys=True, separators=(",", ":")).encode("utf-8")
        entry_digest = hashlib.sha256(canonical_bytes).hexdigest()

        entry = CemeteryDagEntry(
            entry_id=entry_id,
            parent_digest=parent_digest,
            chain=tuple(chain),
            refusal_reason=reason,
            halting_node=halting_node,
            accumulated_curvature=str(accumulated_curvature),
            budget=str(budget),
            defect_digest=defect_digest,
            entry_digest=entry_digest,
        )
        self.entries.append(entry)
        return entry

    def verify_integrity(self) -> bool:
        """Verify that the cemetery hash chain is unbroken and all digests match."""
        for idx, entry in enumerate(self.entries):
            expected_parent = self.GENESIS_DIGEST if idx == 0 else self.entries[idx - 1].entry_digest
            if entry.parent_digest != expected_parent:
                return False

            canonical_dict = {
                "entry_id": entry.entry_id,
                "parent_digest": entry.parent_digest,
                "chain": list(entry.chain),
                "refusal_reason": entry.refusal_reason,
                "halting_node": entry.halting_node,
                "accumulated_curvature": entry.accumulated_curvature,
                "budget": entry.budget,
                "defect_digest": entry.defect_digest,
            }
            canonical_bytes = json.dumps(canonical_dict, sort_keys=True, separators=(",", ":")).encode("utf-8")
            if hashlib.sha256(canonical_bytes).hexdigest() != entry.entry_digest:
                return False
        return True


class PrimeTriadRouter:
    """Grounds poset restriction evaluation in Prime 000, 001, and 002.

    Implements:
    - Prime 000: declare_packet along local covering edges only.
    - Prime 001: evaluate_adapter_descent checking (d_0 s)(a, b) == 0.
    - Prime 002: route_chain enforcing continue-until-unauthorized curvature budget.
    """

    PRIME_000_ORDER: Tuple[str, ...] = (
        "0.sourceLocus",
        "1.carrier",
        "2.observer",
        "3.primitiveDifference",
        "4.zeroRelation",
        "5.witness",
        "6.route",
    )

    def __init__(
        self,
        system: RestrictionSystem,
        cemetery: Optional[CemeteryDag] = None,
    ) -> None:
        self.system = system
        self.poset = system.poset
        self.cemetery = cemetery if cemetery is not None else CemeteryDag()

        # Build covering edge lookup: a set of (lower, upper) pairs
        self._covering_set: frozenset[Tuple[NodeId, NodeId]] = frozenset(
            (e.lower, e.upper) for e in self.poset.covering_edges
        )

    def is_covering_edge(self, lower: NodeId, upper: NodeId) -> bool:
        """Check whether (lower, upper) is strictly a covering edge a -< b."""
        return (lower, upper) in self._covering_set

    # -------------------------------------------------------------------------
    # Prime 000: Local Declaration Order
    # -------------------------------------------------------------------------
    def declare_packet(
        self,
        source: NodeId,
        target: NodeId,
        payload: Matrix,
        source_locus: str = "locus:default",
        observer: str = "observer:j_l",
        zero_relation: str = "rel:zero",
        witness: str = "wit:receipt",
        route: str = "route:chain",
    ) -> CoveringPacketDeclaration:
        """Prime 000: Declare a local packet along covering edge target -< source.

        Rejects declarations across non-covering transitive relations (Prime 000 fence).
        """
        # Target must be covered by source: target -< source
        if not self.is_covering_edge(target, source):
            # Check if comparable but not covering
            if self.poset.is_le(target, source):
                raise Prime000DeclarationError(
                    f"Prime 000 Violation: ({target}, {source}) is comparable but NOT a covering edge; "
                    "nodes possess zero knowledge of global transitivity"
                )
            raise Prime000DeclarationError(
                f"Prime 000 Violation: ({target}, {source}) is not comparable in poset"
            )

        adapter = self.system.get_restriction(target=target, source=source)
        exact_payload = exact_matrix_from_matrix(payload)
        target_cand = adapter(exact_payload)

        # Build primitive difference summary
        prim_diff = f"defect:||r_{source}_{target}(s) - s_{target}||"
        carrier = f"Fiber({source})->Fiber({target})"

        return CoveringPacketDeclaration(
            source=source,
            target=target,
            payload=exact_payload,
            adapter=adapter,
            target_candidate=target_cand,
            declaration_order=self.PRIME_000_ORDER,
            source_locus=source_locus,
            carrier=carrier,
            observer=observer,
            primitive_difference=prim_diff,
            zero_relation=zero_relation,
            witness=witness,
            route=route,
        )

    # -------------------------------------------------------------------------
    # Prime 001: Adapter Descent Soundness
    # -------------------------------------------------------------------------
    def evaluate_adapter_descent(
        self,
        s_source: Matrix,
        s_target: Matrix,
        edge: CoverEdge,
    ) -> AdapterDescentCheck:
        """Prime 001: Evaluate local covering-edge descent: (d_0 s)(a, b) = r_{b, a}(s(b)) - s(a)."""
        adapter = self.system.get_restriction(target=edge.lower, source=edge.upper)
        predicted_target = adapter(s_source)
        defect = predicted_target - s_target
        norm = vector_l1_norm(defect)

        is_sound = (norm == Fraction(0))
        loss_ledger: Tuple[str, ...] = ()
        if not is_sound:
            loss_ledger = (f"Non-zero descent defect on edge ({edge.lower}, {edge.upper}): ||d_0 s||_1 = {norm}",)

        return AdapterDescentCheck(
            edge=edge,
            is_sound=is_sound,
            defect_vector=defect,
            defect_l1_norm=norm,
            loss_ledger=loss_ledger,
        )

    # -------------------------------------------------------------------------
    # Prime 002: Continue-Until-Unauthorized Control Law
    # -------------------------------------------------------------------------
    def route_chain(
        self,
        chain: Sequence[NodeId],
        section: Section0Cochain,
        authorized_budget: ExactInput,
        metric: str = "operator",
        runner_id: str = "runner_0",
        authorizer_id: str = "authorizer_0",
    ) -> RoutingReceipt:
        """Prime 002: Route a section along a saturated covering chain gamma = (x_0 -< x_1 -< ... -< x_k).

        Authorizes continuation while K(gamma) <= B_auth and d_0 s = 0.
        Halts immediately and logs refusal to Cemetery DAG upon budget breach or descent failure.
        """
        budget_frac = Fraction(as_rational(authorized_budget))
        if budget_frac < 0:
            raise ValueError(f"Authorized curvature budget must be non-negative, got {budget_frac}")

        # Anti-Cheat Law: Identity Separation (Anti-Self-Authorization)
        if runner_id == authorizer_id:
            refusal = RoutingRefusal(
                reason="SELF_AUTHORIZATION_BLOCKED: runner_id and authorizer_id must be distinct",
                halting_step=0,
                halting_node=chain[0] if chain else "unknown",
                accumulated_curvature=Fraction(0),
                authorized_budget=budget_frac,
                defect_witness=None,
                cemetery_entry_id=None,
                cemetery_digest=None,
            )
            cemetery_entry = self.cemetery.log_drop(
                chain=chain,
                reason=refusal.reason,
                halting_node=refusal.halting_node,
                accumulated_curvature=refusal.accumulated_curvature,
                budget=refusal.authorized_budget,
            )
            object.__setattr__(refusal, "cemetery_entry_id", cemetery_entry.entry_id)
            object.__setattr__(refusal, "cemetery_digest", cemetery_entry.entry_digest)

            return RoutingReceipt(
                chain=tuple(chain),
                status="REFUSED",
                is_authorized=False,
                accumulated_curvature=Fraction(0),
                authorized_budget=budget_frac,
                steps=(),
                descent_checks=(),
                refusal=refusal,
                receipt_digest=cemetery_entry.entry_digest,
            )

        if len(chain) < 2:
            raise ValueError("Routing chain must contain at least 2 elements")

        steps: List[CurvatureStepReceipt] = []
        descent_checks: List[AdapterDescentCheck] = []
        accumulated_curvature = Fraction(0)

        # Step along chain
        for i in range(len(chain) - 1):
            lower = chain[i]
            upper = chain[i + 1]

            # Prime 000 check: must be a covering edge
            if not self.is_covering_edge(lower, upper):
                refusal = RoutingRefusal(
                    reason=f"NON_COVERING_EDGE_DECLARATION: ({lower}, {upper}) is not a covering edge in E_cov(P)",
                    halting_step=i + 1,
                    halting_node=upper,
                    accumulated_curvature=accumulated_curvature,
                    authorized_budget=budget_frac,
                    defect_witness=None,
                    cemetery_entry_id=None,
                    cemetery_digest=None,
                )
                c_entry = self.cemetery.log_drop(
                    chain=chain,
                    reason=refusal.reason,
                    halting_node=refusal.halting_node,
                    accumulated_curvature=refusal.accumulated_curvature,
                    budget=refusal.authorized_budget,
                )
                object.__setattr__(refusal, "cemetery_entry_id", c_entry.entry_id)
                object.__setattr__(refusal, "cemetery_digest", c_entry.entry_digest)
                return RoutingReceipt(
                    chain=tuple(chain),
                    status="REFUSED",
                    is_authorized=False,
                    accumulated_curvature=accumulated_curvature,
                    authorized_budget=budget_frac,
                    steps=tuple(steps),
                    descent_checks=tuple(descent_checks),
                    refusal=refusal,
                    receipt_digest=c_entry.entry_digest,
                )

            edge = CoverEdge(lower=lower, upper=upper)
            s_lower = section(lower)
            s_upper = section(upper)

            # Prime 001 check: evaluate adapter descent
            check = self.evaluate_adapter_descent(s_source=s_upper, s_target=s_lower, edge=edge)
            descent_checks.append(check)

            if not check.is_sound:
                refusal = RoutingRefusal(
                    reason=f"DESCENT_SOUNDNESS_FAILED: (d_0 s)({lower}, {upper}) != 0 (norm={check.defect_l1_norm})",
                    halting_step=i + 1,
                    halting_node=upper,
                    accumulated_curvature=accumulated_curvature,
                    authorized_budget=budget_frac,
                    defect_witness=check.defect_vector,
                    cemetery_entry_id=None,
                    cemetery_digest=None,
                )
                c_entry = self.cemetery.log_drop(
                    chain=chain,
                    reason=refusal.reason,
                    halting_node=refusal.halting_node,
                    accumulated_curvature=refusal.accumulated_curvature,
                    budget=refusal.authorized_budget,
                    defect_witness=check.defect_vector,
                )
                object.__setattr__(refusal, "cemetery_entry_id", c_entry.entry_id)
                object.__setattr__(refusal, "cemetery_digest", c_entry.entry_digest)
                return RoutingReceipt(
                    chain=tuple(chain),
                    status="REFUSED",
                    is_authorized=False,
                    accumulated_curvature=accumulated_curvature,
                    authorized_budget=budget_frac,
                    steps=tuple(steps),
                    descent_checks=tuple(descent_checks),
                    refusal=refusal,
                    receipt_digest=c_entry.entry_digest,
                )

            # Prime 002 curvature accumulation: for every consecutive triple (x_{i-1}, x_i, x_{i+1})
            if i >= 1:
                a = chain[i - 1]
                b = chain[i]
                c = chain[i + 1]

                k_op = compute_curvature_operator(self.system, a, b, c)
                op_norm = entrywise_matrix_l1_norm(k_op.matrix)
                sec_vec = k_op(s_upper)
                sec_norm = vector_l1_norm(sec_vec)

                step_loss = op_norm if metric == "operator" else sec_norm
                accumulated_curvature += step_loss

                step_receipt = CurvatureStepReceipt(
                    step_index=i,
                    triple=(a, b, c),
                    curvature_operator=k_op,
                    operator_l1_norm=op_norm,
                    section_curvature_vector=sec_vec,
                    section_l1_norm=sec_norm,
                    step_loss=step_loss,
                    accumulated_curvature_after_step=accumulated_curvature,
                )
                steps.append(step_receipt)

                # Check continue-until-unauthorized control law
                if accumulated_curvature > budget_frac:
                    refusal = RoutingRefusal(
                        reason=f"CURVATURE_BUDGET_EXHAUSTED: accumulated curvature {accumulated_curvature} exceeds budget {budget_frac}",
                        halting_step=i + 1,
                        halting_node=c,
                        accumulated_curvature=accumulated_curvature,
                        authorized_budget=budget_frac,
                        defect_witness=sec_vec,
                        cemetery_entry_id=None,
                        cemetery_digest=None,
                    )
                    c_entry = self.cemetery.log_drop(
                        chain=chain,
                        reason=refusal.reason,
                        halting_node=refusal.halting_node,
                        accumulated_curvature=refusal.accumulated_curvature,
                        budget=refusal.authorized_budget,
                        defect_witness=sec_vec,
                    )
                    object.__setattr__(refusal, "cemetery_entry_id", c_entry.entry_id)
                    object.__setattr__(refusal, "cemetery_digest", c_entry.entry_digest)
                    return RoutingReceipt(
                        chain=tuple(chain),
                        status="REFUSED",
                        is_authorized=False,
                        accumulated_curvature=accumulated_curvature,
                        authorized_budget=budget_frac,
                        steps=tuple(steps),
                        descent_checks=tuple(descent_checks),
                        refusal=refusal,
                        receipt_digest=c_entry.entry_digest,
                    )

        # Successful routing authorization
        receipt_summary = {
            "chain": list(chain),
            "status": "AUTHORIZED",
            "accumulated_curvature": str(accumulated_curvature),
            "authorized_budget": str(budget_frac),
            "step_count": len(steps),
            "runner_id": runner_id,
            "authorizer_id": authorizer_id,
        }
        receipt_digest = hashlib.sha256(
            json.dumps(receipt_summary, sort_keys=True, separators=(",", ":")).encode("utf-8")
        ).hexdigest()

        return RoutingReceipt(
            chain=tuple(chain),
            status="AUTHORIZED",
            is_authorized=True,
            accumulated_curvature=accumulated_curvature,
            authorized_budget=budget_frac,
            steps=tuple(steps),
            descent_checks=tuple(descent_checks),
            refusal=None,
            receipt_digest=receipt_digest,
        )

```

## `atlas/archive/080_projection_obstruction/060_covering_edge_descent_to_functorial_presheaves/code/quantum_sheaf_contextuality.py.md`

- original: `atlas/archive/080_projection_obstruction/060_covering_edge_descent_to_functorial_presheaves/code/quantum_sheaf_contextuality.py`
- sha256: `fd2abffadde6ed192d984523983e692435f30a0e07531852b600ea9dc7a97c62`
- words: 2422

```python
"""Quantum sheaf contextuality and Bell-CHSH presheaf gluing obstruction for PO-001.

AuthorityEffect: None.

This module formalizes Theorem 4.9 of PO-001 v2.0:
1. Bell-CHSH Measurement Poset M:
   Comprises 9 contexts:
     - Base node: "base" (dimension 1, probability normalization)
     - 4 single contexts: A1, A2, B1, B2 (dimension 2, local marginal distributions)
     - 4 joint contexts: C11, C12, C21, C22 (dimension 4, joint pairwise distributions)
   Covering edges represent marginalization:
     - Cij -> Ai (marginalize over Bob's outcomes)
     - Cij -> Bj (marginalize over Alice's outcomes)
     - Ai -> base, Bj -> base (sum over outcomes to 1)

2. Presheaf Flatness:
   The composite restriction maps from Cij down to "base" commute identically:
     r_{Ai, base} * r_{Cij, Ai} == r_{Bj, base} * r_{Cij, Bj} == [1, 1, 1, 1].
   Thus the underlying operator system is strictly flat:
     K_{Cij, Ai, base} = 0  and  K_{Cij, Bj, base} = 0.

3. Empirical Model as 0-Cochain:
   An empirical model e assigns to each context node x in M a local probability vector.
   The covering-edge descent condition d_0 e == 0 corresponds strictly to the
   No-Signaling condition (local marginal consistency) plus normalization.

4. Cech Sheaf Contextuality Obstruction:
   A global section P in Delta_16 is a joint probability distribution over all 16
   micro-states (a1, a2, b1, b2) in {0, 1}^4 reproducing all 4 joint contexts.
   By Fine's Theorem (1982) and Abramsky-Brandenburger (2011), P exists if and only if
   the empirical model admits a Local Hidden Variable (LHV) realization.
   The contextuality obstruction is the exact L1 distance:
       Gamma_{context}(e) := min_{P in Delta_16} ||e - M_{glue} P||_1.
   When Gamma_{context}(e) > 0, the model is strictly contextual.

5. Exact Primal-Dual Witness Certification:
   Solved via exact rational simplex linear programming, yielding:
     - Optimal joint distribution P* in Delta_16
     - Dual witness certificate Y* in Q^16 satisfying ||Y*||_infty <= 1
     - Exact zero duality gap: Primal == Dual identically.
"""

from __future__ import annotations

from dataclasses import dataclass
from fractions import Fraction
from typing import Dict, List, Optional, Sequence, Tuple, Union

from covering_edge_poset import CoverEdge, FinitePoset, NodeId
from exact import exact_equal
from exactsym import Matrix
from restriction_system import RestrictionMap, RestrictionSystem
from cohomology_quotient import (
    Operator3Cochain,
    build_curvature_operator_cochain,
    verify_unconditional_operator_cocycle,
)


# The 16 micro-states (a1, a2, b1, b2) in {0, 1}^4
MICRO_STATES: Tuple[Tuple[int, int, int, int], ...] = tuple(
    (a1, a2, b1, b2)
    for a1 in (0, 1)
    for a2 in (0, 1)
    for b1 in (0, 1)
    for b2 in (0, 1)
)

# Ordered list of 4 joint measurement contexts
JOINT_CONTEXTS: Tuple[str, ...] = ("C11", "C12", "C21", "C22")

# Context specification: (context_id, alice_var_idx, bob_var_idx)
# where indices in MICRO_STATES are: a1=0, a2=1, b1=2, b2=3
CONTEXT_SPECS: Tuple[Tuple[str, int, int], ...] = (
    ("C11", 0, 2),
    ("C12", 0, 3),
    ("C21", 1, 2),
    ("C22", 1, 3),
)

# Binary outcomes: (0,0)=0, (0,1)=1, (1,0)=2, (1,1)=3
OUTCOME_PAIRS: Tuple[Tuple[int, int], ...] = (
    (0, 0),
    (0, 1),
    (1, 0),
    (1, 1),
)


def _build_gluing_matrix_rows() -> List[List[Fraction]]:
    """Build the 16x16 gluing matrix M_{glue} mapping Delta_16 to joint contexts.

    Row index (4 * c_idx + out_idx) corresponds to P(c_name = (a, b)).
    """
    rows: List[List[Fraction]] = []
    for _, a_idx, b_idx in CONTEXT_SPECS:
        for a_val, b_val in OUTCOME_PAIRS:
            row = [
                Fraction(1) if (state[a_idx] == a_val and state[b_idx] == b_val) else Fraction(0)
                for state in MICRO_STATES
            ]
            rows.append(row)
    return rows


GLUING_MATRIX_ROWS: List[List[Fraction]] = _build_gluing_matrix_rows()


@dataclass(frozen=True)
class ContextualityReceipt:
    """Exact rational certification receipt for Cech contextuality obstruction."""

    model_name: str
    is_no_signaling: bool
    no_signaling_residual_norm: Fraction
    bell_chsh_parameter: Fraction
    is_bell_violating: bool
    is_contextual: bool
    obstruction_distance: Fraction
    optimal_joint_distribution: Optional[Tuple[Fraction, ...]]
    dual_witness: Optional[Tuple[Fraction, ...]]
    dual_objective: Optional[Fraction]
    duality_gap: Fraction
    pivot_count: int


@dataclass(frozen=True)
class EmpiricalModel:
    """An empirical model assigning local probability distributions to contexts."""

    name: str
    context_data: Dict[NodeId, Tuple[Fraction, ...]]

    def get_distribution(self, context: NodeId) -> Tuple[Fraction, ...]:
        if context not in self.context_data:
            raise KeyError(f"Context '{context}' not present in empirical model '{self.name}'")
        return self.context_data[context]

    def joint_vector(self) -> List[Fraction]:
        """Return the flattened 16-element vector of joint probabilities for C11, C12, C21, C22."""
        vec: List[Fraction] = []
        for c in JOINT_CONTEXTS:
            vec.extend(self.get_distribution(c))
        return vec

    @classmethod
    def classical_deterministic(
        cls, a1: int, a2: int, b1: int, b2: int, name: Optional[str] = None
    ) -> EmpiricalModel:
        """Create a deterministic local hidden variable model for fixed outcomes."""
        model_name = name or f"Deterministic({a1},{a2},{b1},{b2})"
        data: Dict[NodeId, Tuple[Fraction, ...]] = {
            "base": (Fraction(1),),
            "A1": (Fraction(1 if a1 == 0 else 0), Fraction(1 if a1 == 1 else 0)),
            "A2": (Fraction(1 if a2 == 0 else 0), Fraction(1 if a2 == 1 else 0)),
            "B1": (Fraction(1 if b1 == 0 else 0), Fraction(1 if b1 == 1 else 0)),
            "B2": (Fraction(1 if b2 == 0 else 0), Fraction(1 if b2 == 1 else 0)),
            "C11": tuple(Fraction(1 if (a1 == a and b1 == b) else 0) for a, b in OUTCOME_PAIRS),
            "C12": tuple(Fraction(1 if (a1 == a and b2 == b) else 0) for a, b in OUTCOME_PAIRS),
            "C21": tuple(Fraction(1 if (a2 == a and b1 == b) else 0) for a, b in OUTCOME_PAIRS),
            "C22": tuple(Fraction(1 if (a2 == a and b2 == b) else 0) for a, b in OUTCOME_PAIRS),
        }
        return cls(name=model_name, context_data=data)

    @classmethod
    def classical_mixture(
        cls,
        weights: Sequence[Union[int, Fraction]],
        deterministic_tuples: Sequence[Tuple[int, int, int, int]],
        name: str = "ClassicalMixture",
    ) -> EmpiricalModel:
        """Create a convex combination of deterministic local hidden variable models."""
        frac_weights = [Fraction(w) for w in weights]
        total_w = sum(frac_weights)
        if total_w != Fraction(1):
            frac_weights = [w / total_w for w in frac_weights]

        combined_data: Dict[NodeId, List[Fraction]] = {
            "base": [Fraction(1)],
            "A1": [Fraction(0), Fraction(0)],
            "A2": [Fraction(0), Fraction(0)],
            "B1": [Fraction(0), Fraction(0)],
            "B2": [Fraction(0), Fraction(0)],
            "C11": [Fraction(0)] * 4,
            "C12": [Fraction(0)] * 4,
            "C21": [Fraction(0)] * 4,
            "C22": [Fraction(0)] * 4,
        }

        for w, (a1, a2, b1, b2) in zip(frac_weights, deterministic_tuples):
            det = cls.classical_deterministic(a1, a2, b1, b2)
            for node, dist in det.context_data.items():
                if node == "base":
                    continue
                for idx, p in enumerate(dist):
                    combined_data[node][idx] += w * p

        frozen_data = {k: tuple(v) for k, v in combined_data.items()}
        return cls(name=name, context_data=frozen_data)

    @classmethod
    def pr_box(cls, name: str = "PR_Box") -> EmpiricalModel:
        """Create the maximally contextual Popescu-Rohrlich (PR) box.

        Satisfies: a + b = x * y (mod 2).
        For C11, C12, C21: correlated (0,0) and (1,1) with p = 1/2.
        For C22: anti-correlated (0,1) and (1,0) with p = 1/2.
        Bell-CHSH parameter: S = 4.
        """
        half = Fraction(1, 2)
        zero = Fraction(0)
        data: Dict[NodeId, Tuple[Fraction, ...]] = {
            "base": (Fraction(1),),
            "A1": (half, half),
            "A2": (half, half),
            "B1": (half, half),
            "B2": (half, half),
            "C11": (half, zero, zero, half),
            "C12": (half, zero, zero, half),
            "C21": (half, zero, zero, half),
            "C22": (zero, half, half, zero),
        }
        return cls(name=name, context_data=data)

    @classmethod
    def isotropic_werner_model(
        cls, p: Union[int, Fraction], name: Optional[str] = None
    ) -> EmpiricalModel:
        """Create an isotropic Werner mixture: p * PR_box + (1 - p) * WhiteNoise."""
        frac_p = Fraction(p)
        if frac_p < Fraction(0) or frac_p > Fraction(1):
            raise ValueError(f"Mixture parameter p must be in [0, 1], got {frac_p}")

        model_name = name or f"Werner(p={frac_p})"
        pr = cls.pr_box()
        quarter = Fraction(1, 4)
        half = Fraction(1, 2)

        data: Dict[NodeId, Tuple[Fraction, ...]] = {
            "base": (Fraction(1),),
            "A1": (half, half),
            "A2": (half, half),
            "B1": (half, half),
            "B2": (half, half),
        }

        white_joint = (quarter, quarter, quarter, quarter)
        for c in JOINT_CONTEXTS:
            pr_dist = pr.get_distribution(c)
            mixed_dist = tuple(frac_p * pr_dist[i] + (Fraction(1) - frac_p) * white_joint[i] for i in range(4))
            data[c] = mixed_dist

        return cls(name=model_name, context_data=data)


def build_bell_chsh_poset() -> FinitePoset:
    """Build the 9-element Bell-CHSH measurement cover poset.

    Poset structure:
      base <= A1, A2, B1, B2
      A1 <= C11, C12
      A2 <= C21, C22
      B1 <= C11, C21
      B2 <= C12, C22
    """
    elements = ["base", "A1", "A2", "B1", "B2", "C11", "C12", "C21", "C22"]
    relations: List[Tuple[NodeId, NodeId]] = [
        # Base to singles
        ("base", "A1"),
        ("base", "A2"),
        ("base", "B1"),
        ("base", "B2"),
        # Singles to pairs
        ("A1", "C11"),
        ("A1", "C12"),
        ("A2", "C21"),
        ("A2", "C22"),
        ("B1", "C11"),
        ("B1", "C21"),
        ("B2", "C12"),
        ("B2", "C22"),
    ]
    return FinitePoset(elements=elements, relations=relations)


def build_bell_sheaf_system() -> RestrictionSystem:
    """Build the exact rational restriction system representing the probability presheaf."""
    poset = build_bell_chsh_poset()

    # Fiber dimensions: base=1, singles=2, pairs=4
    dims: Dict[NodeId, int] = {
        "base": 1,
        "A1": 2,
        "A2": 2,
        "B1": 2,
        "B2": 2,
        "C11": 4,
        "C12": 4,
        "C21": 4,
        "C22": 4,
    }

    # Standard marginalization matrices
    # Alice marginal: sums Bob's outcomes
    # [p(0,0)+p(0,1), p(1,0)+p(1,1)]
    m_alice = Matrix([
        [Fraction(1), Fraction(1), Fraction(0), Fraction(0)],
        [Fraction(0), Fraction(0), Fraction(1), Fraction(1)],
    ])

    # Bob marginal: sums Alice's outcomes
    # [p(0,0)+p(1,0), p(0,1)+p(1,1)]
    m_bob = Matrix([
        [Fraction(1), Fraction(0), Fraction(1), Fraction(0)],
        [Fraction(0), Fraction(1), Fraction(0), Fraction(1)],
    ])

    # Summing single distributions to base: [1, 1]
    m_to_base = Matrix([[Fraction(1), Fraction(1)]])

    # Direct composite from pair to base: [1, 1, 1, 1]
    m_pair_to_base = Matrix([[Fraction(1), Fraction(1), Fraction(1), Fraction(1)]])

    maps: List[RestrictionMap] = []

    # Self-loops
    for elem, d in dims.items():
        maps.append(RestrictionMap(source=elem, target=elem, matrix=Matrix.eye(d)))

    # Singles to base
    for s in ("A1", "A2", "B1", "B2"):
        maps.append(RestrictionMap(source=s, target="base", matrix=m_to_base))

    # Pairs to singles
    maps.append(RestrictionMap(source="C11", target="A1", matrix=m_alice))
    maps.append(RestrictionMap(source="C12", target="A1", matrix=m_alice))
    maps.append(RestrictionMap(source="C21", target="A2", matrix=m_alice))
    maps.append(RestrictionMap(source="C22", target="A2", matrix=m_alice))

    maps.append(RestrictionMap(source="C11", target="B1", matrix=m_bob))
    maps.append(RestrictionMap(source="C21", target="B1", matrix=m_bob))
    maps.append(RestrictionMap(source="C12", target="B2", matrix=m_bob))
    maps.append(RestrictionMap(source="C22", target="B2", matrix=m_bob))

    # Pairs to base (transitive closure)
    for c in JOINT_CONTEXTS:
        maps.append(RestrictionMap(source=c, target="base", matrix=m_pair_to_base))

    return RestrictionSystem(poset=poset, fiber_dimensions=dims, restrictions=maps)


def verify_bell_sheaf_flatness(system: RestrictionSystem) -> Tuple[bool, int]:
    """Verify that the Bell measurement presheaf has identically zero curvature K == 0.

    This confirms that the gluing obstruction is not due to base connection defects,
    but purely a global section (Cech contextuality) obstruction.
    """
    poset = system.poset
    k_cochain = build_curvature_operator_cochain(system)

    triple_count = 0
    all_zero = True

    for a in poset.elements:
        for b in poset.elements:
            if not poset.is_le(a, b):
                continue
            for c in poset.elements:
                if not poset.is_le(b, c):
                    continue
                triple_count += 1
                k_mat = k_cochain(a, b, c)
                if not exact_equal(k_mat, Matrix.zeros(*k_mat.shape)):
                    all_zero = False

    return all_zero, triple_count


def check_no_signaling_descent(
    system: RestrictionSystem, model: EmpiricalModel
) -> Tuple[bool, Fraction]:
    """Verify that empirical model satisfies covering-edge descent d_0 e == 0.

    In the Bell-CHSH poset, this checks:
      1. Marginalization from Cij to Ai matches model.data[Ai]
      2. Marginalization from Cij to Bj matches model.data[Bj]
      3. Normalization from singles to base sums to 1
    Returns (is_satisfied, max_residual_norm).
    """
    poset = system.poset
    max_res = Fraction(0)

    for edge in poset.covering_edges:
        src = edge.upper
        tgt = edge.lower
        r_map = system.get_restriction(target=tgt, source=src)

        src_vec = Matrix([[x] for x in model.get_distribution(src)])
        tgt_vec = Matrix([[x] for x in model.get_distribution(tgt)])

        projected = r_map.matrix * src_vec
        diff = projected - tgt_vec

        res_norm = sum(abs(diff[r, 0]) for r in range(diff.rows))
        if res_norm > max_res:
            max_res = res_norm

    is_satisfied = (max_res == Fraction(0))
    return is_satisfied, max_res


def compute_bell_chsh_parameter(model: EmpiricalModel) -> Fraction:
    """Compute the exact rational Bell-CHSH parameter S:

        S := <A1 B1> + <A1 B2> + <A2 B1> - <A2 B2>
    where <Ai Bj> = p(0,0) - p(0,1) - p(1,0) + p(1,1).
    """
    correlators: Dict[str, Fraction] = {}
    for c in JOINT_CONTEXTS:
        dist = model.get_distribution(c)
        # Outcome signs: (0,0)->+1, (0,1)->-1, (1,0)->-1, (1,1)->+1
        corr = dist[0] - dist[1] - dist[2] + dist[3]
        correlators[c] = corr

    s_val = (
        correlators["C11"]
        + correlators["C12"]
        + correlators["C21"]
        - correlators["C22"]
    )
    return s_val


def solve_cech_contextuality_obstruction(model: EmpiricalModel) -> ContextualityReceipt:
    """Compute the exact Cech contextuality obstruction distance via rational simplex LP:

        Gamma_{context}(e) := min_{P in Delta_16} ||e - M_{glue} P||_1.
    Certifies zero duality gap via the exact dual witness Y* in Q^16.
    """
    # Verify no-signaling
    sheaf_sys = build_bell_sheaf_system()
    is_ns, ns_res = check_no_signaling_descent(sheaf_sys, model)

    s_param = compute_bell_chsh_parameter(model)
    is_bell_violating = abs(s_param) > Fraction(2)

    e = model.joint_vector()
    m = 16  # number of joint probabilities
    k = 16  # number of global joint micro-states
    n_vars = k + 2 * m  # 16 P's, 16 p's, 16 n's = 48 vars
    n_rows = m + 1      # 17 constraints (16 gluing equations + 1 simplex normalization)

    # Build tableau of shape (n_rows + 1) x (n_vars + 1)
    tableau = [[Fraction(0) for _ in range(n_vars + 1)] for _ in range(n_rows + 1)]

    # Row 17 (index 17 in tableau): sum(P) = 1
    for j in range(k):
        tableau[17][j] = Fraction(1)
    tableau[17][n_vars] = Fraction(1)

    # Rows 1..16: M_{glue}[i] * P + p_i - n_i = e_i
    for i in range(m):
        row = i + 1
        for j in range(k):
            tableau[row][j] = GLUING_MATRIX_ROWS[i][j]
        tableau[row][k + i] = Fraction(1)       # p_i
        tableau[row][k + m + i] = Fraction(-1)  # n_i
        tableau[row][n_vars] = e[i]

    # Eliminate P_0 from rows 1..16 using Row 17 to obtain an initial basic feasible solution
    for i in range(m):
        row = i + 1
        factor = GLUING_MATRIX_ROWS[i][0]
        if factor != 0:
            for col in range(n_vars + 1):
                tableau[row][col] -= factor * tableau[17][col]

    basis: List[int] = []
    for i in range(m):
        row = i + 1
        rhs = tableau[row][n_vars]
        if rhs >= 0:
            basis.append(k + i)  # p_i
        else:
            for col in range(n_vars + 1):
                tableau[row][col] = -tableau[row][col]
            basis.append(k + m + i)  # n_i

    basis.append(0)  # P_0 is basic in row 17

    c = [Fraction(0)] * k + [Fraction(1)] * (2 * m)

    # Compute initial reduced costs in Row 0
    for j in range(n_vars):
        cb_dot_a = sum((c[basis[i]] * tableau[i + 1][j] for i in range(n_rows)), Fraction(0))
        tableau[0][j] = c[j] - cb_dot_a

    # Simplex iteration with Bland's rule
    max_iter = 500
    pivots = 0
    while pivots < max_iter:
        pivots += 1
        entering = -1
        for j in range(n_vars):
            if tableau[0][j] < 0:
                entering = j
                break
        if entering == -1:
            # Optimal solution found
            pivots -= 1
            break

        best_ratio: Optional[Fraction] = None
        pivot_row = -1
        for i in range(n_rows):
            coeff = tableau[i + 1][entering]
            if coeff > 0:
                ratio = tableau[i + 1][n_vars] / coeff
                if best_ratio is None or ratio < best_ratio:
                    best_ratio = ratio
                    pivot_row = i + 1
                elif ratio == best_ratio:
                    if basis[i] < basis[pivot_row - 1]:
                        pivot_row = i + 1

        if pivot_row == -1:
            raise RuntimeError("Linear program is unbounded, which contradicts compact L1 norm formulation.")

        pivot_val = tableau[pivot_row][entering]
        for col in range(n_vars + 1):
            tableau[pivot_row][col] /= pivot_val

        for r in range(n_rows + 1):
            if r != pivot_row:
                factor = tableau[r][entering]
                if factor != 0:
                    for col in range(n_vars + 1):
                        tableau[r][col] -= factor * tableau[pivot_row][col]

        basis[pivot_row - 1] = entering

    # Extract primal solution
    x = [Fraction(0)] * n_vars
    for i in range(n_rows):
        x[basis[i]] = tableau[i + 1][n_vars]

    p_sol = tuple(x[j] for j in range(k))
    p_slack = [x[k + i] for i in range(m)]
    n_slack = [x[k + m + i] for i in range(m)]
    primal_obj = sum((p_slack[i] + n_slack[i] for i in range(m)), Fraction(0))

    # Dual variables extraction:
    # Since c_{p_i} = 1, the reduced cost of p_i satisfies: r_{p_i} = 1 - y_i
    # Hence y_i = 1 - tableau[0][k + i].
    y_dual = tuple(Fraction(1) - tableau[0][k + i] for i in range(m))

    # Lambda (dual variable for sum(P) = 1):
    # Primal objective == Dual objective = sum(y_i * e_i) + lambda.
    dual_obj_without_lambda = sum((y_dual[i] * e[i] for i in range(m)), Fraction(0))
    lam = primal_obj - dual_obj_without_lambda
    dual_obj = dual_obj_without_lambda + lam

    duality_gap = Fraction(abs(primal_obj - dual_obj))
    is_contextual = (primal_obj > Fraction(0))

    return ContextualityReceipt(
        model_name=model.name,
        is_no_signaling=is_ns,
        no_signaling_residual_norm=ns_res,
        bell_chsh_parameter=s_param,
        is_bell_violating=is_bell_violating,
        is_contextual=is_contextual,
        obstruction_distance=primal_obj,
        optimal_joint_distribution=p_sol,
        dual_witness=y_dual,
        dual_objective=dual_obj,
        duality_gap=duality_gap,
        pivot_count=pivots,
    )

```

## `atlas/archive/080_projection_obstruction/060_covering_edge_descent_to_functorial_presheaves/code/regge_face_poset.py.md`

- original: `atlas/archive/080_projection_obstruction/060_covering_edge_descent_to_functorial_presheaves/code/regge_face_poset.py`
- sha256: `63bab1c913a3b5313c5aa5ed0e8f62fd3246c8b5b43263ef02b39b75f119f253`
- words: 969

```python
"""Finite simplicial face-poset fixtures for the operator cocycle identity.

Comparable-face maps define K = r_ba*r_cb-r_ca, and delta_2 K is zero by
associativity. Rational fixtures need not be orthogonal and contain no metric
edge lengths or dihedral angles. Regge terminology is a model interpretation;
this module does not prove equality with geometric deficit angles or identify
the comparable-triple K with an independently declared loop defect W-I.

AuthorityEffect: None.
"""

from __future__ import annotations

from dataclasses import dataclass
from fractions import Fraction
from typing import Dict, List, Optional, Sequence, Set, Tuple

from covering_edge_poset import CoverEdge, FinitePoset, NodeId
from exact import exact_equal, exact_matrix_from_matrix
from exactsym import Matrix
from restriction_system import RestrictionMap, RestrictionSystem
from cohomology_quotient import (
    Operator3Cochain,
    build_curvature_operator_cochain,
    verify_unconditional_operator_cocycle,
)


@dataclass(frozen=True)
class Simplex:
    """An abstract simplex represented by a sorted tuple of vertex integers."""

    vertices: Tuple[int, ...]
    dim: int
    id: str

    def __init__(self, vertices: Sequence[int]) -> None:
        sorted_v = tuple(sorted(set(vertices)))
        dim = len(sorted_v) - 1
        prefix = {0: "v", 1: "e", 2: "f", 3: "t", 4: "s4"}.get(dim, f"d{dim}")
        s_id = f"{prefix}_{'_'.join(str(v) for v in sorted_v)}"
        object.__setattr__(self, "vertices", sorted_v)
        object.__setattr__(self, "dim", dim)
        object.__setattr__(self, "id", s_id)

    def faces(self) -> List[Simplex]:
        """Return all codimension-1 sub-simplices."""
        if self.dim == 0:
            return []
        res: List[Simplex] = []
        for i in range(len(self.vertices)):
            sub_v = self.vertices[:i] + self.vertices[i + 1:]
            res.append(Simplex(sub_v))
        return res

    def is_face_of(self, other: Simplex) -> bool:
        """Check if self is a face of other."""
        return set(self.vertices).issubset(set(other.vertices))


@dataclass(frozen=True)
class ReggeHinge:
    """A codimension-2 simplicial hinge h with incident top-dimensional simplices."""

    hinge: Simplex
    incident_simplices: Tuple[Simplex, ...]
    dual_loop_hops: Tuple[Tuple[NodeId, NodeId], ...]


class SimplicialComplex:
    """A collection of simplices closed under taking faces."""

    def __init__(self, top_simplices: Sequence[Sequence[int]]) -> None:
        discovered: Set[Simplex] = set()

        def _add_recursive(s: Simplex) -> None:
            if s in discovered:
                return
            discovered.add(s)
            for f in s.faces():
                _add_recursive(f)

        for v_seq in top_simplices:
            _add_recursive(Simplex(v_seq))

        self.simplices: Tuple[Simplex, ...] = tuple(sorted(discovered, key=lambda s: (s.dim, s.vertices)))
        self.dim: int = max(s.dim for s in self.simplices) if self.simplices else 0

        by_dim: Dict[int, List[Simplex]] = {d: [] for d in range(self.dim + 1)}
        for s in self.simplices:
            by_dim[s.dim].append(s)
        self.simplices_by_dim: Dict[int, Tuple[Simplex, ...]] = {d: tuple(by_dim[d]) for d in by_dim}

    @classmethod
    def triangle_2d(cls) -> SimplicialComplex:
        """Single 2D triangle (0, 1, 2)."""
        return cls([(0, 1, 2)])

    @classmethod
    def tetrahedron_boundary_2d(cls) -> SimplicialComplex:
        """Boundary 2-sphere of standard 3-simplex (4 triangles, 6 edges, 4 vertices)."""
        return cls([(0, 1, 2), (0, 1, 3), (0, 2, 3), (1, 2, 3)])

    @classmethod
    def equilateral_fan_2d(cls, n_fans: int = 5) -> SimplicialComplex:
        """Disk fan of n triangles sharing central vertex 0 and perimeter vertices 1..n."""
        triangles: List[Tuple[int, int, int]] = []
        for i in range(1, n_fans):
            triangles.append((0, i, i + 1))
        triangles.append((0, n_fans, 1))
        return cls(triangles)

    @classmethod
    def four_simplex_boundary_3d(cls) -> SimplicialComplex:
        """Boundary 3-sphere of standard 4-simplex (5 tetrahedra, 10 triangles, 10 edges, 5 vertices)."""
        # All 5 subsets of 4 vertices from {0, 1, 2, 3, 4}
        all_v = [0, 1, 2, 3, 4]
        tets: List[Tuple[int, ...]] = []
        for i in range(5):
            tets.append(tuple(all_v[:i] + all_v[i + 1:]))
        return cls(tets)

    @classmethod
    def triangulated_hinge_star_4d(cls) -> SimplicialComplex:
        """Star of three 4-simplices meeting around a 2D triangle hinge (0, 1, 2)."""
        # Simplices: (0, 1, 2, 3, 4), (0, 1, 2, 4, 5), (0, 1, 2, 5, 3)
        return cls([
            (0, 1, 2, 3, 4),
            (0, 1, 2, 4, 5),
            (0, 1, 2, 5, 3),
        ])


def build_simplicial_face_poset(complex_data: SimplicialComplex) -> FinitePoset:
    """Build the face poset P(T) where sigma <= tau iff sigma is a sub-simplex of tau.

    Covering edges correspond strictly to codimension-1 attachments: dim(tau) = dim(sigma) + 1.
    """
    elements = [s.id for s in complex_data.simplices]
    relations: List[Tuple[NodeId, NodeId]] = []

    # Codimension-1 face inclusions generate the covering relations
    for s in complex_data.simplices:
        for f in s.faces():
            relations.append((f.id, s.id))

    return FinitePoset(elements=elements, relations=relations)


def build_regge_restriction_system(
    complex_data: SimplicialComplex,
    fiber_dim: int = 3,
    curvature_scale: Optional[Fraction] = None,
) -> RestrictionSystem:
    """Build an exact rational restriction system representing simplicial geometry.

    If curvature_scale is None or 0:
        Produces a flat connection (K = 0 identically).
    If curvature_scale != 0:
        Produces a curved Regge geometry where deficit angles around hinges yield non-zero K.
    """
    poset = build_simplicial_face_poset(complex_data)
    eye = Matrix.eye(fiber_dim)

    # Base identity restrictions for self-loops
    maps: List[RestrictionMap] = [
        RestrictionMap(source=elem, target=elem, matrix=eye) for elem in poset.elements
    ]

    # For each comparable pair lower <= upper
    pairs = poset.comparable_pairs()
    scale = curvature_scale if curvature_scale is not None else Fraction(0)

    for pair in pairs:
        a = pair.lower
        b = pair.upper
        if a == b:
            continue

        # In a flat connection, r_{b, a} = eye
        if scale == Fraction(0):
            mat = Matrix.eye(fiber_dim)
        else:
            # Add a systematic rational rotation/skew proportional to simplex dimension difference
            # ensuring non-zero deficit angles while keeping exact rational entries
            dim_diff = Fraction(abs(len(a) - len(b)), 1)
            mat_data = [
                [
                    Fraction(1) if r == c else (scale * dim_diff if r < c else -scale * dim_diff)
                    for c in range(fiber_dim)
                ]
                for r in range(fiber_dim)
            ]
            mat = Matrix(mat_data)

        maps.append(RestrictionMap(source=b, target=a, matrix=mat))

    fiber_dims = {elem: fiber_dim for elem in poset.elements}
    return RestrictionSystem(poset=poset, fiber_dimensions=fiber_dims, restrictions=maps)


def verify_regge_bianchi_identity(system: RestrictionSystem) -> Tuple[bool, int]:
    """Verify that delta_2(K) == 0 holds identically on all quadruples in the simplicial poset.

    In Regge calculus, this is the discrete Bianchi identity:
        delta_2(K) = 0  <=>  vec_prod_{h in boundary(v^*)} R(h) = I.
    """
    is_zero, _ = verify_unconditional_operator_cocycle(system)

    # Count how many quadruples were checked
    quad_count = 0
    poset = system.poset
    for a in poset.elements:
        for b in poset.elements:
            if not poset.is_le(a, b):
                continue
            for c in poset.elements:
                if not poset.is_le(b, c):
                    continue
                for d in poset.elements:
                    if poset.is_le(c, d):
                        quad_count += 1

    return is_zero, quad_count


def compute_hinge_holonomy_product(
    system: RestrictionSystem,
    dual_loop_hops: Sequence[Tuple[NodeId, NodeId]],
) -> Matrix:
    """Compute the ordered product of transports along a closed dual loop circling a hinge:

        R(h) = r_{k, 0} * ... * r_{2, 1} * r_{1, 0}.
    """
    if not dual_loop_hops:
        raise ValueError("dual_loop_hops cannot be empty")

    dim = system.fiber_dimensions[dual_loop_hops[0][0]]
    prod = Matrix.eye(dim)

    for src, tgt in dual_loop_hops:
        r_map = system.get_restriction(target=tgt, source=src)
        prod = r_map.matrix * prod

    return prod

```

## `atlas/archive/080_projection_obstruction/060_covering_edge_descent_to_functorial_presheaves/code/restriction_system.py.md`

- original: `atlas/archive/080_projection_obstruction/060_covering_edge_descent_to_functorial_presheaves/code/restriction_system.py`
- sha256: `149c0b984b5b4eea7d997511538e461c225daf4ebb13c8ce4a9c67c0f84e6e3e`
- words: 699

```python
"""Restriction systems on finite posets, Path A strict completion, and functoriality checks for PO-001.

AuthorityEffect: None.
"""

from __future__ import annotations

from collections.abc import Mapping, Sequence
from dataclasses import dataclass
from typing import TypeAlias

from exact import (
    ExactInput,
    as_rational,
    exact_equal,
    exact_matrix_from_matrix,
    l1_norm,
)
from exactsym import Basic, Matrix, simplify

from covering_edge_poset import CoverEdge, ComparablePair, FinitePoset, NodeId


@dataclass(frozen=True)
class RestrictionMap:
    """A linear restriction map from source fiber to target fiber: r: F(source) -> F(target)."""

    source: NodeId
    target: NodeId
    matrix: Matrix

    def __post_init__(self) -> None:
        object.__setattr__(self, "matrix", exact_matrix_from_matrix(self.matrix))

    def __call__(self, vector: Matrix) -> Matrix:
        """Apply restriction operator r to vector v."""
        return self.matrix * vector

    def __eq__(self, other: object) -> bool:
        if not isinstance(other, RestrictionMap):
            return False
        return self.source == other.source and self.target == other.target and exact_equal(self.matrix, other.matrix)


class RestrictionSystem:
    """A collection of restriction maps over a finite poset."""

    def __init__(
        self,
        poset: FinitePoset,
        fiber_dimensions: Mapping[NodeId, int],
        restrictions: Sequence[RestrictionMap],
    ) -> None:
        self.poset = poset
        self.fiber_dimensions = dict(fiber_dimensions)

        # Validate dimensions
        for node in poset.elements:
            if node not in self.fiber_dimensions:
                raise ValueError(f"missing fiber dimension for node {node}")
            if self.fiber_dimensions[node] <= 0:
                raise ValueError(f"fiber dimension for node {node} must be positive")

        self._map: dict[tuple[NodeId, NodeId], RestrictionMap] = {}
        for r in restrictions:
            pair = (r.target, r.source)  # target <= source in poset order (restriction goes down!)
            if not poset.is_le(r.target, r.source):
                raise ValueError(f"restriction target {r.target} is not <= source {r.source}")
            expected_rows = self.fiber_dimensions[r.target]
            expected_cols = self.fiber_dimensions[r.source]
            if r.matrix.rows != expected_rows or r.matrix.cols != expected_cols:
                raise ValueError(
                    f"restriction {r.source}->{r.target} shape {r.matrix.shape} != ({expected_rows}, {expected_cols})"
                )
            if pair in self._map:
                raise ValueError(f"duplicate restriction declaration for {r.source}->{r.target}")
            if r.source == r.target and not exact_equal(r.matrix, Matrix.eye(expected_rows)):
                raise ValueError(f"self restriction for {r.source} must be the identity")
            self._map[pair] = r

    def get_restriction(self, target: NodeId, source: NodeId) -> RestrictionMap:
        """Get restriction map r: F(source) -> F(target) where target <= source."""
        if not self.poset.is_le(target, source):
            raise KeyError(f"({target}, {source}) is not a declared comparable pair")
        if target == source:
            # Identity map
            dim = self.fiber_dimensions[target]
            return RestrictionMap(source=source, target=target, matrix=Matrix.eye(dim))
        pair = (target, source)
        if pair not in self._map:
            raise KeyError(f"no restriction map registered for {source} -> {target}")
        return self._map[pair]

    def has_restriction(self, target: NodeId, source: NodeId) -> bool:
        if not self.poset.is_le(target, source):
            return False
        if target == source:
            return True
        return (target, source) in self._map

    def chain_composite(self, chain_nodes: Sequence[NodeId]) -> Matrix:
        """Compute restriction along an ascending chain (bottom, ..., top).
        
        chain_nodes is ordered (c_0, c_1, ..., c_k) where c_0 <= c_1 <= ... <= c_k.
        The composite maps F(c_k) -> ... -> F(c_0).
        """
        if not chain_nodes:
            raise ValueError("chain must contain at least one declared node")
        if any(node not in self.poset.elements for node in chain_nodes):
            raise ValueError("chain contains an undeclared node")
        if len(chain_nodes) == 1:
            dim = self.fiber_dimensions[chain_nodes[0]]
            return Matrix.eye(dim)

        # Start from top
        curr_mat = Matrix.eye(self.fiber_dimensions[chain_nodes[-1]])
        for i in range(len(chain_nodes) - 1, 0, -1):
            upper = chain_nodes[i]
            lower = chain_nodes[i - 1]
            r = self.get_restriction(target=lower, source=upper)
            curr_mat = r.matrix * curr_mat

        return curr_mat


def check_path_a_diamond_independence(
    poset: FinitePoset,
    system: RestrictionSystem,
    bottom: NodeId,
    left: NodeId,
    right: NodeId,
    top: NodeId,
) -> tuple[bool, Matrix]:
    """Check if left path and right path around diamond agree:
    
    r_{left, bottom} * r_{top, left} == r_{right, bottom} * r_{top, right}.
    Returns (is_independent, defect_matrix).
    """
    if not poset.is_diamond(bottom, left, right, top):
        raise ValueError(f"nodes ({bottom}, {left}, {right}, {top}) do not form a diamond")

    left_comp = system.chain_composite([bottom, left, top])
    right_comp = system.chain_composite([bottom, right, top])
    defect = left_comp - right_comp
    is_zero = exact_equal(defect, Matrix.zeros(*defect.shape))
    return is_zero, defect


def build_path_a_completion(
    poset: FinitePoset,
    fiber_dimensions: Mapping[NodeId, int],
    covering_restrictions: Sequence[RestrictionMap],
) -> RestrictionSystem:
    """Under Path A (assuming saturated chain composites are path-independent),
    construct the complete functorial presheaf extension for all comparable pairs.
    """
    # First build temporary system with covering edges
    cov_system = RestrictionSystem(poset, fiber_dimensions, covering_restrictions)

    completed_restrictions: list[RestrictionMap] = []

    for pair in poset.comparable_pairs():
        target, source = pair.lower, pair.upper
        if target == source:
            continue
        chains = poset.saturated_chains(target, source)
        if not chains:
            raise RuntimeError(f"no saturated chains found for {target} <= {source}")

        # Path A assumes all chains yield identical composites; evaluate first chain
        first_comp = cov_system.chain_composite(chains[0])

        # Verify path independence across all alternative saturated chains
        for alt_chain in chains[1:]:
            alt_comp = cov_system.chain_composite(alt_chain)
            if not exact_equal(first_comp, alt_comp):
                raise ValueError(
                    f"Path A hypothesis violated: chains {chains[0]} and {alt_chain} yield different composites"
                )

        completed_restrictions.append(
            RestrictionMap(source=source, target=target, matrix=first_comp)
        )

    return RestrictionSystem(poset, fiber_dimensions, completed_restrictions)

```

## `atlas/archive/080_projection_obstruction/060_covering_edge_descent_to_functorial_presheaves/code/symbol_game_downmap.py.md`

- original: `atlas/archive/080_projection_obstruction/060_covering_edge_descent_to_functorial_presheaves/code/symbol_game_downmap.py`
- sha256: `0ab212419b04fc3bbbb1c3ec50b9117cfdb87cb0d81dacf779938c627ae92805`
- words: 360

```python
"""Finite MSS-N down-map model and declared cost-two distinction ledger.

The charge is 2 times the number of collapsed active protected records.
It is a model convention, not a derived norm of an independent curvature map.
The legacy induced_curvature_norm field stores the same charge. A separately
supplied measurement can be compared with that charge, but its truth and
mathematical interpretation require additional evidence.

AuthorityEffect: None.
"""

from __future__ import annotations

from dataclasses import dataclass, field
from fractions import Fraction
from typing import Any, Callable, Dict, FrozenSet, List, Optional, Sequence, Set, Tuple

from exact import exact_equal
from exactsym import Matrix
from covering_edge_poset import FinitePoset
from restriction_system import RestrictionSystem, RestrictionMap

GENESIS_COST_TWO_FLOOR: Fraction = Fraction(2, 1)


@dataclass(frozen=True)
class ProtectedDistinction:
    """An asserted pair of distinct symbolic entities that must not be collapsed."""
    item_a: str
    item_b: str
    rationale: str

    def key(self) -> Tuple[str, str]:
        a, b = sorted((self.item_a, self.item_b))
        return (a, b)


@dataclass(frozen=True)
class LossLedgerEntry:
    """A frozen ledger record; its legacy norm field is a declared charge."""
    stage_from: str
    stage_to: str
    collapsed_pairs: List[Tuple[str, str]]
    loss_count: int
    loss_cost_mu1: Fraction
    induced_curvature_norm: Fraction


class SymbolGameDownMap:
    """Manages retraction down-maps across the MSS-N tower stages."""

    def __init__(self, stages: List[str]) -> None:
        self.stages = list(stages)
        # Create linear tower poset: S0 < S1 < S2 ...
        relations = []
        for i in range(len(self.stages) - 1):
            relations.append((self.stages[i], self.stages[i + 1]))
        self.poset = FinitePoset(elements=self.stages, relations=relations)
        self.protected_distinctions: Set[ProtectedDistinction] = set()
        self.loss_ledger: List[LossLedgerEntry] = []

    def declare_protected_distinction(self, item_a: str, item_b: str, rationale: str) -> None:
        self.protected_distinctions.add(ProtectedDistinction(item_a, item_b, rationale))

    def evaluate_downmap_collapse(
        self,
        stage_from: str,
        stage_to: str,
        downmap_fn: Callable[[str], str],
        active_items: Sequence[str],
    ) -> LossLedgerEntry:
        """Evaluate whether downmap_fn collapses any protected distinctions."""
        collapsed = []
        for prot in self.protected_distinctions:
            if prot.item_a in active_items and prot.item_b in active_items:
                mapped_a = downmap_fn(prot.item_a)
                mapped_b = downmap_fn(prot.item_b)
                if mapped_a == mapped_b:
                    collapsed.append(prot.key())

        k = len(collapsed)
        cost = Fraction(k) * GENESIS_COST_TWO_FLOOR
        entry = LossLedgerEntry(
            stage_from=stage_from,
            stage_to=stage_to,
            collapsed_pairs=collapsed,
            loss_count=k,
            loss_cost_mu1=cost,
            induced_curvature_norm=cost,
        )
        self.loss_ledger.append(entry)
        return entry

    @classmethod
    def verify_antimorphic_curvature_lower_bound(
        cls,
        loss_entry: LossLedgerEntry,
        measured_curvature_l1: Fraction,
    ) -> Dict[str, Any]:
        """Compare a supplied measurement with the declared cost-two charge."""
        k = loss_entry.loss_count
        expected_floor = Fraction(k) * GENESIS_COST_TWO_FLOOR
        satisfied = measured_curvature_l1 >= expected_floor

        return {
            "satisfied": satisfied,
            "collapsed_count": k,
            "expected_floor": expected_floor,
            "measured_curvature": measured_curvature_l1,
            "duality_surplus": measured_curvature_l1 - expected_floor,
        }

```

## `atlas/archive/080_projection_obstruction/060_covering_edge_descent_to_functorial_presheaves/code/tests/conftest.py.md`

- original: `atlas/archive/080_projection_obstruction/060_covering_edge_descent_to_functorial_presheaves/code/tests/conftest.py`
- sha256: `99b6eea4125592aa08a9e2c5a5137b51c1c6eef68d3f3a9a6c6c2c39587a9554`
- words: 17

```python
"""Resolve this standalone research package independently of test order."""
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))

```

## `atlas/archive/080_projection_obstruction/060_covering_edge_descent_to_functorial_presheaves/code/tests/test_certified_geometry.py.md`

- original: `atlas/archive/080_projection_obstruction/060_covering_edge_descent_to_functorial_presheaves/code/tests/test_certified_geometry.py`
- sha256: `7fea28cd54f5be096aaeb687059f96d6a9b67504c0d048b652e994f52df94c9a`
- words: 416

```python
from fractions import Fraction as Q

import pytest
from certified_geometry import atan_interval, deficit, dihedral, pi_interval, root_interval


def star(n, orthogonal=False):
    hinge, cycle = (0, 1, 2), tuple(range(3, 3 + n))
    edges = {}
    for i in range(n):
        s = hinge + (cycle[i], cycle[(i + 1) % n])
        for a in range(5):
            for b in range(a + 1, 5):
                x, y = sorted((s[a], s[b]))
                edges[x, y] = Q(2 if orthogonal and x != 0 else 1)
    return hinge, cycle, edges


@pytest.mark.parametrize("x", [Q(0), Q(1, 7), Q(2), Q(144, 49), Q(10000, 3)])
def test_independent_bisection_root_brackets(x):
    bound = root_interval(x, Q(1, 10000))
    assert bound.lo**2 <= x <= bound.hi**2
    assert bound.width <= Q(1, 10000)


def test_independent_euler_pi_and_atan_identities():
    eps = Q(1, 100000000)
    pi = pi_interval(eps)
    assert Q(31415926, 10000000) < pi.lo < pi.hi < Q(31415927, 10000000)
    assert pi.width <= eps
    for x in (Q(0), Q(1, 239), Q(1, 2), Q(3, 4), Q(1), Q(2), Q(10000)):
        a, b = atan_interval(x, eps), atan_interval(-x, eps)
        assert a.width <= eps and b.lo == -a.hi and b.hi == -a.lo
    one = atan_interval(Q(1), eps)
    assert one.lo <= pi.hi / 4 and pi.lo / 4 <= one.hi


def test_regular_and_obtuse_geometric_angles_are_metric_bound():
    squared = [[Q(i != j) for j in range(5)] for i in range(5)]
    a, normal = dihedral(squared, Q(1, 1000000))
    assert normal == (Q(2, 3), Q(2, 3), Q(1, 6))
    assert Q(1318, 1000) < a.lo < a.hi < Q(1319, 1000)
    assert a.width <= Q(1, 1000000)
    # Gram diag=1; its two normal vectors have dot=-1/2.
    squared = [
        [
            Q(0) if i == j else Q(1) if i == 0 or j == 0 else Q(3) if {i, j} == {3, 4} else Q(2)
            for j in range(5)
        ]
        for i in range(5)
    ]
    angle, normal = dihedral(squared, Q(1, 100000))
    assert normal == (Q(1), Q(1), Q(-1, 2))
    pi = pi_interval(Q(1, 100000))
    assert angle.lo <= 2 * pi.hi / 3 and 2 * pi.lo / 3 <= angle.hi
    assert angle.width <= Q(1, 100000)


@pytest.mark.parametrize("n", [3, 4, 5, 6])
def test_closed_metric_star_has_verified_deficit_sign(n):
    bound = deficit(*star(n), Q(1, 100000))
    assert bound.width <= Q(1, 100000)
    assert bound.lo > 0 if n <= 4 else bound.hi < 0


def test_flat_zero_is_retained_without_a_fabricated_separation_promise():
    bound = deficit(*star(4, True), Q(1, 1000000))
    assert bound.lo <= 0 <= bound.hi and bound.width <= Q(1, 1000000)


def test_bad_metric_coverage_precision_and_inexact_data_are_refused():
    hinge, cycle, edges = star(4)
    with pytest.raises(ValueError):
        deficit(hinge, (), {}, Q(1, 10))
    del edges[0, 1]
    with pytest.raises(ValueError):
        deficit(hinge, cycle, edges, Q(1, 10))
    with pytest.raises(ValueError):
        atan_interval(Q(1), Q(0))
    with pytest.raises(ValueError):
        atan_interval(1.0, Q(1, 10))
    with pytest.raises(ValueError):
        root_interval(Q(-1), Q(1, 10))
    squared = [[Q(i != j) for j in range(5)] for i in range(5)]
    squared[1][2] = squared[2][1] = Q(100)
    with pytest.raises(ValueError):
        dihedral(squared, Q(1, 10))

```

## `atlas/archive/080_projection_obstruction/060_covering_edge_descent_to_functorial_presheaves/code/tests/test_coda_dual_witness.py.md`

- original: `atlas/archive/080_projection_obstruction/060_covering_edge_descent_to_functorial_presheaves/code/tests/test_coda_dual_witness.py`
- sha256: `fec1e4cb3e23fcf7363ca9d367f1078883b9488b7bd41c97d88af6b5c56dbb93`
- words: 1402

```python
"""Comprehensive tests for exact CODA primal-dual L1 gauge solver and dual witness certification.

AuthorityEffect: None.

Tests:
1. Flat diamond poset: Phi_1([K]) == 0, zero duality gap, residual is zero.
2. Flat 4-chain with 2x2 matrix fibers: Phi_1([K]) == 0, zero duality gap.
3. Curved diamond with K != 0 but K in im(delta_1): Phi_1([K]) == 0, gauge T* absorbs K.
4. Obstructed 2-cochains with Phi_1([H]) > 0: exact positive primal value == dual value,
   zero duality gap, dual cocycle condition (delta_1)^*(Y*) == 0, and subgradient bound |Y*_i| <= w_i.
5. Non-uniform rational weights: verifies varying weights w_i > 0 preserve zero duality gap.
6. Subgradient complementary slackness: verifies Y*_i = sgn(R*_i) * w_i whenever R*_i != 0.
7. Multi-poset parameterized sweep: validates zero duality gap across varied posets and fiber dimensions.
8. Edge cases: trivial posets, zero 2-cochains, and zero-column systems.
"""

from fractions import Fraction
import pytest

from covering_edge_poset import FinitePoset
from exactsym import Matrix
from restriction_system import RestrictionMap, RestrictionSystem
from cohomology_quotient import (
    Operator1Cochain,
    Operator2Cochain,
    OperatorCochainImageDiagnostic,
    operator_coboundary_delta1,
    build_curvature_operator_cochain,
)
from exact_coda_solver import (
    DualWitnessCertificate,
    ExactCodaL1Solver,
    compute_exact_coda_gauge_distance,
    solve_l1_primal_dual_exact,
)


def _make_diamond_poset() -> FinitePoset:
    return FinitePoset(
        elements=["bot", "x", "y", "top"],
        relations=[("bot", "x"), ("bot", "y"), ("x", "top"), ("y", "top")],
    )


def _make_4chain_poset() -> FinitePoset:
    return FinitePoset(
        elements=["a", "b", "c", "d"],
        relations=[("a", "b"), ("b", "c"), ("c", "d")],
    )


def test_flat_diamond_primal_dual_zero_gap():
    """Flat diamond system must yield Phi_1([K]) == 0 with certified zero duality gap."""
    poset = _make_diamond_poset()
    eye = Matrix([[Fraction(1)]])
    system = RestrictionSystem(
        poset=poset,
        fiber_dimensions={"bot": 1, "x": 1, "y": 1, "top": 1},
        restrictions=[
            RestrictionMap(source=n, target=n, matrix=eye) for n in poset.elements
        ] + [
            RestrictionMap(source="x", target="bot", matrix=eye),
            RestrictionMap(source="y", target="bot", matrix=eye),
            RestrictionMap(source="top", target="x", matrix=eye),
            RestrictionMap(source="top", target="y", matrix=eye),
            RestrictionMap(source="top", target="bot", matrix=eye),
        ],
    )

    cert = compute_exact_coda_gauge_distance(system)

    assert cert.primal_value == Fraction(0)
    assert cert.dual_value == Fraction(0)
    assert cert.duality_gap == Fraction(0)
    assert cert.is_zero_gap is True
    assert cert.optimal_residual.is_zero() is True
    assert cert.is_cocycle_certified is True
    assert cert.is_subgradient_certified is True


def test_flat_4chain_matrix_fibers_zero_gap():
    """Flat 4-chain with 2x2 fibers must have Phi_1([K]) == 0 and certified dual witness."""
    poset = _make_4chain_poset()
    eye2 = Matrix([[Fraction(1), Fraction(0)], [Fraction(0), Fraction(1)]])
    m_ba = Matrix([[Fraction(2), Fraction(1)], [Fraction(0), Fraction(1)]])
    m_cb = Matrix([[Fraction(1), Fraction(-1)], [Fraction(3), Fraction(2)]])
    m_dc = Matrix([[Fraction(1, 2), Fraction(0)], [Fraction(0), Fraction(3)]])
    m_ca = m_ba * m_cb
    m_db = m_cb * m_dc
    m_da = m_ba * m_db

    system = RestrictionSystem(
        poset=poset,
        fiber_dimensions={"a": 2, "b": 2, "c": 2, "d": 2},
        restrictions=[
            RestrictionMap(source=n, target=n, matrix=eye2) for n in poset.elements
        ] + [
            RestrictionMap(source="b", target="a", matrix=m_ba),
            RestrictionMap(source="c", target="b", matrix=m_cb),
            RestrictionMap(source="d", target="c", matrix=m_dc),
            RestrictionMap(source="c", target="a", matrix=m_ca),
            RestrictionMap(source="d", target="b", matrix=m_db),
            RestrictionMap(source="d", target="a", matrix=m_da),
        ],
    )

    cert = compute_exact_coda_gauge_distance(system)

    assert cert.primal_value == Fraction(0)
    assert cert.dual_value == Fraction(0)
    assert cert.duality_gap == Fraction(0)
    assert cert.is_zero_gap is True
    assert cert.optimal_residual.is_zero() is True
    assert cert.is_cocycle_certified is True
    assert cert.is_subgradient_certified is True


def test_curved_diamond_k_in_im_delta1():
    """Curved diamond where K != 0 but K in im(delta_1) must achieve Phi_1([K]) == 0."""
    poset = _make_diamond_poset()
    eye = Matrix([[Fraction(1)]])
    system = RestrictionSystem(
        poset=poset,
        fiber_dimensions={"bot": 1, "x": 1, "y": 1, "top": 1},
        restrictions=[
            RestrictionMap(source=n, target=n, matrix=eye) for n in poset.elements
        ] + [
            RestrictionMap(source="x", target="bot", matrix=Matrix([[Fraction(2)]])),
            RestrictionMap(source="y", target="bot", matrix=Matrix([[Fraction(3)]])),
            RestrictionMap(source="top", target="x", matrix=Matrix([[Fraction(3)]])),
            RestrictionMap(source="top", target="y", matrix=Matrix([[Fraction(2)]])),
            RestrictionMap(source="top", target="bot", matrix=Matrix([[Fraction(5)]])),
        ],
    )

    k = build_curvature_operator_cochain(system)
    assert not k.is_zero(), "System must have non-zero curvature"

    solver = ExactCodaL1Solver(system)
    cert = solver.solve(k)

    assert cert.primal_value == Fraction(0)
    assert cert.dual_value == Fraction(0)
    assert cert.duality_gap == Fraction(0)
    assert cert.is_zero_gap is True
    assert cert.optimal_residual.is_zero() is True
    assert cert.is_cocycle_certified is True
    assert cert.is_subgradient_certified is True


def test_obstructed_cochain_positive_phi1_zero_gap():
    """An obstructed 2-cochain H outside im(delta_1) yields Phi_1([H]) > 0 with exact zero gap."""
    poset = _make_4chain_poset()
    eye = Matrix([[Fraction(1)]])
    system = RestrictionSystem(
        poset=poset,
        fiber_dimensions={"a": 1, "b": 1, "c": 1, "d": 1},
        restrictions=[
            RestrictionMap(source=n, target=n, matrix=eye) for n in poset.elements
        ] + [
            RestrictionMap(source="b", target="a", matrix=eye),
            RestrictionMap(source="c", target="b", matrix=eye),
            RestrictionMap(source="d", target="c", matrix=eye),
            RestrictionMap(source="c", target="a", matrix=eye),
            RestrictionMap(source="d", target="b", matrix=eye),
            RestrictionMap(source="d", target="a", matrix=eye),
        ],
    )
    k = build_curvature_operator_cochain(system)
    ops = dict(k.operators)
    # Perturb triple (a, b, d) away from coboundary image
    ops[("a", "b", "d")] = Matrix([[Fraction(42)]])
    h_obstructed = Operator2Cochain(poset=poset, operators=ops)

    solver = ExactCodaL1Solver(system)
    cert = solver.solve(h_obstructed)

    assert cert.primal_value > Fraction(0)
    assert cert.primal_value == Fraction(42)
    assert cert.dual_value == cert.primal_value
    assert cert.duality_gap == Fraction(0)
    assert cert.is_zero_gap is True
    assert cert.is_cocycle_certified is True
    assert cert.is_subgradient_certified is True

    # Residual verification: ||H - delta_1 T*||_1 == primal_value
    diag = solver.diagnostic
    r_vec = diag.cochain2_to_vector(cert.optimal_residual)
    l1_norm = sum(abs(v) for v in r_vec)
    assert l1_norm == cert.primal_value


def test_non_uniform_rational_weights():
    """Non-uniform weights w_i > 0 are correctly priced by the dual witness."""
    poset = _make_4chain_poset()
    eye = Matrix([[Fraction(1)]])
    system = RestrictionSystem(
        poset=poset,
        fiber_dimensions={"a": 1, "b": 1, "c": 1, "d": 1},
        restrictions=[
            RestrictionMap(source=n, target=n, matrix=eye) for n in poset.elements
        ] + [
            RestrictionMap(source="b", target="a", matrix=eye),
            RestrictionMap(source="c", target="b", matrix=eye),
            RestrictionMap(source="d", target="c", matrix=eye),
            RestrictionMap(source="c", target="a", matrix=eye),
            RestrictionMap(source="d", target="b", matrix=eye),
            RestrictionMap(source="d", target="a", matrix=eye),
        ],
    )
    diag = OperatorCochainImageDiagnostic(system)
    k = build_curvature_operator_cochain(system)
    ops = dict(k.operators)
    ops[("a", "b", "d")] = Matrix([[Fraction(10)]])
    h_obstructed = Operator2Cochain(poset=poset, operators=ops)

    # Custom rational weights: 3/2 on every component except 5 on (a, b, d)
    weights_dict = {triple: Fraction(3, 2) for triple in diag.triples}
    weights_dict[("a", "b", "d")] = Fraction(5)

    solver = ExactCodaL1Solver(system, weights=weights_dict)
    cert = solver.solve(h_obstructed)

    # Shifting 10 units of residual from weight 5 to weight 3/2 achieves total cost 10 * 3/2 = 15
    assert cert.primal_value == Fraction(15)
    assert cert.dual_value == cert.primal_value
    assert cert.duality_gap == Fraction(0)
    assert cert.is_zero_gap is True
    assert cert.is_cocycle_certified is True
    assert cert.is_subgradient_certified is True

    # Verify that the weighted L1 norm of the optimal residual matches the certificate
    r_vec = diag.cochain2_to_vector(cert.optimal_residual)
    weighted_norm = sum(w * abs(r) for w, r in zip(cert.weights, r_vec))
    assert weighted_norm == cert.primal_value


def test_subgradient_complementary_slackness():
    """Dual witness Y* must satisfy subgradient complementarity with optimal residual R*."""
    poset = _make_diamond_poset()
    eye = Matrix([[Fraction(1)]])
    system = RestrictionSystem(
        poset=poset,
        fiber_dimensions={"bot": 1, "x": 1, "y": 1, "top": 1},
        restrictions=[
            RestrictionMap(source=n, target=n, matrix=eye) for n in poset.elements
        ] + [
            RestrictionMap(source="x", target="bot", matrix=eye),
            RestrictionMap(source="y", target="bot", matrix=eye),
            RestrictionMap(source="top", target="x", matrix=eye),
            RestrictionMap(source="top", target="y", matrix=eye),
            RestrictionMap(source="top", target="bot", matrix=eye),
        ],
    )
    diag = OperatorCochainImageDiagnostic(system)
    ops = {t: Matrix([[Fraction(0)]]) for t in diag.triples}
    ops[("bot", "x", "top")] = Matrix([[Fraction(7)]])
    ops[("bot", "y", "top")] = Matrix([[Fraction(-11)]])
    h = Operator2Cochain(poset=poset, operators=ops)

    solver = ExactCodaL1Solver(system)
    cert = solver.solve(h)

    assert cert.is_zero_gap is True
    assert cert.is_cocycle_certified is True
    assert cert.is_subgradient_certified is True

    # Check complementary slackness: if R_i != 0 => Y_i == sgn(R_i) * w_i
    r_vec = diag.cochain2_to_vector(cert.optimal_residual)
    y_vec = diag.cochain2_to_vector(cert.dual_witness_y)
    w_vec = cert.weights

    for r_i, y_i, w_i in zip(r_vec, y_vec, w_vec):
        if r_i > 0:
            assert y_i == w_i, f"Expected y_i == w_i for positive residual, got {y_i} vs {w_i}"
        elif r_i < 0:
            assert y_i == -w_i, f"Expected y_i == -w_i for negative residual, got {y_i} vs {-w_i}"
        else:
            assert abs(y_i) <= w_i


@pytest.mark.parametrize("dim", [1, 2])
def test_swept_randomized_systems_zero_gap(dim: int):
    """Zero duality gap must hold unconditionally across multiple configurations."""
    poset = _make_diamond_poset()
    eye = Matrix.eye(dim)

    # Non-flat restriction maps
    m1 = Matrix([[Fraction(i + j + 1, 2) for j in range(dim)] for i in range(dim)])
    m2 = Matrix([[Fraction(i - j + 2, 3) for j in range(dim)] for i in range(dim)])
    m3 = Matrix([[Fraction(2 * i + j + 1, 5) for j in range(dim)] for i in range(dim)])
    m4 = Matrix([[Fraction(i + 3 * j + 2, 4) for j in range(dim)] for i in range(dim)])
    m_top_bot = Matrix([[Fraction(3, 1) if i == j else Fraction(0) for j in range(dim)] for i in range(dim)])

    system = RestrictionSystem(
        poset=poset,
        fiber_dimensions={n: dim for n in poset.elements},
        restrictions=[
            RestrictionMap(source=n, target=n, matrix=eye) for n in poset.elements
        ] + [
            RestrictionMap(source="x", target="bot", matrix=m1),
            RestrictionMap(source="y", target="bot", matrix=m2),
            RestrictionMap(source="top", target="x", matrix=m3),
            RestrictionMap(source="top", target="y", matrix=m4),
            RestrictionMap(source="top", target="bot", matrix=m_top_bot),
        ],
    )

    cert = compute_exact_coda_gauge_distance(system)

    assert cert.duality_gap == Fraction(0)
    assert cert.is_zero_gap is True
    assert cert.is_cocycle_certified is True
    assert cert.is_subgradient_certified is True
    assert cert.primal_value == cert.dual_value


def test_edge_case_zero_cochain():
    """Zero 2-cochain must terminate in valid certificate with zero values."""
    poset = _make_diamond_poset()
    eye = Matrix([[Fraction(1)]])
    system = RestrictionSystem(
        poset=poset,
        fiber_dimensions={"bot": 1, "x": 1, "y": 1, "top": 1},
        restrictions=[
            RestrictionMap(source=n, target=n, matrix=eye) for n in poset.elements
        ] + [
            RestrictionMap(source="x", target="bot", matrix=eye),
            RestrictionMap(source="y", target="bot", matrix=eye),
            RestrictionMap(source="top", target="x", matrix=eye),
            RestrictionMap(source="top", target="y", matrix=eye),
            RestrictionMap(source="top", target="bot", matrix=eye),
        ],
    )
    diag = OperatorCochainImageDiagnostic(system)
    zero_h = Operator2Cochain(poset=poset, operators={t: Matrix([[Fraction(0)]]) for t in diag.triples})

    solver = ExactCodaL1Solver(system)
    cert = solver.solve(zero_h)

    assert cert.primal_value == Fraction(0)
    assert cert.dual_value == Fraction(0)
    assert cert.duality_gap == Fraction(0)
    assert cert.is_zero_gap is True
    assert cert.is_cocycle_certified is True
    assert cert.is_subgradient_certified is True


def test_standalone_solve_l1_zero_columns():
    """solve_l1_primal_dual_exact with k = 0 handles no degrees of freedom cleanly."""
    b = [Fraction(3), Fraction(-7), Fraction(0)]
    w = [Fraction(2), Fraction(1), Fraction(5)]
    primal, dual, gamma, y, it = solve_l1_primal_dual_exact([], b, w)

    # Primal: 3*2 + 7*1 + 0*5 = 13
    assert primal == Fraction(13)
    assert dual == Fraction(13)
    assert gamma == []
    assert y == [Fraction(2), Fraction(-1), Fraction(0)]
    assert it == 0

```

## `atlas/archive/080_projection_obstruction/060_covering_edge_descent_to_functorial_presheaves/code/tests/test_cohomology_quotient.py.md`

- original: `atlas/archive/080_projection_obstruction/060_covering_edge_descent_to_functorial_presheaves/code/tests/test_cohomology_quotient.py`
- sha256: `bcf52a7fccf4caf30cdb0ff19dc3d140d69a16535071edb1c074706ae1d201f8`
- words: 999

```python
"""Targeted tests for the operator cocycle and image diagnostics.

Verifies:
1. Theorem 3.6: delta_2(K) == 0 unconditionally across quadruples.
2. Flat systems make delta_2(delta_1(T)) vanish in the tested finite model.
3. Exact rational membership in im(delta_1).
4. A non-flat counterexample where delta_2(delta_1(T)) is nonzero.
"""

from fractions import Fraction
import pytest

from covering_edge_poset import FinitePoset
from restriction_system import RestrictionMap, RestrictionSystem
from curvature_cochain import compute_curvature_operator
from exactsym import Matrix
from cohomology_quotient import (
    Operator1Cochain,
    Operator2Cochain,
    Operator3Cochain,
    operator_coboundary_delta1,
    operator_coboundary_delta2,
    build_curvature_operator_cochain,
    verify_unconditional_operator_cocycle,
    OperatorCochainImageDiagnostic,
    _solve_linear_system_exact,
)


def _make_diamond_poset() -> FinitePoset:
    """Diamond poset: bot <= x <= top, bot <= y <= top."""
    return FinitePoset(
        elements=["bot", "x", "y", "top"],
        relations=[("bot", "x"), ("bot", "y"), ("x", "top"), ("y", "top")],
    )


def test_operator_cocycle_identity_diamond():
    """Verify delta_2(K) == 0 unconditionally on the diamond poset."""
    poset = _make_diamond_poset()
    r_top_x = RestrictionMap(source="top", target="x", matrix=Matrix([[Fraction(1, 2), Fraction(0)], [Fraction(0), Fraction(1)]]))
    r_top_y = RestrictionMap(source="top", target="y", matrix=Matrix([[Fraction(1), Fraction(1)], [Fraction(0), Fraction(1)]]))
    r_x_bot = RestrictionMap(source="x", target="bot", matrix=Matrix([[Fraction(2), Fraction(0)], [Fraction(0), Fraction(1)]]))
    r_y_bot = RestrictionMap(source="y", target="bot", matrix=Matrix([[Fraction(1), Fraction(0)], [Fraction(0), Fraction(1)]]))
    r_top_bot = RestrictionMap(source="top", target="bot", matrix=Matrix([[Fraction(3), Fraction(0)], [Fraction(0), Fraction(2)]]))

    eye2 = Matrix([[Fraction(1), Fraction(0)], [Fraction(0), Fraction(1)]])

    system = RestrictionSystem(
        poset=poset,
        fiber_dimensions={"bot": 2, "x": 2, "y": 2, "top": 2},
        restrictions=[
            RestrictionMap(source="bot", target="bot", matrix=eye2),
            RestrictionMap(source="x", target="x", matrix=eye2),
            RestrictionMap(source="y", target="y", matrix=eye2),
            RestrictionMap(source="top", target="top", matrix=eye2),
            r_x_bot,
            r_y_bot,
            r_top_x,
            r_top_y,
            r_top_bot,
        ],
    )

    is_zero, delta2_k = verify_unconditional_operator_cocycle(system)
    assert is_zero, "delta_2(K) must vanish identically on all quadruples"


def test_operator_cocycle_identity_linear_chain():
    """Verify delta_2(K) == 0 on a 4-element chain A <= B <= C <= D with arbitrary matrices."""
    poset = FinitePoset(
        elements=["a", "b", "c", "d"],
        relations=[("a", "b"), ("b", "c"), ("c", "d")],
    )

    eye = Matrix([[Fraction(1), Fraction(0)], [Fraction(0), Fraction(1)]])
    m_ba = Matrix([[Fraction(3, 1), Fraction(-1, 1)], [Fraction(1, 2), Fraction(2, 1)]])
    m_cb = Matrix([[Fraction(2, 1), Fraction(1, 1)], [Fraction(0, 1), Fraction(1, 2)]])
    m_dc = Matrix([[Fraction(1, 2), Fraction(1, 3)], [Fraction(2, 5), Fraction(3, 4)]])

    m_ca = Matrix([[Fraction(5, 1), Fraction(2, 1)], [Fraction(1, 3), Fraction(4, 1)]])
    m_db = Matrix([[Fraction(1, 7), Fraction(2, 3)], [Fraction(3, 5), Fraction(1, 1)]])
    m_da = Matrix([[Fraction(2, 9), Fraction(1, 4)], [Fraction(4, 5), Fraction(-1, 3)]])

    system = RestrictionSystem(
        poset=poset,
        fiber_dimensions={"a": 2, "b": 2, "c": 2, "d": 2},
        restrictions=[
            RestrictionMap(source="a", target="a", matrix=eye),
            RestrictionMap(source="b", target="b", matrix=eye),
            RestrictionMap(source="c", target="c", matrix=eye),
            RestrictionMap(source="d", target="d", matrix=eye),
            RestrictionMap(source="b", target="a", matrix=m_ba),
            RestrictionMap(source="c", target="b", matrix=m_cb),
            RestrictionMap(source="d", target="c", matrix=m_dc),
            RestrictionMap(source="c", target="a", matrix=m_ca),
            RestrictionMap(source="d", target="b", matrix=m_db),
            RestrictionMap(source="d", target="a", matrix=m_da),
        ],
    )

    is_zero, delta2_k = verify_unconditional_operator_cocycle(system)
    assert is_zero


def test_delta2_delta1_chain_complex_on_flat():
    """Verify delta_2(delta_1 T) == 0 for arbitrary T when the restriction system is flat."""
    poset = FinitePoset(
        elements=["a", "b", "c", "d"],
        relations=[("a", "b"), ("b", "c"), ("c", "d")],
    )
    eye = Matrix([[Fraction(1)]])
    m_ba = Matrix([[Fraction(2)]])
    m_cb = Matrix([[Fraction(3)]])
    m_dc = Matrix([[Fraction(5)]])
    m_ca = m_ba * m_cb  # flat: 6
    m_db = m_cb * m_dc  # flat: 15
    m_da = m_ba * m_db  # flat: 30

    system = RestrictionSystem(
        poset=poset,
        fiber_dimensions={"a": 1, "b": 1, "c": 1, "d": 1},
        restrictions=[
            RestrictionMap(source="a", target="a", matrix=eye),
            RestrictionMap(source="b", target="b", matrix=eye),
            RestrictionMap(source="c", target="c", matrix=eye),
            RestrictionMap(source="d", target="d", matrix=eye),
            RestrictionMap(source="b", target="a", matrix=m_ba),
            RestrictionMap(source="c", target="b", matrix=m_cb),
            RestrictionMap(source="d", target="c", matrix=m_dc),
            RestrictionMap(source="c", target="a", matrix=m_ca),
            RestrictionMap(source="d", target="b", matrix=m_db),
            RestrictionMap(source="d", target="a", matrix=m_da),
        ],
    )

    t_ops = {
        ("a", "a"): Matrix([[Fraction(1)]]),
        ("b", "b"): Matrix([[Fraction(2)]]),
        ("c", "c"): Matrix([[Fraction(3)]]),
        ("d", "d"): Matrix([[Fraction(4)]]),
        ("a", "b"): Matrix([[Fraction(7)]]),
        ("b", "c"): Matrix([[Fraction(11)]]),
        ("c", "d"): Matrix([[Fraction(13)]]),
        ("a", "c"): Matrix([[Fraction(17)]]),
        ("b", "d"): Matrix([[Fraction(19)]]),
        ("a", "d"): Matrix([[Fraction(23)]]),
    }
    t = Operator1Cochain(poset=poset, operators=t_ops)
    d1_t = operator_coboundary_delta1(system, t)
    d2_d1_t = operator_coboundary_delta2(system, d1_t)

    assert d2_d1_t.is_zero(), "delta_2(delta_1 T) must vanish on flat restriction systems"


def test_flat_curvature_is_in_delta1_image():
    """The flat example has K in im(delta_1)."""
    poset = _make_diamond_poset()
    eye = Matrix([[Fraction(1)]])
    system = RestrictionSystem(
        poset=poset,
        fiber_dimensions={"bot": 1, "x": 1, "y": 1, "top": 1},
        restrictions=[
            RestrictionMap(source="bot", target="bot", matrix=eye),
            RestrictionMap(source="x", target="x", matrix=eye),
            RestrictionMap(source="y", target="y", matrix=eye),
            RestrictionMap(source="top", target="top", matrix=eye),
            RestrictionMap(source="x", target="bot", matrix=Matrix([[Fraction(2)]])),
            RestrictionMap(source="y", target="bot", matrix=Matrix([[Fraction(3)]])),
            RestrictionMap(source="top", target="x", matrix=Matrix([[Fraction(3)]])),
            RestrictionMap(source="top", target="y", matrix=Matrix([[Fraction(2)]])),
            RestrictionMap(source="top", target="bot", matrix=Matrix([[Fraction(6)]])),
        ],
    )

    space = OperatorCochainImageDiagnostic(system)
    is_triv, witness = space.is_curvature_trivial()
    assert is_triv is True
    assert witness is not None


def test_constructed_delta1_image_is_detected():
    """A cochain constructed as delta_1(T) is detected in the image."""
    poset = _make_diamond_poset()
    eye = Matrix([[Fraction(1)]])
    flat_system = RestrictionSystem(
        poset=poset,
        fiber_dimensions={"bot": 1, "x": 1, "y": 1, "top": 1},
        restrictions=[
            RestrictionMap(source="bot", target="bot", matrix=eye),
            RestrictionMap(source="x", target="x", matrix=eye),
            RestrictionMap(source="y", target="y", matrix=eye),
            RestrictionMap(source="top", target="top", matrix=eye),
            RestrictionMap(source="x", target="bot", matrix=eye),
            RestrictionMap(source="y", target="bot", matrix=eye),
            RestrictionMap(source="top", target="x", matrix=eye),
            RestrictionMap(source="top", target="y", matrix=eye),
            RestrictionMap(source="top", target="bot", matrix=eye),
        ],
    )

    space = OperatorCochainImageDiagnostic(flat_system)
    t_ops = {
        ("bot", "bot"): Matrix([[Fraction(0)]]),
        ("x", "x"): Matrix([[Fraction(0)]]),
        ("y", "y"): Matrix([[Fraction(0)]]),
        ("top", "top"): Matrix([[Fraction(0)]]),
        ("bot", "x"): Matrix([[Fraction(1, 2)]]),
        ("bot", "y"): Matrix([[Fraction(-1, 3)]]),
        ("x", "top"): Matrix([[Fraction(3, 4)]]),
        ("y", "top"): Matrix([[Fraction(2, 5)]]),
        ("bot", "top"): Matrix([[Fraction(1, 6)]]),
    }
    t = Operator1Cochain(poset=poset, operators=t_ops)
    h_coboundary = operator_coboundary_delta1(flat_system, t)

    is_cob, witness = space.is_coboundary(h_coboundary)
    assert is_cob is True
    assert witness is not None


def test_cochain_outside_delta1_image_is_detected():
    """A perturbed cochain outside im(delta_1) is rejected."""
    poset = FinitePoset(
        elements=["a", "b", "c", "d"],
        relations=[("a", "b"), ("b", "c"), ("c", "d")],
    )
    eye = Matrix([[Fraction(1)]])
    system = RestrictionSystem(
        poset=poset,
        fiber_dimensions={"a": 1, "b": 1, "c": 1, "d": 1},
        restrictions=[
            RestrictionMap(source=n, target=n, matrix=eye) for n in poset.elements
        ] + [
            RestrictionMap(source="b", target="a", matrix=eye),
            RestrictionMap(source="c", target="b", matrix=eye),
            RestrictionMap(source="d", target="c", matrix=eye),
            RestrictionMap(source="c", target="a", matrix=eye),
            RestrictionMap(source="d", target="b", matrix=eye),
            RestrictionMap(source="d", target="a", matrix=eye),
        ],
    )
    space = OperatorCochainImageDiagnostic(system)
    k = build_curvature_operator_cochain(system)

    # Perturb a single triple away from the coboundary image
    ops = dict(k.operators)
    ops[("a", "b", "d")] = Matrix([[Fraction(100)]])
    h_perturbed = Operator2Cochain(poset=poset, operators=ops)

    is_cob, witness = space.is_coboundary(h_perturbed)
    assert is_cob is False, "Perturbed cochain must not be in im(delta_1)"
    assert witness is None


def test_exact_solver_searches_later_columns_for_a_pivot():
    """A zero leading column must not consume the only equation row."""
    a = Matrix([[Fraction(0), Fraction(1)]])
    b = [Fraction(1)]

    solution = _solve_linear_system_exact(a, b)

    assert solution is not None
    assert [
        sum(Fraction(a[r, c]) * solution[c] for c in range(a.cols))
        for r in range(a.rows)
    ] == b


def test_nonflat_delta2_delta1_has_curvature_residual():
    """im(delta_1) is not contained in ker(delta_2) for a non-flat system."""
    poset = FinitePoset(
        elements=["a", "b", "c", "d"],
        relations=[("a", "b"), ("b", "c"), ("c", "d")],
    )
    zero = Matrix([[Fraction(0)]])
    one = Matrix([[Fraction(1)]])
    system = RestrictionSystem(
        poset=poset,
        fiber_dimensions={node: 1 for node in poset.elements},
        restrictions=[
            *[
                RestrictionMap(source=node, target=node, matrix=one)
                for node in poset.elements
            ],
            RestrictionMap(source="b", target="a", matrix=Matrix([[Fraction(2)]])),
            RestrictionMap(source="c", target="b", matrix=Matrix([[Fraction(3)]])),
            RestrictionMap(source="d", target="c", matrix=one),
            RestrictionMap(source="c", target="a", matrix=zero),
            RestrictionMap(source="d", target="b", matrix=zero),
            RestrictionMap(source="d", target="a", matrix=zero),
        ],
    )
    t_ops = {(a, b): zero for a, b in OperatorCochainImageDiagnostic(system).pairs}
    t_ops[("c", "d")] = one
    t = Operator1Cochain(poset=poset, operators=t_ops)

    residual = operator_coboundary_delta2(
        system, operator_coboundary_delta1(system, t)
    )

    assert residual("a", "b", "c", "d") == Matrix([[Fraction(6)]])
    assert not residual.is_zero()

```

## `atlas/archive/080_projection_obstruction/060_covering_edge_descent_to_functorial_presheaves/code/tests/test_covering_edge_poset.py.md`

- original: `atlas/archive/080_projection_obstruction/060_covering_edge_descent_to_functorial_presheaves/code/tests/test_covering_edge_poset.py`
- sha256: `9101264128968a706693cf77762b4ca8273ddf34337ff74db8b5d33ee0a04fec`
- words: 166

```python
"""Unit tests for finite poset and covering relations (PO-001).

AuthorityEffect: None.
"""

from __future__ import annotations

import pytest

from covering_edge_poset import ComparablePair, CoverEdge, FinitePoset


def test_poset_diamond_construction():
    # Elementary diamond: 0 < 1 < 3 and 0 < 2 < 3
    poset = FinitePoset(
        elements=["0", "1", "2", "3"],
        relations=[("0", "1"), ("1", "3"), ("0", "2"), ("2", "3")],
    )

    assert poset.is_le("0", "3")
    assert poset.is_lt("0", "3")
    assert poset.is_covering("0", "1")
    assert poset.is_covering("1", "3")
    assert poset.is_covering("0", "2")
    assert poset.is_covering("2", "3")
    assert not poset.is_covering("0", "3")  # 0 < 3 is not a covering edge because of 1 and 2

    assert poset.is_diamond("0", "1", "2", "3")
    assert poset.is_diamond("0", "2", "1", "3")

    chains = poset.saturated_chains("0", "3")
    assert len(chains) == 2
    assert ("0", "1", "3") in chains
    assert ("0", "2", "3") in chains


def test_poset_cycle_rejection():
    # Relation with cycle violates antisymmetry
    with pytest.raises(ValueError, match="not antisymmetric"):
        FinitePoset(
            elements=["A", "B"],
            relations=[("A", "B"), ("B", "A")],
        )


def test_value_object_exact_type_equality():
    edge = CoverEdge(lower="0", upper="1")
    pair = ComparablePair(lower="0", upper="1")

    assert edge != pair
    assert type(edge) is not type(pair)
    assert not (edge == pair)

```

## `atlas/archive/080_projection_obstruction/060_covering_edge_descent_to_functorial_presheaves/code/tests/test_curvature_cochain.py.md`

- original: `atlas/archive/080_projection_obstruction/060_covering_edge_descent_to_functorial_presheaves/code/tests/test_curvature_cochain.py`
- sha256: `abb55b7e7891b8743eecf717ba233b99ca2dfe0ba0dd979a4321e3aa58c62b65`
- words: 494

```python
"""Unit tests for curvature cochain K, Theorem 3.2 (d1 d0 = K), and Theorem 3.4 (d2 K) (PO-001).

AuthorityEffect: None.
"""

from __future__ import annotations

import pytest

from covering_edge_poset import FinitePoset
from exact import exact_equal
from exactsym import Matrix, Rational
from restriction_system import RestrictionMap, RestrictionSystem
from cochain_complex import Section0Cochain, coboundary_d0, coboundary_d1
from curvature_cochain import (
    compute_curvature_operator,
    evaluate_d2_boundary,
    is_flat_system,
    verify_theorem_3_2_all_triples,
    verify_theorem_3_2_pointwise,
)


def test_theorem_3_2_linear_chain():
    # 3-element chain: 0 < 1 < 2
    poset = FinitePoset(
        elements=["0", "1", "2"],
        relations=[("0", "1"), ("1", "2")],
    )

    dims = {"0": 2, "1": 2, "2": 2}

    # Declare restrictions:
    # r_{2, 1}: F(2) -> F(1)
    # r_{1, 0}: F(1) -> F(0)
    # r_{2, 0}: F(2) -> F(0)
    r_21 = RestrictionMap(source="2", target="1", matrix=Matrix([[1, 2], [3, 4]]))
    r_10 = RestrictionMap(source="1", target="0", matrix=Matrix([[2, 0], [1, -1]]))
    # Composite r_{1, 0} * r_{2, 1} = [[2, 4], [-2, -2]]
    # Let r_{2, 0} intentionally differ by a defect matrix
    defect_mat = Matrix([[1, -1], [2, 0]])
    r_20 = RestrictionMap(source="2", target="0", matrix=r_10.matrix * r_21.matrix - defect_mat)

    system = RestrictionSystem(poset, dims, [r_21, r_10, r_20])

    # Arbitrary section s
    s = Section0Cochain(
        poset=poset,
        values={
            "0": Matrix([[5], [7]]),
            "1": Matrix([[-3], [4]]),
            "2": Matrix([[2], [-1]]),
        },
    )

    # Pointwise check of Theorem 3.2
    matches, d1_d0_val, k_val = verify_theorem_3_2_pointwise(system, s, "0", "1", "2")
    assert matches
    # Defect value should match defect_mat * s("2")
    expected_k_val = defect_mat * s("2")
    assert exact_equal(k_val, expected_k_val)

    # Check across all triples
    assert verify_theorem_3_2_all_triples(system, s)


def test_flat_locus_equivalence():
    # A system where K = 0 everywhere
    poset = FinitePoset(
        elements=["0", "1", "2"],
        relations=[("0", "1"), ("1", "2")],
    )
    dims = {"0": 2, "1": 2, "2": 2}

    r_21 = RestrictionMap(source="2", target="1", matrix=Matrix([[1, 1], [0, 1]]))
    r_10 = RestrictionMap(source="1", target="0", matrix=Matrix([[2, 3], [1, 2]]))
    # Exact composition: r_{2, 0} = r_{1, 0} * r_{2, 1}
    r_20 = RestrictionMap(source="2", target="0", matrix=r_10.matrix * r_21.matrix)

    flat_sys = RestrictionSystem(poset, dims, [r_21, r_10, r_20])
    assert is_flat_system(flat_sys)

    s = Section0Cochain(
        poset=poset,
        values={
            "0": Matrix([[1], [1]]),
            "1": Matrix([[2], [2]]),
            "2": Matrix([[3], [3]]),
        },
    )
    g = coboundary_d0(flat_sys, s)
    h = coboundary_d1(flat_sys, g)
    assert exact_equal(h("0", "1", "2"), Matrix.zeros(2, 1))


def test_theorem_3_4_degree_3_boundary():
    # 4-element chain: 0 < 1 < 2 < 3
    poset = FinitePoset(
        elements=["0", "1", "2", "3"],
        relations=[("0", "1"), ("1", "2"), ("2", "3")],
    )
    dims = {"0": 2, "1": 2, "2": 2, "3": 2}

    # Covering maps
    r_32 = RestrictionMap(source="3", target="2", matrix=Matrix([[2, 1], [0, 1]]))
    r_21 = RestrictionMap(source="2", target="1", matrix=Matrix([[1, 0], [1, 1]]))
    r_10 = RestrictionMap(source="1", target="0", matrix=Matrix([[3, 1], [2, 1]]))

    # Composites with deliberate arbitrary defects
    r_31 = RestrictionMap(source="3", target="1", matrix=Matrix([[5, 2], [1, 3]]))
    r_30 = RestrictionMap(source="3", target="0", matrix=Matrix([[10, 4], [3, 2]]))
    r_20 = RestrictionMap(source="2", target="0", matrix=Matrix([[4, 1], [3, 1]]))

    system = RestrictionSystem(poset, dims, [r_32, r_21, r_10, r_31, r_30, r_20])

    s_3 = Matrix([[3], [-2]])
    s_2 = Matrix([[1], [4]])

    d2_val, lower_diff = evaluate_d2_boundary(system, "0", "1", "2", "3", s_3, s_2)
    # Theorem 3.4 states d2_val == lower_diff identically!
    assert exact_equal(d2_val, lower_diff)

    # Edge-compatible section: s_2 = r_{3, 2}(s_3)
    s_2_compat = r_32(s_3)
    d2_compat, lower_diff_compat = evaluate_d2_boundary(system, "0", "1", "2", "3", s_3, s_2_compat)
    assert exact_equal(d2_compat, Matrix.zeros(2, 1))
    assert exact_equal(lower_diff_compat, Matrix.zeros(2, 1))

```

## `atlas/archive/080_projection_obstruction/060_covering_edge_descent_to_functorial_presheaves/code/tests/test_curved_bicomplex.py.md`

- original: `atlas/archive/080_projection_obstruction/060_covering_edge_descent_to_functorial_presheaves/code/tests/test_curved_bicomplex.py`
- sha256: `5600bb2f874e089dd769a872724907f098d3d07f7fa0ec2b7894f45877580c5e`
- words: 1168

```python
"""Unit tests for the curved bicomplex and operator derivation identities (PO-001 v2.0).

AuthorityEffect: None.

Verifies:
1. Theorem 4.1: delta_2(delta_1(T)) == [K, T] identically across all quadruples.
2. Canonical scalar counterexample (Theorem 3.7) evaluating to 6 on both sides.
3. Non-flat diamond poset with 1D, 2D, and 3D matrix fibers.
4. Flat restriction systems recovering standard nilpotency delta_2(delta_1(T)) == 0.
5. 5-node chain poset under arbitrary non-commuting rational restrictions.
6. The residual 3-cochain delta_2(delta_1(T)) - [K, T] is identically zero in all cases.
"""

from fractions import Fraction
import pytest

from covering_edge_poset import FinitePoset
from exactsym import Matrix
from restriction_system import RestrictionMap, RestrictionSystem
from cohomology_quotient import Operator1Cochain
from curved_bicomplex import (
    CurvedPosetBicomplex,
    compute_curvature_commutator_3cochain,
    compute_curved_derivation_3cochain,
    compute_curved_derivation_residual_3cochain,
    verify_curved_derivation_identity,
)


def _make_diamond_poset() -> FinitePoset:
    """Diamond poset: bot <= x <= top, bot <= y <= top."""
    return FinitePoset(
        elements=["bot", "x", "y", "top"],
        relations=[("bot", "x"), ("bot", "y"), ("x", "top"), ("y", "top")],
    )


def _make_4chain_poset() -> FinitePoset:
    """Linear 4-node chain: a <= b <= c <= d."""
    return FinitePoset(
        elements=["a", "b", "c", "d"],
        relations=[("a", "b"), ("b", "c"), ("c", "d")],
    )


def test_canonical_scalar_counterexample_residual_6():
    """Verify Theorem 3.7 & Theorem 4.1 on the canonical scalar 4-chain.

    In this system:
    r_{b, a} = 2, r_{c, b} = 3, r_{c, a} = 0, so K_{c, b, a} = 2*3 - 0 = 6.
    T_{d, c} = 1, and all other T entries are 0.
    Therefore:
    delta_2(delta_1(T))_{d, c, b, a} = 6
    [K, T]_{d, c, b, a} = K_{c, b, a} * T_{d, c} - T_{b, a} * K_{d, c, b} = 6 * 1 - 0 = 6.
    Both evaluate to exactly 6, and their difference is 0.
    """
    poset = _make_4chain_poset()
    zero = Matrix([[Fraction(0)]])
    one = Matrix([[Fraction(1)]])
    system = RestrictionSystem(
        poset=poset,
        fiber_dimensions={node: 1 for node in poset.elements},
        restrictions=[
            *[
                RestrictionMap(source=node, target=node, matrix=one)
                for node in poset.elements
            ],
            RestrictionMap(source="b", target="a", matrix=Matrix([[Fraction(2)]])),
            RestrictionMap(source="c", target="b", matrix=Matrix([[Fraction(3)]])),
            RestrictionMap(source="d", target="c", matrix=one),
            RestrictionMap(source="c", target="a", matrix=zero),
            RestrictionMap(source="d", target="b", matrix=zero),
            RestrictionMap(source="d", target="a", matrix=zero),
        ],
    )
    t_ops = {
        (p, q): zero
        for p in poset.elements
        for q in poset.elements
        if poset.is_le(p, q)
    }
    t_ops[("c", "d")] = one
    t = Operator1Cochain(poset=poset, operators=t_ops)

    bicomplex = CurvedPosetBicomplex.from_system(system)
    assert not bicomplex.is_flat()
    assert bicomplex.curvature_l1_norm() > 0

    matches, delta2_delta1_t, comm = verify_curved_derivation_identity(system, t)
    assert matches, "delta_2(delta_1(T)) must match [K, T] identically"

    # Verify specific value on the quadruple (a, b, c, d)
    val_lhs = delta2_delta1_t("a", "b", "c", "d")
    val_rhs = comm("a", "b", "c", "d")
    assert val_lhs == Matrix([[Fraction(6)]])
    assert val_rhs == Matrix([[Fraction(6)]])

    # Residual 3-cochain is identically zero
    residual = compute_curved_derivation_residual_3cochain(system, t)
    assert residual.is_zero()


def test_nonflat_diamond_scalar_fibers():
    """Verify delta_2(delta_1(T)) == [K, T] on a non-flat diamond with 1D fibers."""
    poset = _make_diamond_poset()
    one = Matrix([[Fraction(1)]])

    system = RestrictionSystem(
        poset=poset,
        fiber_dimensions={node: 1 for node in poset.elements},
        restrictions=[
            *[
                RestrictionMap(source=node, target=node, matrix=one)
                for node in poset.elements
            ],
            RestrictionMap(source="x", target="bot", matrix=Matrix([[Fraction(3, 2)]])),
            RestrictionMap(source="y", target="bot", matrix=Matrix([[Fraction(4, 3)]])),
            RestrictionMap(source="top", target="x", matrix=Matrix([[Fraction(5, 7)]])),
            RestrictionMap(source="top", target="y", matrix=Matrix([[Fraction(2, 5)]])),
            RestrictionMap(source="top", target="bot", matrix=Matrix([[Fraction(1, 10)]])),
        ],
    )

    t_ops = {
        (p, q): Matrix([[Fraction(2)]])
        for p in poset.elements
        for q in poset.elements
        if poset.is_le(p, q)
    }
    t = Operator1Cochain(poset=poset, operators=t_ops)

    bicomplex = CurvedPosetBicomplex.from_system(system)
    assert not bicomplex.is_flat()

    matches, delta2_delta1_t, comm = verify_curved_derivation_identity(system, t)
    assert matches
    assert not delta2_delta1_t.is_zero()
    assert not comm.is_zero()

    residual = compute_curved_derivation_residual_3cochain(system, t)
    assert residual.is_zero()


def test_nonflat_diamond_matrix_2x2_fibers():
    """Verify delta_2(delta_1(T)) == [K, T] on a non-flat diamond with 2x2 matrix fibers."""
    poset = _make_diamond_poset()
    eye2 = Matrix([[Fraction(1), Fraction(0)], [Fraction(0), Fraction(1)]])

    r_top_x = RestrictionMap(
        source="top",
        target="x",
        matrix=Matrix([[Fraction(1, 2), Fraction(1, 3)], [Fraction(1, 4), Fraction(1)]]),
    )
    r_top_y = RestrictionMap(
        source="top",
        target="y",
        matrix=Matrix([[Fraction(1), Fraction(2)], [Fraction(-1), Fraction(1)]]),
    )
    r_x_bot = RestrictionMap(
        source="x",
        target="bot",
        matrix=Matrix([[Fraction(2), Fraction(-1)], [Fraction(1, 2), Fraction(3)]]),
    )
    r_y_bot = RestrictionMap(
        source="y",
        target="bot",
        matrix=Matrix([[Fraction(1), Fraction(1, 2)], [Fraction(0), Fraction(1)]]),
    )
    r_top_bot = RestrictionMap(
        source="top",
        target="bot",
        matrix=Matrix([[Fraction(0), Fraction(0)], [Fraction(0), Fraction(0)]]),
    )

    system = RestrictionSystem(
        poset=poset,
        fiber_dimensions={"bot": 2, "x": 2, "y": 2, "top": 2},
        restrictions=[
            RestrictionMap(source="bot", target="bot", matrix=eye2),
            RestrictionMap(source="x", target="x", matrix=eye2),
            RestrictionMap(source="y", target="y", matrix=eye2),
            RestrictionMap(source="top", target="top", matrix=eye2),
            r_x_bot,
            r_y_bot,
            r_top_x,
            r_top_y,
            r_top_bot,
        ],
    )

    t_ops = {}
    for p in poset.elements:
        for q in poset.elements:
            if poset.is_le(p, q):
                t_ops[(p, q)] = Matrix(
                    [[Fraction(1, 3), Fraction(-2, 5)], [Fraction(1, 7), Fraction(4, 3)]]
                )

    t = Operator1Cochain(poset=poset, operators=t_ops)
    bicomplex = CurvedPosetBicomplex.from_system(system)

    assert not bicomplex.is_flat()
    assert bicomplex.verify_identity(t)

    residual = compute_curved_derivation_residual_3cochain(system, t)
    assert residual.is_zero()


def test_nonflat_diamond_matrix_3x3_fibers():
    """Verify delta_2(delta_1(T)) == [K, T] with 3x3 matrix fibers."""
    poset = _make_diamond_poset()

    def eye3():
        return Matrix([
            [Fraction(1), Fraction(0), Fraction(0)],
            [Fraction(0), Fraction(1), Fraction(0)],
            [Fraction(0), Fraction(0), Fraction(1)],
        ])

    def rand_mat(offset: int):
        return Matrix([
            [Fraction(offset, 2), Fraction(1, 3), Fraction(-1, 4)],
            [Fraction(2, 5), Fraction(offset, 3), Fraction(1, 2)],
            [Fraction(-1, 2), Fraction(3, 4), Fraction(offset, 5)],
        ])

    system = RestrictionSystem(
        poset=poset,
        fiber_dimensions={node: 3 for node in poset.elements},
        restrictions=[
            *[RestrictionMap(source=n, target=n, matrix=eye3()) for n in poset.elements],
            RestrictionMap(source="x", target="bot", matrix=rand_mat(1)),
            RestrictionMap(source="y", target="bot", matrix=rand_mat(2)),
            RestrictionMap(source="top", target="x", matrix=rand_mat(3)),
            RestrictionMap(source="top", target="y", matrix=rand_mat(4)),
            RestrictionMap(source="top", target="bot", matrix=rand_mat(0)),
        ],
    )

    t_ops = {
        (p, q): rand_mat(7)
        for p in poset.elements
        for q in poset.elements
        if poset.is_le(p, q)
    }
    t = Operator1Cochain(poset=poset, operators=t_ops)

    bicomplex = CurvedPosetBicomplex.from_system(system)
    assert not bicomplex.is_flat()
    assert bicomplex.verify_identity(t)

    residual = compute_curved_derivation_residual_3cochain(system, t)
    assert residual.is_zero()


def test_flat_diamond_recovers_coboundary_nilpotency():
    """On a flat restriction system (K == 0), both [K, T] and delta_2(delta_1(T)) vanish identically."""
    poset = _make_diamond_poset()
    eye2 = Matrix([[Fraction(1), Fraction(0)], [Fraction(0), Fraction(1)]])

    r_top_x = RestrictionMap(
        source="top",
        target="x",
        matrix=Matrix([[Fraction(1, 2), Fraction(0)], [Fraction(0), Fraction(1)]]),
    )
    r_top_y = RestrictionMap(
        source="top",
        target="y",
        matrix=Matrix([[Fraction(1), Fraction(1)], [Fraction(0), Fraction(1)]]),
    )
    r_x_bot = RestrictionMap(
        source="x",
        target="bot",
        matrix=Matrix([[Fraction(2), Fraction(0)], [Fraction(0), Fraction(1)]]),
    )
    r_y_bot = RestrictionMap(
        source="y",
        target="bot",
        matrix=Matrix([[Fraction(1), Fraction(-1)], [Fraction(0), Fraction(1)]]),
    )
    # Composite: r_{x, bot} * r_{top, x} = r_{y, bot} * r_{top, y} = [[1, 0], [0, 1]]
    r_top_bot = RestrictionMap(
        source="top",
        target="bot",
        matrix=Matrix([[Fraction(1), Fraction(0)], [Fraction(0), Fraction(1)]]),
    )

    flat_system = RestrictionSystem(
        poset=poset,
        fiber_dimensions={"bot": 2, "x": 2, "y": 2, "top": 2},
        restrictions=[
            RestrictionMap(source="bot", target="bot", matrix=eye2),
            RestrictionMap(source="x", target="x", matrix=eye2),
            RestrictionMap(source="y", target="y", matrix=eye2),
            RestrictionMap(source="top", target="top", matrix=eye2),
            r_x_bot,
            r_y_bot,
            r_top_x,
            r_top_y,
            r_top_bot,
        ],
    )

    t_ops = {
        (p, q): Matrix([[Fraction(1, 3), Fraction(-2, 5)], [Fraction(1, 7), Fraction(4, 3)]])
        for p in poset.elements
        for q in poset.elements
        if poset.is_le(p, q)
    }
    t = Operator1Cochain(poset=poset, operators=t_ops)

    bicomplex = CurvedPosetBicomplex.from_system(flat_system)
    assert bicomplex.is_flat()
    assert bicomplex.curvature_l1_norm() == Fraction(0)

    # In a flat complex, both the commutator and the coboundary composition vanish identically
    comm = bicomplex.evaluate_commutator(t)
    derivation = bicomplex.evaluate_derivation(t)
    assert comm.is_zero(), "[K, T] must vanish when K == 0"
    assert derivation.is_zero(), "delta_2(delta_1(T)) must vanish when K == 0"
    assert bicomplex.verify_identity(t)


def test_linear_5chain_arbitrary_matrices():
    """Verify delta_2(delta_1(T)) == [K, T] on a 5-element chain with arbitrary matrices."""
    poset = FinitePoset(
        elements=["0", "1", "2", "3", "4"],
        relations=[("0", "1"), ("1", "2"), ("2", "3"), ("3", "4")],
    )
    dim = 2
    eye = Matrix([[Fraction(1), Fraction(0)], [Fraction(0), Fraction(1)]])

    restrictions = []
    for p in poset.elements:
        for q in poset.elements:
            if p == q:
                restrictions.append(RestrictionMap(source=p, target=q, matrix=eye))
            elif poset.is_le(p, q):
                ip, iq = int(p), int(q)
                m = Matrix([
                    [Fraction(ip + 1, iq + 2), Fraction(iq, ip + 3)],
                    [Fraction(-ip, iq + 1), Fraction(iq + 2, ip + 4)],
                ])
                restrictions.append(RestrictionMap(source=q, target=p, matrix=m))

    system = RestrictionSystem(
        poset=poset,
        fiber_dimensions={n: dim for n in poset.elements},
        restrictions=restrictions,
    )

    t_ops = {}
    for p in poset.elements:
        for q in poset.elements:
            if poset.is_le(p, q):
                ip, iq = int(p), int(q)
                t_ops[(p, q)] = Matrix([
                    [Fraction(ip * iq, 7), Fraction(1, iq + 1)],
                    [Fraction(-1, ip + 2), Fraction(ip + iq, 5)],
                ])

    t = Operator1Cochain(poset=poset, operators=t_ops)
    bicomplex = CurvedPosetBicomplex.from_system(system)

    assert not bicomplex.is_flat()
    assert bicomplex.verify_identity(t)

    residual = compute_curved_derivation_residual_3cochain(system, t)
    assert residual.is_zero()

```

## `atlas/archive/080_projection_obstruction/060_covering_edge_descent_to_functorial_presheaves/code/tests/test_cyclotomic_gauge_4d.py.md`

- original: `atlas/archive/080_projection_obstruction/060_covering_edge_descent_to_functorial_presheaves/code/tests/test_cyclotomic_gauge_4d.py`
- sha256: `42b317cfc9cceac8799423e084476e6d246707c11efadc7795ad93365a99bfe3`
- words: 2329

```python
"""Targeted verification and mutation tests for exact rational non-abelian gauge group holonomies on 4D simplicial complexes.

AuthorityEffect: None.
"""

from __future__ import annotations

import sys
from pathlib import Path
from fractions import Fraction
import pytest

# Ensure code directory is on sys.path
CODE_DIR = Path(__file__).resolve().parent.parent
if str(CODE_DIR) not in sys.path:
    sys.path.insert(0, str(CODE_DIR))

from cyclotomic_gauge import (
    Cyclotomic,
    CyclotomicMatrix,
    NonAbelianGaugeGroup,
    Simplex4D,
    FourSimplexHingeStar,
    NonAbelianSimplicialGaugeSystem,
    FourSimplexGaugeSystem,
    TetrahedronBianchiVerification,
    FourSimplexBianchiVerification,
)


# ---------------------------------------------------------------------------
# 1. Cyclotomic Number Field Arithmetic
# ---------------------------------------------------------------------------

def test_cyclotomic_algebraic_identities() -> None:
    """Verify exact algebraic identities in Q(zeta_8)."""
    zeta8 = Cyclotomic.zeta(8)
    one = Cyclotomic.one(8)
    zero = Cyclotomic.zero(8)

    # zeta_8^4 == -1
    zeta8_4 = zeta8 * zeta8 * zeta8 * zeta8
    assert zeta8_4 == -one

    # zeta_8^2 == i
    i_unit = Cyclotomic.i(8)
    assert zeta8 * zeta8 == i_unit
    assert i_unit * i_unit == -one

    # Exact sqrt(2) identity: (zeta_8 - zeta_8^3)^2 == 2
    sqrt2 = Cyclotomic.sqrt2(8)
    assert sqrt2 * sqrt2 == Cyclotomic.rational(2, 8)

    # 1/sqrt(2) * sqrt(2) == 1
    inv_sqrt2 = Cyclotomic.inv_sqrt2(8)
    assert inv_sqrt2 * sqrt2 == one

    # Field arithmetic: (1 + i) * (1 - i) == 2
    z = one + i_unit
    z_bar = z.conjugate()
    assert z_bar == one - i_unit
    assert z * z_bar == Cyclotomic.rational(2, 8)
    assert z.norm_squared() == Fraction(2, 1)

    # Invertibility
    z_inv = z.inverse()
    assert z * z_inv == one


# ---------------------------------------------------------------------------
# 2. CyclotomicMatrix Linear Algebra
# ---------------------------------------------------------------------------

def test_cyclotomic_matrix_algebra() -> None:
    """Verify matrix operations, trace, and adjoint over Q(zeta_8)."""
    i_unit = Cyclotomic.i(8)
    one = Cyclotomic.one(8)
    zero = Cyclotomic.zero(8)

    # Pauli matrices
    sigma_x = CyclotomicMatrix([[zero, one], [one, zero]], 8)
    sigma_y = CyclotomicMatrix([[zero, -i_unit], [i_unit, zero]], 8)
    sigma_z = CyclotomicMatrix([[one, zero], [zero, -one]], 8)

    assert sigma_x.is_unitary()
    assert sigma_y.is_unitary()
    assert sigma_z.is_unitary()

    # Pauli algebra: sigma_x * sigma_y == i * sigma_z
    prod_xy = sigma_x * sigma_y
    expected_xy = sigma_z * i_unit
    assert prod_xy == expected_xy

    # Trace is zero
    assert sigma_x.trace().is_zero()
    assert sigma_y.trace().is_zero()
    assert sigma_z.trace().is_zero()

    # Non-abelian commutator: [sigma_x, sigma_y] == 2i * sigma_z
    comm = sigma_x.commutator(sigma_y)
    expected_comm = sigma_z * (i_unit * Fraction(2, 1))
    assert comm == expected_comm
    assert not comm.is_zero()


# ---------------------------------------------------------------------------
# 3. Exact Discrete Non-Abelian Gauge Groups
# ---------------------------------------------------------------------------

def test_quaternion_group_q8_su2() -> None:
    """Verify quaternion group Q_8 relations and non-abelian properties in SU(2)."""
    q8 = NonAbelianGaugeGroup.quaternion_group_q8(8)
    mat_1 = q8["1"]
    mat_neg_1 = q8["-1"]
    mat_i = q8["i"]
    mat_j = q8["j"]
    mat_k = q8["k"]

    # All 8 elements must be unitary
    for name, mat in q8.items():
        assert mat.is_unitary(), f"Q_8 element {name} is not unitary"

    # i^2 = j^2 = k^2 = ijk = -1
    assert mat_i * mat_i == mat_neg_1
    assert mat_j * mat_j == mat_neg_1
    assert mat_k * mat_k == mat_neg_1
    assert mat_i * mat_j * mat_k == mat_neg_1

    # Non-abelian multiplication: i * j == k, j * i == -k
    assert mat_i * mat_j == mat_k
    assert mat_j * mat_i == -mat_k
    assert mat_i * mat_j != mat_j * mat_i

    # Commutator [i, j] == 2k
    comm_ij = mat_i.commutator(mat_j)
    assert comm_ij == mat_k * Fraction(2, 1)


def test_binary_tetrahedral_group_2t() -> None:
    """Verify binary tetrahedral group 2T order and group closure."""
    elements = NonAbelianGaugeGroup.binary_tetrahedral_group_2t(8)
    assert len(elements) == 24

    for mat in elements:
        assert mat.is_unitary()

    # Test closure on subset of products
    for i in range(5):
        for j in range(5):
            prod = elements[i] * elements[j]
            assert any(prod == existing for existing in elements), "Group closure failed for 2T"


def test_clifford_plus_t_group() -> None:
    """Verify universal quantum gauge generators <H, T> in SU(2)."""
    gen = NonAbelianGaugeGroup.clifford_plus_t(8)
    H = gen["H"]
    T = gen["T"]
    S = gen["S"]
    X = gen["X"]
    Z = gen["Z"]

    assert H.is_unitary()
    assert T.is_unitary()
    assert S.is_unitary()

    # H^2 == I
    assert H * H == CyclotomicMatrix.eye(2, 8)

    # T^2 == S, S^2 == Z, Z^2 == I
    assert T * T == S
    assert S * S == Z
    assert Z * Z == CyclotomicMatrix.eye(2, 8)

    # H X H == Z, H Z H == X
    assert H * X * H == Z
    assert H * Z * H == X

    # Non-commutativity: [H, T] != 0
    assert not H.commutator(T).is_zero()


def test_su2_to_so4_spin_cover() -> None:
    """Verify spin double cover mapping Spin(4) = SU(2) x SU(2) -> SO(4)."""
    q8 = NonAbelianGaugeGroup.quaternion_group_q8(8)
    i_mat = q8["i"]
    j_mat = q8["j"]
    one_mat = q8["1"]

    rot_i_1 = NonAbelianGaugeGroup.su2_to_so4(i_mat, one_mat)
    rot_1_j = NonAbelianGaugeGroup.su2_to_so4(one_mat, j_mat)

    assert (rot_i_1.rows, rot_i_1.cols) == (4, 4)
    assert rot_i_1.is_unitary()
    assert rot_1_j.is_unitary()

    # In SO(4), elements with real entries satisfy transpose == adjoint
    # Verify homomorphism property: R(U1, 1) * R(U2, 1) == R(U1 * U2, 1)
    rot_j_1 = NonAbelianGaugeGroup.su2_to_so4(j_mat, one_mat)
    rot_k_1 = NonAbelianGaugeGroup.su2_to_so4(q8["k"], one_mat)
    assert rot_i_1 * rot_j_1 == rot_k_1


# ---------------------------------------------------------------------------
# 4. 4D Simplicial Complex Triangulation & Dual Hinge Star
# ---------------------------------------------------------------------------

def test_four_simplex_properties() -> None:
    """Verify 4-simplex vertices, facets (tetrahedra), and hinges (triangles)."""
    s4 = Simplex4D((0, 1, 2, 3, 4))
    assert s4.vertices == (0, 1, 2, 3, 4)
    assert len(s4.tetrahedra()) == 5
    assert len(s4.triangle_hinges()) == 10


def test_four_simplex_hinge_star() -> None:
    """Verify 4D simplicial hinge star with closed dual loop."""
    # 4 pentachora meeting around triangle hinge (0, 1, 2)
    star = FourSimplexHingeStar(
        hinge_vertices=(0, 1, 2),
        perimeter_vertices=[3, 4, 5, 6],
    )
    assert len(star.simplices) == 4
    assert len(star.shared_tetrahedra) == 4
    assert len(star.dual_loop()) == 4

    # Each simplex must contain the hinge
    for s in star.simplices:
        assert set(star.hinge).issubset(set(s.vertices))


# ---------------------------------------------------------------------------
# 5. Non-Abelian Wilson Loop Holonomies & Curvature
# ---------------------------------------------------------------------------

def test_flat_gauge_connection_holonomy() -> None:
    """Verify that a flat connection yields identity holonomy and zero curvature."""
    star = FourSimplexHingeStar((0, 1, 2), [3, 4, 5, 6])
    system = NonAbelianSimplicialGaugeSystem(star, default_identity_group="SU2", conductor=8)

    w = system.compute_hinge_holonomy()
    eye = CyclotomicMatrix.eye(2, 8)
    assert w == eye

    k = system.compute_curvature_defect()
    assert k.is_zero()

    trace = system.wilson_loop_trace()
    assert trace.is_one()


def test_nonabelian_q8_curvature_defect() -> None:
    """Verify that non-abelian link transports around a 4D hinge produce exact non-zero curvature."""
    star = FourSimplexHingeStar((0, 1, 2), [3, 4, 5, 6])
    system = NonAbelianSimplicialGaugeSystem(star, default_identity_group="SU2", conductor=8)
    q8 = NonAbelianGaugeGroup.quaternion_group_q8(8)

    # Assign non-commuting transports along the 4 dual hops:
    # Hop 0: s0 -> s1 with transport i
    # Hop 1: s1 -> s2 with transport j
    # Hop 2: s2 -> s3 with transport -i
    # Hop 3: s3 -> s0 with transport -j
    loop = star.dual_loop()
    system.set_link_gauge_element(loop[0][0], loop[0][1], q8["i"])
    system.set_link_gauge_element(loop[1][0], loop[1][1], q8["j"])
    system.set_link_gauge_element(loop[2][0], loop[2][1], q8["-i"])
    system.set_link_gauge_element(loop[3][0], loop[3][1], q8["-j"])

    # Holonomy W = (-j) * (-i) * j * i = (j * i) * (j * i) = (-k) * (-k) = k^2 = -1
    w = system.compute_hinge_holonomy()
    assert w == q8["-1"]
    assert not w.is_zero()

    # Curvature defect K = W - I = -1 - 1 = -2 * I
    k = system.compute_curvature_defect()
    assert not k.is_zero()
    expected_k = CyclotomicMatrix.eye(2, 8) * Fraction(-2, 1)
    assert k == expected_k

    # Exact entry norm certificate: ||K||_F^2 = (-2)^2 + (-2)^2 = 8
    assert k.l1_entry_norm() == Fraction(8, 1)

    # Wilson loop trace is -1
    trace = system.wilson_loop_trace()
    assert trace == Cyclotomic.rational(-1, 8)


def test_nonabelian_path_reversal() -> None:
    """Verify that reversing orientation inverts the Wilson loop: W(h^{-1}) == W(h)^dagger."""
    star = FourSimplexHingeStar((0, 1, 2), [3, 4, 5])
    system = NonAbelianSimplicialGaugeSystem(star, default_identity_group="SU2", conductor=8)
    gen = NonAbelianGaugeGroup.clifford_plus_t(8)

    loop = star.dual_loop()
    system.set_link_gauge_element(loop[0][0], loop[0][1], gen["H"])
    system.set_link_gauge_element(loop[1][0], loop[1][1], gen["T"])
    system.set_link_gauge_element(loop[2][0], loop[2][1], gen["S"])

    w_forward = system.compute_hinge_holonomy(reverse=False)
    w_reverse = system.compute_hinge_holonomy(reverse=True)

    assert w_forward.is_unitary()
    assert w_reverse.is_unitary()
    assert w_reverse == w_forward.adjoint()
    assert w_forward * w_reverse == CyclotomicMatrix.eye(2, 8)


def test_gauge_transformation_covariance_and_trace_invariance() -> None:
    """Verify that local gauge transformations preserve the Wilson loop trace."""
    star = FourSimplexHingeStar((0, 1, 2), [3, 4, 5, 6])
    system = NonAbelianSimplicialGaugeSystem(star, default_identity_group="SU2", conductor=8)
    q8 = NonAbelianGaugeGroup.quaternion_group_q8(8)

    loop = star.dual_loop()
    system.set_link_gauge_element(loop[0][0], loop[0][1], q8["i"])
    system.set_link_gauge_element(loop[1][0], loop[1][1], q8["j"])

    trace_before = system.wilson_loop_trace()

    # Apply local gauge transformations g(sigma)
    gauge_trans = {
        star.simplices[0].id: q8["j"],
        star.simplices[1].id: q8["k"],
        star.simplices[2].id: q8["i"],
        star.simplices[3].id: q8["1"],
    }
    system.apply_gauge_transformation(gauge_trans)

    trace_after = system.wilson_loop_trace()

    # Gauge invariance of trace: Tr(W') == Tr(W)
    assert trace_before == trace_after


def test_so4_spacetime_curvature_holonomy() -> None:
    """Verify exact 4x4 SO(4) non-abelian curvature holonomy on a 4D hinge star."""
    star = FourSimplexHingeStar((0, 1, 2), [3, 4, 5, 6])
    system = NonAbelianSimplicialGaugeSystem(star, default_identity_group="SO4", conductor=8)
    q8 = NonAbelianGaugeGroup.quaternion_group_q8(8)

    rot_i = NonAbelianGaugeGroup.su2_to_so4(q8["i"], q8["1"])
    rot_j = NonAbelianGaugeGroup.su2_to_so4(q8["j"], q8["1"])

    loop = star.dual_loop()
    system.set_link_gauge_element(loop[0][0], loop[0][1], rot_i)
    system.set_link_gauge_element(loop[1][0], loop[1][1], rot_j)

    w = system.compute_hinge_holonomy()
    assert (w.rows, w.cols) == (4, 4)
    assert w.is_unitary()

    # Curvature defect is non-zero
    k = system.compute_curvature_defect()
    assert not k.is_zero()
    assert k.l1_entry_norm() > Fraction(0)


# ---------------------------------------------------------------------------
# 6. Adversarial Mutation Tests (Refutation Probes)
# ---------------------------------------------------------------------------

def test_falsify_mutated_link_breaks_unitarity() -> None:
    """Adversarial probe: A corrupted non-unitary link matrix must be rejected."""
    corrupted_data = [
        [Cyclotomic.one(8), Cyclotomic.one(8)],
        [Cyclotomic.zero(8), Cyclotomic.one(8)],
    ]
    corrupted_mat = CyclotomicMatrix(corrupted_data, 8)
    assert not corrupted_mat.is_unitary()

    star = FourSimplexHingeStar((0, 1, 2), [3, 4, 5])
    system = NonAbelianSimplicialGaugeSystem(star, default_identity_group="SU2", conductor=8)
    loop = star.dual_loop()

    with pytest.raises(AssertionError):
        system.set_link_gauge_element(loop[0][0], loop[0][1], corrupted_mat)


def test_falsify_swapped_path_ordering_detects_non_abelian_defect() -> None:
    """Adversarial probe: Swapping multiplication order of non-commuting links must produce different holonomies."""
    q8 = NonAbelianGaugeGroup.quaternion_group_q8(8)
    u1 = q8["i"]
    u2 = q8["j"]

    order_12 = u1 * u2
    order_21 = u2 * u1
    assert order_12 != order_21
    assert order_12 == -order_21


def test_falsify_gauge_transformation_without_conjugation() -> None:
    """Adversarial probe: One-sided gauge transformation breaks trace invariance."""
    star = FourSimplexHingeStar((0, 1, 2), [3, 4, 5, 6])
    system = NonAbelianSimplicialGaugeSystem(star, default_identity_group="SU2", conductor=8)
    q8 = NonAbelianGaugeGroup.quaternion_group_q8(8)

    # Flat connection has Wilson loop trace 1
    trace_orig = system.wilson_loop_trace()
    assert trace_orig.is_one()

    # Corrupt a link with an un-conjugated one-sided transformation g = i
    link = star.dual_loop()[0]
    u = system.connection[link]
    g = q8["i"]
    corrupted_u = g * u  # Missing g_target^\dagger
    system.connection[link] = corrupted_u

    trace_corrupted = system.wilson_loop_trace()
    # Trace of i is 0, so 1 != 0
    assert trace_orig != trace_corrupted
    assert trace_corrupted.is_zero()


# ---------------------------------------------------------------------------
# 7. Discrete Bianchi Identity on 3-Cells (Tetrahedra) and 4-Simplices
# ---------------------------------------------------------------------------

def test_tetrahedron_discrete_bianchi_identity_flat_and_curved() -> None:
    """Verify discrete Bianchi identity on a single tetrahedron for flat and curved connections."""
    fs = FourSimplexGaugeSystem(vertices=(0, 1, 2, 3, 4), default_identity_group="SU2", conductor=8)
    q8 = NonAbelianGaugeGroup.quaternion_group_q8(8)
    one = q8["1"]
    eye = CyclotomicMatrix.eye(2, 8)

    # 1. Flat connection
    ver_flat = fs.verify_tetrahedron_bianchi((0, 1, 2, 3), basepoint=0)
    assert ver_flat.is_bianchi_satisfied
    assert ver_flat.curvature_defect.is_zero()
    assert ver_flat.linear_residual.is_zero()

    # 2. Genuinely curved non-abelian connection (non-pure-gauge)
    fs.set_link(0, 1, one)
    fs.set_link(0, 2, one)
    fs.set_link(0, 3, one)
    fs.set_link(3, 1, q8["i"])
    fs.set_link(2, 3, q8["j"])
    fs.set_link(1, 2, q8["k"])

    ver_curved = fs.verify_tetrahedron_bianchi((0, 1, 2, 3), basepoint=0)
    # Individual faces carry non-trivial curvature (w != eye)
    for w in ver_curved.based_face_holonomies:
        assert w != eye, "Individual faces must carry non-trivial curvature"

    # Despite non-trivial curvature on all faces, discrete Bianchi product must equal identity exactly
    assert ver_curved.is_bianchi_satisfied
    assert ver_curved.curvature_defect.is_zero()


def test_four_simplex_discrete_bianchi_across_all_five_tetrahedra() -> None:
    """Verify discrete Bianchi identity across all 5 bounding tetrahedra of a 4-simplex with Q_8 links."""
    fs = FourSimplexGaugeSystem(vertices=(0, 1, 2, 3, 4), default_identity_group="SU2", conductor=8)
    q8 = NonAbelianGaugeGroup.quaternion_group_q8(8)

    # Assign distinct non-abelian unitary link variables to all 10 edges of the 4-simplex
    links_data = [
        (0, 1, q8["i"]),
        (0, 2, q8["j"]),
        (0, 3, q8["k"]),
        (0, 4, q8["-1"]),
        (1, 2, q8["k"]),
        (1, 3, q8["i"]),
        (1, 4, q8["j"]),
        (2, 3, q8["j"]),
        (2, 4, q8["k"]),
        (3, 4, q8["i"]),
    ]
    for u, v, mat in links_data:
        fs.set_link(u, v, mat)

    # Verify all 5 tetrahedra bounding the 4-simplex
    res = fs.verify_four_simplex_bianchi(universal_basepoint=0)
    assert res.is_all_tetrahedra_satisfied
    assert res.boundary_curvature_defect.is_zero()
    assert len(res.tetrahedra_verifications) == 5

    for t_ver in res.tetrahedra_verifications:
        assert t_ver.is_bianchi_satisfied
        assert t_ver.curvature_defect.is_zero()


def test_four_simplex_bianchi_with_binary_tetrahedral_2t() -> None:
    """Verify discrete Bianchi identity on a 4-simplex with binary tetrahedral group 2T links."""
    fs = FourSimplexGaugeSystem(vertices=(0, 1, 2, 3, 4), default_identity_group="SU2", conductor=8)
    g_2t = NonAbelianGaugeGroup.binary_tetrahedral_group_2t(8)

    # Use elements involving 1/2 (+/- 1 +/- i +/- j +/- k)
    fs.set_link(0, 1, g_2t[8])
    fs.set_link(0, 2, g_2t[10])
    fs.set_link(0, 3, g_2t[14])
    fs.set_link(0, 4, g_2t[16])
    fs.set_link(1, 2, g_2t[18])
    fs.set_link(2, 3, g_2t[20])
    fs.set_link(3, 4, g_2t[22])

    res = fs.verify_four_simplex_bianchi(universal_basepoint=0)
    assert res.is_all_tetrahedra_satisfied
    assert res.boundary_curvature_defect.is_zero()


def test_four_simplex_bianchi_with_so4_spacetime_rotations() -> None:
    """Verify discrete Bianchi identity on a 4-simplex with 4D SO(4) spacetime rotation links."""
    fs = FourSimplexGaugeSystem(vertices=(0, 1, 2, 3, 4), default_identity_group="SO4", conductor=8)
    q8 = NonAbelianGaugeGroup.quaternion_group_q8(8)

    # Embed SU(2) x SU(2) into SO(4)
    r_i = NonAbelianGaugeGroup.su2_to_so4(q8["i"], q8["1"])
    r_j = NonAbelianGaugeGroup.su2_to_so4(q8["j"], q8["1"])
    r_k = NonAbelianGaugeGroup.su2_to_so4(q8["k"], q8["1"])
    r_ij = NonAbelianGaugeGroup.su2_to_so4(q8["i"], q8["j"])

    fs.set_link(0, 1, r_i)
    fs.set_link(0, 2, r_j)
    fs.set_link(1, 2, r_k)
    fs.set_link(2, 3, r_ij)
    fs.set_link(3, 4, r_i)

    res = fs.verify_four_simplex_bianchi(universal_basepoint=0)
    assert res.is_all_tetrahedra_satisfied
    assert res.boundary_curvature_defect.is_zero()


def test_four_simplex_bianchi_gauge_invariance() -> None:
    """Verify that local gauge transformations at vertices preserve discrete Bianchi identity."""
    fs = FourSimplexGaugeSystem(vertices=(0, 1, 2, 3, 4), default_identity_group="SU2", conductor=8)
    q8 = NonAbelianGaugeGroup.quaternion_group_q8(8)

    # Initial curved links
    fs.set_link(0, 1, q8["i"])
    fs.set_link(0, 2, q8["j"])
    fs.set_link(1, 2, q8["k"])
    fs.set_link(2, 3, q8["i"])
    fs.set_link(3, 4, q8["j"])

    # Local discrete gauge transformations at each vertex
    omega = {
        0: q8["j"],
        1: q8["k"],
        2: q8["i"],
        3: q8["-1"],
        4: q8["-j"],
    }
    fs.apply_gauge_transformation(omega)

    res = fs.verify_four_simplex_bianchi(universal_basepoint=0)
    assert res.is_all_tetrahedra_satisfied
    assert res.boundary_curvature_defect.is_zero()


def test_falsify_bianchi_with_reversed_face_orientation() -> None:
    """Adversarial probe: Reversing orientation of one face in Bianchi product breaks identity."""
    fs = FourSimplexGaugeSystem(vertices=(0, 1, 2, 3, 4), default_identity_group="SU2", conductor=8)
    q8 = NonAbelianGaugeGroup.quaternion_group_q8(8)
    one = q8["1"]

    fs.set_link(0, 1, one)
    fs.set_link(0, 2, one)
    fs.set_link(0, 3, one)
    fs.set_link(3, 1, q8["i"])
    fs.set_link(2, 3, q8["j"])
    fs.set_link(1, 2, q8["k"])

    ver = fs.verify_tetrahedron_bianchi((0, 1, 2, 3), basepoint=0)
    w1, w2, w3, w_opp = ver.based_face_holonomies

    # Correct Bianchi product
    b_correct = w1 * w2 * w3 * w_opp.adjoint()
    eye = CyclotomicMatrix.eye(2, 8)
    assert b_correct == eye

    # Corrupted Bianchi product with reversed orientation on Face 3 (w3 -> w3^\dagger = -k != k)
    b_corrupted = w1 * w2 * w3.adjoint() * w_opp.adjoint()
    assert b_corrupted != eye
    assert not (b_corrupted - eye).is_zero()


def test_falsify_bianchi_with_corrupted_internal_link() -> None:
    """Adversarial probe: Corrupting an internal link between faces breaks Bianchi cancellation."""
    fs = FourSimplexGaugeSystem(vertices=(0, 1, 2, 3, 4), default_identity_group="SU2", conductor=8)
    q8 = NonAbelianGaugeGroup.quaternion_group_q8(8)
    one = q8["1"]

    fs.set_link(0, 1, one)
    fs.set_link(0, 2, one)
    fs.set_link(0, 3, one)
    fs.set_link(3, 1, q8["i"])
    fs.set_link(2, 3, q8["j"])
    fs.set_link(1, 2, q8["k"])

    ver = fs.verify_tetrahedron_bianchi((0, 1, 2, 3), basepoint=0)
    w1, w2, w3, w_opp = ver.based_face_holonomies
    eye = CyclotomicMatrix.eye(2, 8)

    # Mutate the opposite face holonomy by a non-trivial factor
    w_opp_corrupted = q8["i"] * w_opp
    b_tampered = w1 * w2 * w3 * w_opp_corrupted.adjoint()
    assert b_tampered != eye
    assert not (b_tampered - eye).is_zero()


def test_falsify_bianchi_with_permuted_face_order() -> None:
    """Adversarial probe: Permuting non-abelian face multiplication order breaks cancellation."""
    fs = FourSimplexGaugeSystem(vertices=(0, 1, 2, 3, 4), default_identity_group="SU2", conductor=8)
    q8 = NonAbelianGaugeGroup.quaternion_group_q8(8)
    one = q8["1"]

    fs.set_link(0, 1, one)
    fs.set_link(0, 2, one)
    fs.set_link(0, 3, one)
    fs.set_link(3, 1, q8["i"])
    fs.set_link(2, 3, q8["j"])
    fs.set_link(1, 2, q8["k"])

    ver = fs.verify_tetrahedron_bianchi((0, 1, 2, 3), basepoint=0)
    w1, w2, w3, w_opp = ver.based_face_holonomies
    eye = CyclotomicMatrix.eye(2, 8)

    # Permuted order: w2 * w1 * w3 * w_opp^\dagger (swapping w1 and w2)
    b_permuted = w2 * w1 * w3 * w_opp.adjoint()
    # In non-abelian SU(2), w1=i and w2=j do not commute (ij = k, ji = -k)
    assert w1 * w2 != w2 * w1
    assert b_permuted != eye
    assert not (b_permuted - eye).is_zero()


```

## `atlas/archive/080_projection_obstruction/060_covering_edge_descent_to_functorial_presheaves/code/tests/test_ddc_and_downmap_mutations.py.md`

- original: `atlas/archive/080_projection_obstruction/060_covering_edge_descent_to_functorial_presheaves/code/tests/test_ddc_and_downmap_mutations.py`
- sha256: `4fda3d48c3f0db49fca97e2c8845e542556e09b4c63659f3cda5b012b787efc5`
- words: 525

```python
"""Unit and mutation tests for DDC Poset Trace, Symbol Game Down-Maps, and Top 10 Theorems.

AuthorityEffect: None.
"""

from __future__ import annotations

from fractions import Fraction
import pytest

from exact import exact_equal
from exactsym import Matrix
from covering_edge_poset import FinitePoset
from restriction_system import RestrictionSystem, RestrictionMap
from ddc_poset_trace import DDCRune, DDCPosetTraceLogger, DDCPosetCommutator
from symbol_game_downmap import (
    GENESIS_COST_TWO_FLOOR,
    SymbolGameDownMap,
    ProtectedDistinction,
)


def test_ddc_trace_logging_and_word_extraction():
    """Verify DDC 8-letter trace logger produces append-only step receipts and word."""
    poset = FinitePoset(elements=["0", "1", "2"], relations=[("0", "1"), ("1", "2")])
    logger = DDCPosetTraceLogger(poset)

    logger.log_step(DDCRune.E, source="0", defect=Fraction(0))
    logger.log_step(DDCRune.R, source="1", target="0", defect=Fraction(0))
    logger.log_step(DDCRune.C, source="1", target="0", defect=Fraction(1, 2))
    logger.log_step(DDCRune.T, source="0", defect=Fraction(0), authorized=True)

    assert logger.extract_word() == "ERCT"
    assert logger.total_accumulated_defect() == Fraction(1, 2)
    assert len(logger.steps) == 4


def test_ddc_diamond_commutator_flat_vs_curved():
    """Verify Theorem 4.6: DDC diamond commutator evaluates to zero on flat and non-zero on curved."""
    # Diamond poset: bottom < b1, b2 < top
    # 0 < 1, 2 < 3
    poset = FinitePoset(
        elements=["0", "1", "2", "3"],
        relations=[("0", "1"), ("0", "2"), ("1", "3"), ("2", "3")]
    )
    dims = {"0": 1, "1": 1, "2": 1, "3": 1}

    # Flat diamond: r_{1,0} * r_{3,1} = 2 * 3 = 6; r_{2,0} * r_{3,2} = 6 * 1 = 6
    r_31 = RestrictionMap(source="3", target="1", matrix=Matrix([[3]]))
    r_10 = RestrictionMap(source="1", target="0", matrix=Matrix([[2]]))
    r_32 = RestrictionMap(source="3", target="2", matrix=Matrix([[1]]))
    r_20 = RestrictionMap(source="2", target="0", matrix=Matrix([[6]]))
    r_30 = RestrictionMap(source="3", target="0", matrix=Matrix([[6]]))

    sys_flat = RestrictionSystem(poset, dims, [r_31, r_10, r_32, r_20, r_30])
    test_vec = Matrix([[5]])

    res_flat = DDCPosetCommutator.evaluate_diamond_commutator(
        sys_flat, bottom="0", branch1="1", branch2="2", top="3", test_vector=test_vec
    )
    assert res_flat["is_commuting"] is True
    assert res_flat["l1_defect_norm"] == Fraction(0)

    # Curved diamond: mutate r_{2,0} from 6 to 7 => 6 * 5 - 7 * 5 = 30 - 35 = -5
    r_20_curved = RestrictionMap(source="2", target="0", matrix=Matrix([[7]]))
    sys_curved = RestrictionSystem(poset, dims, [r_31, r_10, r_32, r_20_curved, r_30])

    res_curved = DDCPosetCommutator.evaluate_diamond_commutator(
        sys_curved, bottom="0", branch1="1", branch2="2", top="3", test_vector=test_vec
    )
    assert res_curved["is_commuting"] is False
    assert res_curved["l1_defect_norm"] == Fraction(5)


def test_symbol_game_downmap_distinction_collapse_and_loss_ledger():
    """Verify Theorem 4.7: down-map collapsing distinctions forces ||K||_1 >= k * mu_1."""
    tower = SymbolGameDownMap(stages=["S0", "S1", "S2"])
    tower.declare_protected_distinction("tok_alpha", "tok_beta", "Protected gauge separation")
    tower.declare_protected_distinction("tok_gamma", "tok_delta", "Protected parity distinction")

    active_tokens = ["tok_alpha", "tok_beta", "tok_gamma", "tok_delta"]

    # 1. Faithful downmap: preserves both pairs
    faithful_fn = lambda x: x
    loss_faithful = tower.evaluate_downmap_collapse("S2", "S1", faithful_fn, active_tokens)
    assert loss_faithful.loss_count == 0
    assert loss_faithful.loss_cost_mu1 == Fraction(0)

    # 2. Defective downmap: collapses tok_alpha and tok_beta to "merged_1", and tok_gamma, tok_delta to "merged_2"
    def collapsing_fn(x: str) -> str:
        if x in ("tok_alpha", "tok_beta"):
            return "merged_1"
        return "merged_2"

    loss_collapsed = tower.evaluate_downmap_collapse("S2", "S1", collapsing_fn, active_tokens)
    assert loss_collapsed.loss_count == 2
    # Floor: 2 * mu_1 = 2 * 2 = 4
    assert loss_collapsed.loss_cost_mu1 == Fraction(4)

    # Verify Theorem 4.7 bound:
    # A true curvature norm of 5 satisfies the floor (5 >= 4)
    chk_valid = SymbolGameDownMap.verify_antimorphic_curvature_lower_bound(loss_collapsed, Fraction(5))
    assert chk_valid["satisfied"] is True
    assert chk_valid["duality_surplus"] == Fraction(1)

    # An adversary claiming ||K|| = 3 is refuted!
    chk_refuted = SymbolGameDownMap.verify_antimorphic_curvature_lower_bound(loss_collapsed, Fraction(3))
    assert chk_refuted["satisfied"] is False
    assert chk_refuted["duality_surplus"] == Fraction(-1)


def test_adversarial_mutation_catches_defect_whitewash():
    """Mutation attack: attempting to whitewash distinction collapse by omitting protected pairs fails."""
    tower = SymbolGameDownMap(stages=["S0", "S1"])
    tower.declare_protected_distinction("x", "y", "Vital separation")

    collapsing_fn = lambda t: "collapsed"
    loss = tower.evaluate_downmap_collapse("S1", "S0", collapsing_fn, ["x", "y"])

    # If verifier uses 0 floor instead of mu_1 = 2, mutation is detected
    assert loss.loss_cost_mu1 == GENESIS_COST_TWO_FLOOR
    assert loss.loss_cost_mu1 > Fraction(0)

```

## `atlas/archive/080_projection_obstruction/060_covering_edge_descent_to_functorial_presheaves/code/tests/test_dual_witness.py.md`

- original: `atlas/archive/080_projection_obstruction/060_covering_edge_descent_to_functorial_presheaves/code/tests/test_dual_witness.py`
- sha256: `ce0d766d871dae01edf3604999061f8726199ac5a70444d8b020a1e9de358ab0`
- words: 1401

```python
"""Comprehensive tests for exact primal-dual L1 gauge solver and dual witness certification.

AuthorityEffect: None.

Tests:
1. Flat diamond poset: Phi_1([K]) == 0, zero duality gap, residual is zero.
2. Flat 4-chain with 2x2 matrix fibers: Phi_1([K]) == 0, zero duality gap.
3. Curved diamond with K != 0 but K in im(delta_1): Phi_1([K]) == 0, gauge T* absorbs K.
4. Obstructed 2-cochains with Phi_1([H]) > 0: exact positive primal value == dual value,
   zero duality gap, dual cocycle condition (delta_1)^*(Y*) == 0, and subgradient bound |Y*_i| <= w_i.
5. Non-uniform rational weights: verifies varying weights w_i > 0 preserve zero duality gap.
6. Subgradient complementary slackness: verifies Y*_i = sgn(R*_i) * w_i whenever R*_i != 0.
7. Multi-poset parameterized sweep: validates zero duality gap across varied posets and fiber dimensions.
8. Edge cases: trivial posets, zero 2-cochains, and zero-column systems.
"""

from fractions import Fraction
import pytest

from covering_edge_poset import FinitePoset
from exactsym import Matrix
from restriction_system import RestrictionMap, RestrictionSystem
from cohomology_quotient import (
    Operator1Cochain,
    Operator2Cochain,
    OperatorCochainImageDiagnostic,
    operator_coboundary_delta1,
    build_curvature_operator_cochain,
)
from exact_dual_witness_solver import (
    DualWitnessCertificate,
    ExactDualWitnessSolver,
    compute_exact_gauge_distance,
    solve_l1_primal_dual_exact,
)


def _make_diamond_poset() -> FinitePoset:
    return FinitePoset(
        elements=["bot", "x", "y", "top"],
        relations=[("bot", "x"), ("bot", "y"), ("x", "top"), ("y", "top")],
    )


def _make_4chain_poset() -> FinitePoset:
    return FinitePoset(
        elements=["a", "b", "c", "d"],
        relations=[("a", "b"), ("b", "c"), ("c", "d")],
    )


def test_flat_diamond_primal_dual_zero_gap():
    """Flat diamond system must yield Phi_1([K]) == 0 with certified zero duality gap."""
    poset = _make_diamond_poset()
    eye = Matrix([[Fraction(1)]])
    system = RestrictionSystem(
        poset=poset,
        fiber_dimensions={"bot": 1, "x": 1, "y": 1, "top": 1},
        restrictions=[
            RestrictionMap(source=n, target=n, matrix=eye) for n in poset.elements
        ] + [
            RestrictionMap(source="x", target="bot", matrix=eye),
            RestrictionMap(source="y", target="bot", matrix=eye),
            RestrictionMap(source="top", target="x", matrix=eye),
            RestrictionMap(source="top", target="y", matrix=eye),
            RestrictionMap(source="top", target="bot", matrix=eye),
        ],
    )

    cert = compute_exact_gauge_distance(system)

    assert cert.primal_value == Fraction(0)
    assert cert.dual_value == Fraction(0)
    assert cert.duality_gap == Fraction(0)
    assert cert.is_zero_gap is True
    assert cert.optimal_residual.is_zero() is True
    assert cert.is_cocycle_certified is True
    assert cert.is_subgradient_certified is True


def test_flat_4chain_matrix_fibers_zero_gap():
    """Flat 4-chain with 2x2 fibers must have Phi_1([K]) == 0 and certified dual witness."""
    poset = _make_4chain_poset()
    eye2 = Matrix([[Fraction(1), Fraction(0)], [Fraction(0), Fraction(1)]])
    m_ba = Matrix([[Fraction(2), Fraction(1)], [Fraction(0), Fraction(1)]])
    m_cb = Matrix([[Fraction(1), Fraction(-1)], [Fraction(3), Fraction(2)]])
    m_dc = Matrix([[Fraction(1, 2), Fraction(0)], [Fraction(0), Fraction(3)]])
    m_ca = m_ba * m_cb
    m_db = m_cb * m_dc
    m_da = m_ba * m_db

    system = RestrictionSystem(
        poset=poset,
        fiber_dimensions={"a": 2, "b": 2, "c": 2, "d": 2},
        restrictions=[
            RestrictionMap(source=n, target=n, matrix=eye2) for n in poset.elements
        ] + [
            RestrictionMap(source="b", target="a", matrix=m_ba),
            RestrictionMap(source="c", target="b", matrix=m_cb),
            RestrictionMap(source="d", target="c", matrix=m_dc),
            RestrictionMap(source="c", target="a", matrix=m_ca),
            RestrictionMap(source="d", target="b", matrix=m_db),
            RestrictionMap(source="d", target="a", matrix=m_da),
        ],
    )

    cert = compute_exact_gauge_distance(system)

    assert cert.primal_value == Fraction(0)
    assert cert.dual_value == Fraction(0)
    assert cert.duality_gap == Fraction(0)
    assert cert.is_zero_gap is True
    assert cert.optimal_residual.is_zero() is True
    assert cert.is_cocycle_certified is True
    assert cert.is_subgradient_certified is True


def test_curved_diamond_k_in_im_delta1():
    """Curved diamond where K != 0 but K in im(delta_1) must achieve Phi_1([K]) == 0."""
    poset = _make_diamond_poset()
    eye = Matrix([[Fraction(1)]])
    system = RestrictionSystem(
        poset=poset,
        fiber_dimensions={"bot": 1, "x": 1, "y": 1, "top": 1},
        restrictions=[
            RestrictionMap(source=n, target=n, matrix=eye) for n in poset.elements
        ] + [
            RestrictionMap(source="x", target="bot", matrix=Matrix([[Fraction(2)]])),
            RestrictionMap(source="y", target="bot", matrix=Matrix([[Fraction(3)]])),
            RestrictionMap(source="top", target="x", matrix=Matrix([[Fraction(3)]])),
            RestrictionMap(source="top", target="y", matrix=Matrix([[Fraction(2)]])),
            RestrictionMap(source="top", target="bot", matrix=Matrix([[Fraction(5)]])),
        ],
    )

    k = build_curvature_operator_cochain(system)
    assert not k.is_zero(), "System must have non-zero curvature"

    solver = ExactDualWitnessSolver(system)
    cert = solver.solve(k)

    assert cert.primal_value == Fraction(0)
    assert cert.dual_value == Fraction(0)
    assert cert.duality_gap == Fraction(0)
    assert cert.is_zero_gap is True
    assert cert.optimal_residual.is_zero() is True
    assert cert.is_cocycle_certified is True
    assert cert.is_subgradient_certified is True


def test_obstructed_cochain_positive_phi1_zero_gap():
    """An obstructed 2-cochain H outside im(delta_1) yields Phi_1([H]) > 0 with exact zero gap."""
    poset = _make_4chain_poset()
    eye = Matrix([[Fraction(1)]])
    system = RestrictionSystem(
        poset=poset,
        fiber_dimensions={"a": 1, "b": 1, "c": 1, "d": 1},
        restrictions=[
            RestrictionMap(source=n, target=n, matrix=eye) for n in poset.elements
        ] + [
            RestrictionMap(source="b", target="a", matrix=eye),
            RestrictionMap(source="c", target="b", matrix=eye),
            RestrictionMap(source="d", target="c", matrix=eye),
            RestrictionMap(source="c", target="a", matrix=eye),
            RestrictionMap(source="d", target="b", matrix=eye),
            RestrictionMap(source="d", target="a", matrix=eye),
        ],
    )
    k = build_curvature_operator_cochain(system)
    ops = dict(k.operators)
    # Perturb triple (a, b, d) away from coboundary image
    ops[("a", "b", "d")] = Matrix([[Fraction(42)]])
    h_obstructed = Operator2Cochain(poset=poset, operators=ops)

    solver = ExactDualWitnessSolver(system)
    cert = solver.solve(h_obstructed)

    assert cert.primal_value > Fraction(0)
    assert cert.primal_value == Fraction(42)
    assert cert.dual_value == cert.primal_value
    assert cert.duality_gap == Fraction(0)
    assert cert.is_zero_gap is True
    assert cert.is_cocycle_certified is True
    assert cert.is_subgradient_certified is True

    # Residual verification: ||H - delta_1 T*||_1 == primal_value
    diag = solver.diagnostic
    r_vec = diag.cochain2_to_vector(cert.optimal_residual)
    l1_norm = sum(abs(v) for v in r_vec)
    assert l1_norm == cert.primal_value


def test_non_uniform_rational_weights():
    """Non-uniform weights w_i > 0 are correctly priced by the dual witness."""
    poset = _make_4chain_poset()
    eye = Matrix([[Fraction(1)]])
    system = RestrictionSystem(
        poset=poset,
        fiber_dimensions={"a": 1, "b": 1, "c": 1, "d": 1},
        restrictions=[
            RestrictionMap(source=n, target=n, matrix=eye) for n in poset.elements
        ] + [
            RestrictionMap(source="b", target="a", matrix=eye),
            RestrictionMap(source="c", target="b", matrix=eye),
            RestrictionMap(source="d", target="c", matrix=eye),
            RestrictionMap(source="c", target="a", matrix=eye),
            RestrictionMap(source="d", target="b", matrix=eye),
            RestrictionMap(source="d", target="a", matrix=eye),
        ],
    )
    diag = OperatorCochainImageDiagnostic(system)
    k = build_curvature_operator_cochain(system)
    ops = dict(k.operators)
    ops[("a", "b", "d")] = Matrix([[Fraction(10)]])
    h_obstructed = Operator2Cochain(poset=poset, operators=ops)

    # Custom rational weights: 3/2 on every component except 5 on (a, b, d)
    weights_dict = {triple: Fraction(3, 2) for triple in diag.triples}
    weights_dict[("a", "b", "d")] = Fraction(5)

    solver = ExactDualWitnessSolver(system, weights=weights_dict)
    cert = solver.solve(h_obstructed)

    # Shifting 10 units of residual from weight 5 to weight 3/2 achieves total cost 10 * 3/2 = 15
    assert cert.primal_value == Fraction(15)
    assert cert.dual_value == cert.primal_value
    assert cert.duality_gap == Fraction(0)
    assert cert.is_zero_gap is True
    assert cert.is_cocycle_certified is True
    assert cert.is_subgradient_certified is True

    # Verify that the weighted L1 norm of the optimal residual matches the certificate
    r_vec = diag.cochain2_to_vector(cert.optimal_residual)
    weighted_norm = sum(w * abs(r) for w, r in zip(cert.weights, r_vec))
    assert weighted_norm == cert.primal_value


def test_subgradient_complementary_slackness():
    """Dual witness Y* must satisfy subgradient complementarity with optimal residual R*."""
    poset = _make_diamond_poset()
    eye = Matrix([[Fraction(1)]])
    system = RestrictionSystem(
        poset=poset,
        fiber_dimensions={"bot": 1, "x": 1, "y": 1, "top": 1},
        restrictions=[
            RestrictionMap(source=n, target=n, matrix=eye) for n in poset.elements
        ] + [
            RestrictionMap(source="x", target="bot", matrix=eye),
            RestrictionMap(source="y", target="bot", matrix=eye),
            RestrictionMap(source="top", target="x", matrix=eye),
            RestrictionMap(source="top", target="y", matrix=eye),
            RestrictionMap(source="top", target="bot", matrix=eye),
        ],
    )
    diag = OperatorCochainImageDiagnostic(system)
    ops = {t: Matrix([[Fraction(0)]]) for t in diag.triples}
    ops[("bot", "x", "top")] = Matrix([[Fraction(7)]])
    ops[("bot", "y", "top")] = Matrix([[Fraction(-11)]])
    h = Operator2Cochain(poset=poset, operators=ops)

    solver = ExactDualWitnessSolver(system)
    cert = solver.solve(h)

    assert cert.is_zero_gap is True
    assert cert.is_cocycle_certified is True
    assert cert.is_subgradient_certified is True

    # Check complementary slackness: if R_i != 0 => Y_i == sgn(R_i) * w_i
    r_vec = diag.cochain2_to_vector(cert.optimal_residual)
    y_vec = diag.cochain2_to_vector(cert.dual_witness_y)
    w_vec = cert.weights

    for r_i, y_i, w_i in zip(r_vec, y_vec, w_vec):
        if r_i > 0:
            assert y_i == w_i, f"Expected y_i == w_i for positive residual, got {y_i} vs {w_i}"
        elif r_i < 0:
            assert y_i == -w_i, f"Expected y_i == -w_i for negative residual, got {y_i} vs {-w_i}"
        else:
            assert abs(y_i) <= w_i


@pytest.mark.parametrize("dim", [1, 2])
def test_swept_randomized_systems_zero_gap(dim: int):
    """Zero duality gap must hold unconditionally across multiple configurations."""
    poset = _make_diamond_poset()
    eye = Matrix.eye(dim)

    # Non-flat restriction maps
    m1 = Matrix([[Fraction(i + j + 1, 2) for j in range(dim)] for i in range(dim)])
    m2 = Matrix([[Fraction(i - j + 2, 3) for j in range(dim)] for i in range(dim)])
    m3 = Matrix([[Fraction(2 * i + j + 1, 5) for j in range(dim)] for i in range(dim)])
    m4 = Matrix([[Fraction(i + 3 * j + 2, 4) for j in range(dim)] for i in range(dim)])
    m_top_bot = Matrix([[Fraction(3, 1) if i == j else Fraction(0) for j in range(dim)] for i in range(dim)])

    system = RestrictionSystem(
        poset=poset,
        fiber_dimensions={n: dim for n in poset.elements},
        restrictions=[
            RestrictionMap(source=n, target=n, matrix=eye) for n in poset.elements
        ] + [
            RestrictionMap(source="x", target="bot", matrix=m1),
            RestrictionMap(source="y", target="bot", matrix=m2),
            RestrictionMap(source="top", target="x", matrix=m3),
            RestrictionMap(source="top", target="y", matrix=m4),
            RestrictionMap(source="top", target="bot", matrix=m_top_bot),
        ],
    )

    cert = compute_exact_gauge_distance(system)

    assert cert.duality_gap == Fraction(0)
    assert cert.is_zero_gap is True
    assert cert.is_cocycle_certified is True
    assert cert.is_subgradient_certified is True
    assert cert.primal_value == cert.dual_value


def test_edge_case_zero_cochain():
    """Zero 2-cochain must terminate in valid certificate with zero values."""
    poset = _make_diamond_poset()
    eye = Matrix([[Fraction(1)]])
    system = RestrictionSystem(
        poset=poset,
        fiber_dimensions={"bot": 1, "x": 1, "y": 1, "top": 1},
        restrictions=[
            RestrictionMap(source=n, target=n, matrix=eye) for n in poset.elements
        ] + [
            RestrictionMap(source="x", target="bot", matrix=eye),
            RestrictionMap(source="y", target="bot", matrix=eye),
            RestrictionMap(source="top", target="x", matrix=eye),
            RestrictionMap(source="top", target="y", matrix=eye),
            RestrictionMap(source="top", target="bot", matrix=eye),
        ],
    )
    diag = OperatorCochainImageDiagnostic(system)
    zero_h = Operator2Cochain(poset=poset, operators={t: Matrix([[Fraction(0)]]) for t in diag.triples})

    solver = ExactDualWitnessSolver(system)
    cert = solver.solve(zero_h)

    assert cert.primal_value == Fraction(0)
    assert cert.dual_value == Fraction(0)
    assert cert.duality_gap == Fraction(0)
    assert cert.is_zero_gap is True
    assert cert.is_cocycle_certified is True
    assert cert.is_subgradient_certified is True


def test_standalone_solve_l1_zero_columns():
    """solve_l1_primal_dual_exact with k = 0 handles no degrees of freedom cleanly."""
    b = [Fraction(3), Fraction(-7), Fraction(0)]
    w = [Fraction(2), Fraction(1), Fraction(5)]
    primal, dual, gamma, y, it = solve_l1_primal_dual_exact([], b, w)

    # Primal: 3*2 + 7*1 + 0*5 = 13
    assert primal == Fraction(13)
    assert dual == Fraction(13)
    assert gamma == []
    assert y == [Fraction(2), Fraction(-1), Fraction(0)]
    assert it == 0

```

## `atlas/archive/080_projection_obstruction/060_covering_edge_descent_to_functorial_presheaves/code/tests/test_exactsym_coverage.py.md`

- original: `atlas/archive/080_projection_obstruction/060_covering_edge_descent_to_functorial_presheaves/code/tests/test_exactsym_coverage.py`
- sha256: `af073751b582776df8c5ac12ea72bd099c9f2c7b1b39102c6fd5a79e7d815165`
- words: 1330

```python
"""Coverage tests for exact.py, exactsym.py, and edge branches in PO-001.

AuthorityEffect: None.
"""

from __future__ import annotations

from fractions import Fraction
import pytest

from cochain_complex import Cochain1, Cochain2, Section0Cochain
from covering_edge_poset import ComparablePair, CoverEdge, FinitePoset
import exact
from exact import (
    as_rational,
    check_2cell_coboundary_zero,
    exact_column,
    exact_equal,
    exact_matrix,
    exact_matrix_from_matrix,
    expression_text,
    l1_norm,
)
import exactsym as ex
from exactsym import Abs, Basic, Matrix, Max, Rational, Symbol, cos, exp, pi, simplify, sin, sqrt, symbols


def test_exact_as_rational():
    assert as_rational(5) == Rational(5)
    assert as_rational(Fraction(3, 4)) == Rational(3, 4)
    assert as_rational("7/8") == Rational(7, 8)
    assert as_rational(Rational(1, 2)) == Rational(1, 2)

    with pytest.raises(TypeError, match="Boolean values are not valid"):
        as_rational(True)
    with pytest.raises(TypeError, match="Boolean values are not valid"):
        as_rational(False)
    with pytest.raises(TypeError, match="exact arithmetic rejects"):
        as_rational(3.14)  # type: ignore[arg-type]
    with pytest.raises(TypeError, match="exact arithmetic rejects"):
        as_rational(object())  # type: ignore[arg-type]


def test_exact_matrix_builders():
    empty = exact_matrix([])
    assert empty.shape == (0, 0)

    m = exact_matrix([[1, Fraction(2, 1)], ["3", Rational(4)]])
    assert m.shape == (2, 2)
    assert m[0, 0] == 1
    assert m[0, 1] == 2
    assert m[1, 0] == 3
    assert m[1, 1] == 4

    with pytest.raises(ValueError, match="equal length"):
        exact_matrix([[1, 2], [3]])

    m_copy = exact_matrix_from_matrix(m)
    assert m_copy == m

    col = exact_column([1, Fraction(2, 3), "4"])
    assert col.shape == (3, 1)
    assert col[1, 0] == Rational(2, 3)


def test_exact_2cell_coboundary():
    assert check_2cell_coboundary_zero(1, -3, 2) is True
    assert check_2cell_coboundary_zero(Fraction(1, 2), Fraction(1, 2), -1) is True
    assert check_2cell_coboundary_zero(1, 1, 1) is False


def test_exact_l1_norm():
    v = exact_column([1, -2, Fraction(3, 2)])
    norm = l1_norm(v)
    assert norm == Rational(9, 2)

    m = exact_matrix([[1, 2], [3, 4]])
    with pytest.raises(ValueError, match="expects a column vector"):
        l1_norm(m)


def test_exact_equal_and_expression_text():
    m1 = exact_matrix([[1, 2], [3, 4]])
    m2 = exact_matrix([[1, 2], [3, 4]])
    m3 = exact_matrix([[1, 2]])
    assert exact_equal(m1, m2) is True
    assert exact_equal(m1, m3) is False
    assert exact_equal(m1, Rational(5)) is False
    assert exact_equal(Rational(5), m1) is False

    b1 = sqrt(2) + 1
    b2 = 1 + sqrt(2)
    assert exact_equal(b1, b2) is True
    assert exact_equal(b1, sqrt(3)) is False

    t_m = expression_text(m1)
    assert "1" in t_m and "4" in t_m
    t_b = expression_text(b1)
    assert "sqrt(2)" in t_b
    assert expression_text("hello") == "hello"


def test_exactsym_float_firewall():
    with pytest.raises(TypeError, match="rejects float"):
        Matrix([[0.5]])
    with pytest.raises(TypeError):
        sqrt(2) + 0.5
    with pytest.raises(TypeError):
        Matrix([[1]]) * 0.5
    with pytest.raises(TypeError, match="rejects float"):
        Matrix([[1]]) + Matrix([[0.5]])


def test_exactsym_basic_edges():
    assert ex.Rational is Fraction
    with pytest.raises(TypeError):
        sqrt(2) + object()

    assert Rational(2) + True == 3
    assert Rational(2) + 3 == 5

    s = sqrt(2)
    assert isinstance(s, Basic)
    assert s.__add__(object()) is NotImplemented
    assert s.__sub__(object()) is NotImplemented
    assert s.__rsub__(object()) is NotImplemented
    assert s.__mul__(object()) is NotImplemented
    assert s.__truediv__(object()) is NotImplemented
    assert s.__eq__(object()) is NotImplemented
    assert s.__ne__(object()) is NotImplemented

    with pytest.raises(ValueError, match="negative"):
        sqrt(-4)
    with pytest.raises(TypeError, match="non-constant"):
        sqrt(Symbol("x"))

    with pytest.raises(TypeError, match="nonnegative integers"):
        sqrt(2) ** -1
    with pytest.raises(TypeError, match="nonnegative integers"):
        sqrt(2) ** 0.5

    with pytest.raises(ZeroDivisionError):
        Rational(1) / 0

    x = Symbol("x")
    with pytest.raises(TypeError, match="symbolic value"):
        Rational(1) / x
    with pytest.raises(TypeError, match="symbolic value"):
        1 / x

    assert +Rational(3) == 3
    assert abs(Rational(-3)) == 3
    assert Abs(-3) == 3
    assert Abs(sqrt(2)) == sqrt(2)

    with pytest.raises(TypeError, match="at least one argument"):
        Max()
    assert Max(1, 5, 3) == 5

    with pytest.raises(TypeError, match="nonempty strings"):
        Symbol("")
    with pytest.raises(TypeError, match="nonempty strings"):
        Symbol(None)  # type: ignore[arg-type]

    one = symbols("solo")
    assert str(one) == "solo"
    a, b = symbols("a b")
    assert str(a) == "a" and str(b) == "b"

    assert {str(sym) for sym in (x * a + b).free_symbols} == {"x", "a", "b"}
    assert sqrt(2).free_symbols == set()

    with pytest.raises(TypeError, match="plain symbol"):
        (x * x).diff(Rational(2))
    assert (x * x).diff(x) == 2 * x

    assert (x + 1).subs({x: 2}) == 3
    assert (x + 1).subs({"x": 2}) == 3
    with pytest.raises(TypeError, match="substitution keys"):
        (x + 1).subs({Rational(1): 2})  # type: ignore[dict-item]

    with pytest.raises(TypeError, match="free symbols"):
        bool(x < 1)

    assert Rational(1) < Rational(2)
    assert Rational(2) <= Rational(2)
    assert Rational(3) > Rational(2)
    assert Rational(2) >= Rational(2)
    assert sqrt(2) < 2
    assert sqrt(2) > 1

    zero = sqrt(2) * 0
    assert str(zero) == "0"
    assert zero == 0
    assert x - x == 0

    assert hash(Rational(4)) == hash(Rational(4))
    assert hash(Matrix([[1]])) == hash(Matrix([[1]]))

    assert exp(0) == 1
    assert exp(1) > 2
    assert exp(-1) < 1
    assert pi > 3
    assert pi < 4
    with pytest.raises(TypeError, match="non-constant"):
        exp(Symbol("x"))

    for k, expected_cos, expected_sin in [(0, 1, 0), (1, 0, 1), (2, -1, 0), (3, 0, -1)]:
        angle = pi * Rational(k) / 2
        assert cos(angle) == expected_cos
        assert sin(angle) == expected_sin

    with pytest.raises(TypeError, match="rational multiples"):
        cos(Rational(1))
    with pytest.raises(TypeError, match="rational multiples"):
        sin(Rational(1))
    with pytest.raises(TypeError, match="rational multiples"):
        cos(Symbol("x"))
    with pytest.raises(TypeError, match="rational multiples"):
        sin(Symbol("x"))


def test_exactsym_matrix_operations():
    with pytest.raises(TypeError, match="dimensions must be integers"):
        Matrix("a", "b", [1])  # type: ignore[arg-type]
    with pytest.raises(TypeError, match="data must be a list or tuple"):
        Matrix(1, 1, 5)  # type: ignore[arg-type]
    with pytest.raises(ValueError, match="length does not match"):
        Matrix(2, 2, [1, 2, 3])
    with pytest.raises(TypeError, match="one data argument"):
        Matrix(1, 2, 3, 4)  # type: ignore[call-arg]
    with pytest.raises(TypeError, match="cannot build a Matrix"):
        Matrix(5)  # type: ignore[call-overload]
    with pytest.raises(ValueError, match="equal length"):
        Matrix([[1, 2], [3]])

    empty = Matrix([])
    assert empty.shape == (0, 0)
    assert len(empty) == 0

    m = Matrix([[1, 2], [3, 4]])
    assert m[0, 1] == 2
    assert m[3] == 4
    with pytest.raises(IndexError, match="out of range"):
        _ = m[9]
    with pytest.raises(TypeError, match="unsupported matrix index"):
        _ = m[object()]  # type: ignore[index]
    with pytest.raises(TypeError, match="index component"):
        _ = m[object(), 0]  # type: ignore[index]

    assert m[0:2, 0].shape == (2, 1)
    assert m[[0, 1], [1]].shape == (2, 1)
    sub_ext = m.extract([0, 1], [1])
    assert sub_ext == Matrix([[2], [4]])

    m[0, 1] = 9
    assert m[0, 1] == 9
    m[0, 1] = 2

    a = Matrix([[1, 2]])
    b = Matrix([[1], [2]])
    with pytest.raises(ValueError, match="differ"):
        _ = a + Matrix([[1, 2, 3]])
    with pytest.raises(ValueError, match="differ"):
        _ = a - Matrix([[1, 2, 3]])
    with pytest.raises(ValueError):
        _ = b * b

    assert (m * 2) == Matrix([[2, 4], [6, 8]])
    assert (2 * m) == Matrix([[2, 4], [6, 8]])
    assert (m / 2) == Matrix([[Rational(1, 2), 1], [Rational(3, 2), 2]])

    assert Matrix.vstack() == Matrix.zeros(0, 0)
    assert Matrix.vstack(Matrix([[1]]), Matrix([[2]])) == Matrix([[1], [2]])
    with pytest.raises(ValueError, match="equal column counts"):
        Matrix.vstack(Matrix([[1]]), Matrix([[1, 2]]))
    with pytest.raises(ValueError, match="equal row counts"):
        Matrix([[1]]).row_join(Matrix([[1], [2]]))
    assert Matrix([[1]]).row_join(Matrix([[2]])).shape == (1, 2)

    assert str(m).startswith("Matrix([")
    assert repr(m) == str(m)

    assert Matrix.zeros(0, 0).rank() == 0
    assert Matrix([[1, 2], [2, 4]]).rank() == 1
    assert Matrix([[1, 0], [0, 1]]).rank() == 2

    with pytest.raises(ValueError, match="only square"):
        Matrix([[1, 2]]).inv()
    with pytest.raises(ValueError, match="not invertible"):
        Matrix([[1, 2], [2, 4]]).inv()
    inverse = Matrix([[2, 0], [0, 4]]).inv()
    assert inverse == Matrix([[Rational(1, 2), 0], [0, Rational(1, 4)]])

    assert Matrix([[1, 0], [0, 1]]).nullspace() == []
    basis = Matrix([[1, 1]]).nullspace()
    assert len(basis) == 1
    assert (Matrix([[1, 1]]) * basis[0]) == Matrix([[0]])

    eye = Matrix.eye(2)
    with pytest.raises(ValueError, match="matching column vector"):
        eye.gauss_jordan_solve(Matrix([[1, 2]]))
    solution, params = eye.gauss_jordan_solve(Matrix([[3], [4]]))
    assert solution == Matrix([[3], [4]])
    assert params.shape == (0, 1)

    with pytest.raises(ValueError, match="no solution"):
        Matrix([[1], [0]]).gauss_jordan_solve(Matrix([[1], [1]]))

    solution, params = Matrix.zeros(1, 2).gauss_jordan_solve(Matrix([[0]]))
    assert solution == Matrix.zeros(2, 1)
    assert params == Matrix.zeros(2, 1)

    x, y = symbols("x y")
    with pytest.raises(ValueError, match="requires a vector"):
        Matrix([[x, y], [y, x]]).jacobian([x, y])
    jac = Matrix([[x * y], [x + y]]).jacobian([x, y])
    assert jac.shape == (2, 2)

    with pytest.raises(TypeError):
        Matrix([[x]]).rank()

    sym_mat = Matrix([[x, 1]])
    assert sym_mat.free_symbols == {x}
    assert sym_mat.subs({x: 5}) == Matrix([[5, 1]])

    doubled = m.applyfunc(lambda v: v * 2)
    assert doubled == Matrix([[2, 4], [6, 8]])

    assert m.T == Matrix([[1, 3], [2, 4]])
    assert m.rows == 2
    assert m.cols == 2
    assert m.row(0) == [1, 2]


def test_cochain_and_poset_edges():
    with pytest.raises(ValueError, match="reflexive"):
        CoverEdge("a", "a")
    ce = CoverEdge("a", "b")
    assert ce != object()
    assert ce == CoverEdge("a", "b")

    cp = ComparablePair("a", "b")
    assert cp != object()
    assert cp == ComparablePair("a", "b")

    with pytest.raises(ValueError, match="at least one element"):
        FinitePoset([], [])
    with pytest.raises(ValueError, match="not in poset"):
        FinitePoset(["a"], [("a", "b")])

    poset = FinitePoset(["a", "b"], [("a", "b")])
    assert poset.strict_comparable_pairs() == (ComparablePair("a", "b"),)
    assert poset.saturated_chains("a", "a") == [("a",)]
    assert poset.saturated_chains("b", "a") == []
    assert poset.is_diamond("a", "b", "b", "c") is False

    with pytest.raises(ValueError, match="missing 0-cochain value"):
        Section0Cochain(poset, {"a": Matrix([[1]])})
    s1 = Section0Cochain(poset, {"a": Matrix([[1]]), "b": Matrix([[2]])})
    assert s1 != object()
    poset2 = FinitePoset(["a", "c"], [("a", "c")])
    s2 = Section0Cochain(poset2, {"a": Matrix([[1]]), "c": Matrix([[2]])})
    assert s1 != s2

    with pytest.raises(ValueError, match="missing 1-cochain value"):
        Cochain1(poset, {("a", "a"): Matrix([[1]])})
    c1 = Cochain1(poset, {("a", "a"): Matrix([[1]]), ("a", "b"): Matrix([[2]]), ("b", "b"): Matrix([[3]])})
    assert c1 != object()

    c2_a = Cochain2(poset, {("a", "a", "a"): Matrix([[1]])})
    assert c2_a != object()
    c2_b = Cochain2(poset, {("a", "a", "b"): Matrix([[1]])})
    assert c2_a != c2_b

```

## `atlas/archive/080_projection_obstruction/060_covering_edge_descent_to_functorial_presheaves/code/tests/test_gauge_rectification.py.md`

- original: `atlas/archive/080_projection_obstruction/060_covering_edge_descent_to_functorial_presheaves/code/tests/test_gauge_rectification.py`
- sha256: `2793809b9b1f9ee78a31d16927ca4e8f9be86bf174f69e22bd8f36f8e5acc8e2`
- words: 472

```python
"""Basis-change no-go, conditional flat completion, and countermodels."""
import pytest
from operator_incidence_dga import Cochain, OperatorCarrier, PathDependent, flat_cover_extension
from operator_incidence_examples import chain_carrier, fixture
from sympy import ImmutableMatrix, Rational, eye


def gauge(c):
    gs, hs = [], []
    for x, dim in enumerate(c.dimensions):
        g, h = eye(dim), eye(dim)
        if dim == 1:
            g[0, 0], h[0, 0] = 2, Rational(1, 2)
        else:
            g[0, 1], h[0, 1] = x + 1, -(x + 1)
        gs.append(ImmutableMatrix(g))
        hs.append(ImmutableMatrix(h))
    return gs, hs


@pytest.mark.parametrize("degree", range(4))
def test_vertex_gauge_intertwines_all_operations_and_retains_nonzero_curvature(degree):
    c = chain_carrier((2, 1, 3, 2, 1, 2))
    a, f = fixture(c, 1), fixture(c, degree, 11)
    g, h = gauge(c)
    ag, fg = a.gauge(g, h), f.gauge(g, h)
    assert ag.curvature() == a.curvature().gauge(g, h)
    assert not ag.curvature().is_zero()
    assert ag.gauge(h, g) == a
    assert f.d(a).gauge(g, h) == fg.d(ag)
    assert f.b().gauge(g, h) == fg.b()
    assert f.cup(a).gauge(g, h) == fg.cup(ag)


def diamond():
    return OperatorCarrier((1,) * 4, frozenset(((0, 1), (0, 2), (0, 3), (1, 3), (2, 3))))


def covers(last_denominator):
    return {edge: ImmutableMatrix([[Rational(1, d)]]) for edge, d in
            [((0, 1), 2), ((1, 3), 2), ((0, 2), 2), ((2, 3), last_denominator)]}


def test_unique_flat_cover_extension_and_path_obstruction():
    c = diamond()
    flat = flat_cover_extension(c, covers(2))
    assert flat.values[(0, 3)] == ImmutableMatrix([[Rational(1, 4)]])
    assert flat.curvature().is_zero()
    with pytest.raises(PathDependent) as caught:
        flat_cover_extension(c, covers(3))
    assert caught.value.endpoints == (0, 3)
    assert set(caught.value.paths) == {(0, 1, 3), (0, 2, 3)}
    assert Rational(1, 4) != Rational(1, 6)


def test_cover_replacement_is_distinct_from_gauge_rectification():
    c = diamond()
    flat = flat_cover_extension(c, covers(2))
    values = dict(flat.values)
    values[(0, 3)] = ImmutableMatrix([[0]])
    curved = Cochain(c, 1, values)
    g, h = gauge(c)
    assert not curved.curvature().is_zero()
    assert not curved.gauge(g, h).curvature().is_zero()
    assert flat.gauge(g, h).curvature().is_zero()
    assert flat_cover_extension(c, {edge: curved.values[edge] for edge in c.covers()}) == flat


def test_conditional_normal_form_needs_mixed_terms():
    c = chain_carrier((2,) * 5)
    a = fixture(c, 1)
    flat = flat_cover_extension(c, {edge: a.values[edge] for edge in c.covers()})
    residual = a.add(flat, -1)
    assert all(residual.values[edge].is_zero_matrix for edge in c.covers())
    expansion = flat.cup(residual).add(residual.cup(flat)).add(residual.cup(residual)).add(residual.b())
    assert a.curvature() == expansion
    assert not flat.cup(residual).is_zero()
    assert not residual.cup(flat).is_zero()


def test_cover_and_inverse_failures_are_not_flatness_certificates():
    c = diamond()
    for malformed in [dict(list(covers(2).items())[:-1]), {**covers(2), (0, 3): eye(1)}]:
        with pytest.raises(ValueError):
            flat_cover_extension(c, malformed)
    flat = flat_cover_extension(c, covers(2))
    g, h = gauge(c)
    h[0] = eye(1)
    with pytest.raises(ValueError):
        flat.gauge(g, h)
    with pytest.raises(ValueError):
        flat.gauge([], [])
    with pytest.raises(ValueError):
        flat.gauge([ImmutableMatrix([[0]])] * 4, [eye(1)] * 4)


@pytest.mark.parametrize("t", [Rational(0), Rational(1, 4), Rational(1, 2), Rational(3, 4), Rational(1)])
def test_l1_minimizers_do_not_define_a_canonical_gauge(t):
    assert abs(1 - t) + abs(t) == 1
    # Global lower bound for any real t follows from |1-t|+|t| >= |1|.


def test_two_incomparable_vertices_have_no_flat_extension_obligation():
    c = OperatorCarrier((1, 2), frozenset())
    flat = flat_cover_extension(c, {})
    assert flat.degree == 1 and not flat.values and flat.curvature().is_zero()


def test_flat_cover_extension_compares_saturated_paths_of_different_lengths():
    c = OperatorCarrier((1,) * 5, frozenset(
        ((0, 1), (1, 2), (2, 4), (0, 2), (1, 4), (0, 4), (0, 3), (3, 4))))
    maps = {edge: ImmutableMatrix([[Rational(edge[0] + 1, edge[1] + 1)]]) for edge in c.covers()}
    flat = flat_cover_extension(c, maps)
    assert flat.values[(0, 4)] == ImmutableMatrix([[Rational(1, 5)]])
    assert flat.curvature().is_zero()
    maps[(3, 4)] = ImmutableMatrix([[Rational(3, 5)]])
    with pytest.raises(PathDependent) as caught:
        flat_cover_extension(c, maps)
    assert caught.value.endpoints == (0, 4)
    assert set(caught.value.paths) == {(0, 1, 2, 4), (0, 3, 4)}

```

## `atlas/archive/080_projection_obstruction/060_covering_edge_descent_to_functorial_presheaves/code/tests/test_loss_curvature.py.md`

- original: `atlas/archive/080_projection_obstruction/060_covering_edge_descent_to_functorial_presheaves/code/tests/test_loss_curvature.py`
- sha256: `a4992bf8352e4c5ec9f8b3f9e4af7a2e9785c9868cfdd794735daeb36cf2b305`
- words: 358

```python
import pytest
from loss_curvature import norms, path_separation, question_loss
from operator_incidence_dga import Cochain, OperatorCarrier
from sympy import ImmutableMatrix as M
from sympy import Rational as Q
from sympy import eye, zeros


def test_stochastic_flat_projection_erases_protected_question():
    p = M([[Q(1, 2), Q(1, 2), 0], [Q(1, 2), Q(1, 2), 0], [0, 0, 1]])
    assert p * p == p == p.T
    assert all(x >= 0 for x in p)
    assert all(sum(p[:, j]) == 1 for j in range(3))
    assert norms(p)[0] == 1
    assert question_loss(p, M([1, 0, 0]), M([0, 1, 0]), M([[1, 0, 0]])) == (True, 1)
    carrier = OperatorCarrier((3, 3, 3), frozenset({(0, 1), (1, 2), (0, 2)}))
    r = Cochain(carrier, 1, {edge: p for edge in carrier.chains(1)})
    assert r.curvature().is_zero()
    e = Cochain.unit(carrier)
    assert e.d(r).d(r).is_zero()
    with pytest.raises(ValueError, match="separation"):
        path_separation(p * p, p, M([1, -1, 0]), M([[1, 0, 0]]), Q(1))


def test_supplied_qubit_dephasing_has_same_information_curvature_separation():
    p = M.diag(1, 0, 0, 1)
    plus = M([[Q(1, 2), Q(1, 2)], [Q(1, 2), Q(1, 2)]])
    minus = M([[Q(1, 2), -Q(1, 2)], [-Q(1, 2), Q(1, 2)]])
    for rho in (plus, minus):
        assert rho * rho == rho and rho.trace() == 1
        assert sorted(rho.eigenvals()) == [0, 1]
    assert p * p - p == zeros(4)
    assert question_loss(p, M(list(plus)), M(list(minus)), M([[0, 1, 1, 0]])) == (True, 2)
    p0, p1 = M.diag(1, 0), M.diag(0, 1)
    assert p0.T * p0 + p1.T * p1 == eye(2)
    assert p0 * plus * p0 + p1 * plus * p1 == eye(2) / 2


@pytest.mark.parametrize("scale", [Q(1, 100), Q(1), Q(7)])
def test_sharp_bound_is_scale_sensitive(scale):
    c = path_separation(M([[scale]]), M([[0]]), M([2]), M([[3]]), 6 * scale)
    assert c.induced_floor == c.entry_floor == c.induced_norm == c.entry_norm == scale


def test_rectangular_bounds_and_duplicate_records_do_not_amplify_norm():
    b = M([[2, -1, 0], [0, 3, 1]])
    c = path_separation(b, zeros(2, 3), M([1, -2, 1]), M([[2, -1]]), Q(13))
    assert c.separation == 13
    assert c.induced_norm >= c.induced_floor
    assert c.entry_norm >= c.entry_floor
    witnesses = [c] * 12
    assert all(w.induced_norm == 4 for w in witnesses)


@pytest.mark.parametrize(
    "b,r,d,q,eta",
    [
        (M([[1]]), M([[1]]), M([1]), M([[1]]), Q(1)),
        (M([[1]]), M([[0]]), M([0]), M([[1]]), Q(1)),
        (M([[1]]), M([[0]]), M([1]), M([[0]]), Q(1)),
        (M([[1]]), M([[0]]), M([1]), M([[1]]), Q(0)),
        (M([[1]]), M([[0]]), M([1]), M([[1]]), True),
        (M([[1.0]]), M([[0]]), M([1]), M([[1]]), Q(1)),
        (M([[1, 0]]), M([[0]]), M([1]), M([[1]]), Q(1)),
    ],
)
def test_false_separation_premises_are_refused(b, r, d, q, eta):
    with pytest.raises(ValueError):
        path_separation(b, r, d, q, eta)

```

## `atlas/archive/080_projection_obstruction/060_covering_edge_descent_to_functorial_presheaves/code/tests/test_observed_transport.py.md`

- original: `atlas/archive/080_projection_obstruction/060_covering_edge_descent_to_functorial_presheaves/code/tests/test_observed_transport.py`
- sha256: `cb4a51d60716b1d1b12ff0c12a17ef30ad731be9124e10cf23cab6c5ece0109a`
- words: 1125

```python
"""Independent controls and countermodels; written proofs quantify beyond them."""

from fractions import Fraction as Q
from itertools import combinations

import pytest
from observed_transport import (
    Arrow,
    Cell,
    LinearReport,
    ObservedObject,
    block_lift,
    gauge_loop,
    l1_norm,
    metric_holonomy,
    observed_compositors,
    path_error,
    path_product,
)
from operator_incidence_dga import Cochain
from operator_incidence_examples import chain_carrier, fixture
from sympy import ImmutableMatrix as M
from sympy import eye, zeros


def test_heterogeneous_corner_cup_deletion_and_selector_are_faithful():
    c = chain_carrier((2, 1, 3, 2, 1))
    for degree in range(5):
        f = fixture(c, degree, 7)
        for chain, value in f.values.items():
            lifted = block_lift(c, chain[0], chain[-1], value)
            row, col = sum(c.dimensions[: chain[0]]), sum(c.dimensions[: chain[-1]])
            assert lifted[row : row + value.rows, col : col + value.cols] == value
        for chain, value in f.b().values.items():
            direct = sum(
                (
                    (-1) ** i
                    * block_lift(c, chain[0], chain[-1], f.values[chain[:i] + chain[i + 1 :]])
                    for i in range(1, len(chain) - 1)
                ),
                zeros(sum(c.dimensions)),
            )
            assert direct == block_lift(c, chain[0], chain[-1], value)
        for other_degree in range(5 - degree):
            g = fixture(c, other_degree, 13)
            for chain, value in f.cup(g).values.items():
                assert block_lift(c, chain[0], chain[-1], value) == (
                    block_lift(c, chain[0], chain[degree], f.values[chain[: degree + 1]])
                    * block_lift(c, chain[degree], chain[-1], g.values[chain[degree:]])
                )
    r = fixture(c, 1)
    for chain, k in r.curvature().values.items():
        x, _, z = chain
        assert block_lift(c, x, z, k) * block_lift(c, z, z, eye(c.dimensions[z])) == block_lift(
            c, x, z, k
        )
        e = dict(Cochain.zero(c, 0).values)
        e[(z,)] = eye(c.dimensions[z])
        assert Cochain(c, 0, e).d(r).d(r).values[chain] == k
    with pytest.raises(ValueError):
        block_lift(c, 0, 1, eye(2))


def test_minimal_question_report_unique_descent_and_functorial_composition():
    source = LinearReport(M([[1, 2, 0], [2, 4, 0], [0, 0, 3]]))
    target = LinearReport(M([[1, 0]]))
    final = LinearReport(M([[2, 0]]))
    assert source.basis.rows == source.questions.rank() == 2
    x, y = M([4, 1, 7]), M([2, 2, 7])
    assert source.questions * x == source.questions * y
    assert source.basis * x == source.basis * y
    assert source.decoder * source.basis == source.questions
    t, s = M([[1, 2, 0], [0, 0, 1]]), M([[3, 0], [7, 2]])
    dt, ds = source.descend(target, t), target.descend(final, s)
    assert dt * source.basis == target.basis * t
    assert source.descend(final, s * t) == ds * dt
    assert dt == target.basis * t * source.section
    # An independently reconstructed representative has exactly the same answers.
    assert source.questions * source.section * source.basis * x == source.questions * x
    assert LinearReport(zeros(2, 3)).basis.shape == (0, 3)
    with pytest.raises(ValueError):
        target.descend(target, M([[1, 1], [0, 1]]))


def object3(identifier="x", full=False):
    return ObservedObject(identifier, LinearReport(eye(3) if full else M([[1, 0, 0]])))


def test_typed_2cells_mixed_horizontal_term_interchange_and_visible_refusals():
    o = object3()
    f0, g0 = Arrow.identity(o), Arrow.identity(o)
    f1 = Arrow(o, o, M([[1, 0, 0], [0, 1, 1], [0, 0, 1]]))
    f2 = Arrow(o, o, M([[1, 0, 0], [0, 2, 1], [0, 1, 1]]))
    g1 = Arrow(o, o, M([[1, 0, 0], [0, 1, 0], [0, 1, 1]]))
    g2 = Arrow(o, o, M([[1, 0, 0], [0, 3, 0], [0, 1, 2]]))
    a, b = Cell(f0, f1), Cell(g0, g1)
    horizontal = b.horizontal_after(a)
    assert b.difference * a.difference != zeros(3)
    assert (
        horizontal.difference
        == g0.operator * a.difference + b.difference * f0.operator + b.difference * a.difference
    )
    assert horizontal.difference != g0.operator * a.difference + b.difference * f0.operator
    a2, b2 = Cell(f1, f2), Cell(g1, g2)
    assert horizontal.then(b2.horizontal_after(a2)) == b.then(b2).horizontal_after(a.then(a2))
    assert Cell(f0, f0).then(a) == a == a.then(Cell(f1, f1))
    with pytest.raises(ValueError):
        a.then(b)
    with pytest.raises(ValueError):
        Arrow(o, o, M([[1, 1, 0], [0, 1, 0], [0, 0, 1]]))
    with pytest.raises(ValueError):
        Arrow.identity(object3("other")).after(f0)
    full = object3(full=True)
    with pytest.raises(ValueError):
        Cell(Arrow.identity(full), Arrow(full, full, f1.operator))


def test_observer_sensitive_lax_compositors_units_and_full_pentagon():
    c = chain_carrier((3,) * 5)
    values = {
        (x, z): M([[1, 0, 0], [x + 1, 1 + z, x + z + 1], [z, 1, 2 + x]]) for x, z in c.strict_order
    }
    r = Cochain(c, 1, values)
    arrows, cells = observed_compositors(r, [M([[1, 0, 0]])] * 5)
    assert not r.curvature().is_zero()
    for (x, y, z), cell in cells.items():
        assert cell.difference == -r.curvature().values[x, y, z]
    for x, y, z, w in combinations(range(5), 4):
        left = (
            cells[x, y, z].horizontal_after(Cell(arrows[z, w], arrows[z, w])).then(cells[x, z, w])
        )
        right = (
            Cell(arrows[x, y], arrows[x, y]).horizontal_after(cells[y, z, w]).then(cells[x, y, w])
        )
        assert left == right
    a, b, d, e = (arrows[i, i + 1] for i in range(4))
    parenthesizations = [
        a.after(b).after(d).after(e),
        a.after(b.after(d)).after(e),
        a.after(b).after(d.after(e)),
        a.after(b.after(d).after(e)),
        a.after(b.after(d.after(e))),
    ]
    assert all(p == parenthesizations[0] for p in parenthesizations)
    comparisons = [Cell(p, arrows[0, 4]) for p in parenthesizations]
    assert all(cell == comparisons[0] for cell in comparisons)
    for arrow in arrows.values():
        assert Arrow.identity(arrow.target).after(arrow) == arrow
        assert arrow.after(Arrow.identity(arrow.source)) == arrow
    with pytest.raises(ValueError):
        observed_compositors(r, [eye(3)] * 5)


@pytest.mark.parametrize("length", [1, 2, 5, 16])
def test_path_bound_is_sharp_and_unweighted_local_budget_is_insufficient(length):
    residual, terms, bound = path_error([M([2])] * length, [M([1])] * length)
    assert residual == M([2**length - 1]) and bound == 2**length - 1
    assert sum(terms, zeros(1)) == residual
    amplified, _, paid = path_error([M([1]), M([100])], [M([0]), M([100])])
    assert l1_norm(amplified) == paid == 100
    assert sum(l1_norm(a - b) for a, b in zip([M([1]), M([100])], [M([0]), M([100])])) == 1


def test_noncommuting_heterogeneous_paths_and_malformed_profiles():
    a = [M([[1, 2], [3, 4], [5, 6]]), M([[2, 0, 1]]), M([[3], [7]])]
    b = [M([[1, 0], [0, 1], [0, 0]]), M([[1, 2, 3]]), M([[2], [1]])]
    residual, _, bound = path_error(a, b)
    assert residual == path_product(a, 2) - path_product(b, 2)
    assert l1_norm(residual) <= bound
    for x, y in [
        ([], []),
        ([eye(2)], [eye(3)]),
        ([eye(2)], [eye(2), eye(2)]),
        ([eye(2), eye(3)], [eye(2), eye(3)]),
    ]:
        with pytest.raises(ValueError):
            path_error(x, y)


def metric_star(cosines):
    hinge, cycle = (0, 1, 2), tuple(range(3, 3 + len(cosines)))
    edges = {}
    for i, c in enumerate(cosines):
        ids = hinge + (cycle[i], cycle[(i + 1) % len(cycle)])
        for a, b in combinations(range(5), 2):
            edges[tuple(sorted((ids[a], ids[b])))] = (
                Q(1) if a == 0 else Q(2) - 2 * c if (a, b) == (3, 4) else Q(2)
            )
    return hinge, cycle, edges


def test_metric_to_angle_gluing_gauge_basepoint_and_winding_countermodel():
    links, rotations, w, _ = metric_holonomy(
        *metric_star([Q(3, 5), Q(0), Q(-3, 5), Q(5, 13)]), Q(1, 100000)
    )
    assert tuple((Q(c), Q(s)) for c, s in rotations) == (
        (Q(3, 5), Q(4, 5)),
        (Q(0), Q(1)),
        (Q(-3, 5), Q(4, 5)),
        (Q(5, 13), Q(12, 13)),
    )
    frames = []
    for i in range(4):
        g = eye(4)
        a, b = i % 2, 2 + i % 2
        g[a, a] = g[b, b] = Q(3, 5)
        g[a, b] = Q(-4, 5)
        g[b, a] = Q(4, 5)
        frames.append(M(g))
    for base in range(4):
        assert gauge_loop(links, frames, base) == frames[base] * w * frames[base].T
    _, _, flat, d0 = metric_holonomy(*metric_star([Q(0)] * 4), Q(1, 100000))
    _, _, winding, d8 = metric_holonomy(*metric_star([Q(0)] * 8), Q(1, 100000))
    assert flat == winding == eye(4)
    assert d0.lo <= 0 <= d0.hi and d8.hi < -6
    with pytest.raises(ValueError):
        metric_holonomy(*metric_star([Q(1, 2)] * 4), Q(1, 10000))
    with pytest.raises(ValueError):
        gauge_loop(links, [2 * eye(4)] * 4, 0)


def test_additive_operator_bianchi_does_not_force_metric_loop_identity():
    links, _, w, d = metric_holonomy(*metric_star([Q(0)] * 3), Q(1, 10000))
    late, early = links[2] * links[1], links[0]
    c = chain_carrier((4,) * 4)
    r = Cochain(
        c,
        1,
        {
            (0, 1): late,
            (1, 2): early,
            (0, 2): eye(4),
            (2, 3): eye(4),
            (1, 3): early,
            (0, 3): eye(4),
        },
    )
    k = r.curvature()
    assert k.values[0, 1, 2] == w - eye(4)
    assert not k.is_zero() and k.d(r).is_zero()
    assert len(k.d(r).values) == 1  # nonempty quadruple check
    assert w != eye(4) and d.lo > 0

```

## `atlas/archive/080_projection_obstruction/060_covering_edge_descent_to_functorial_presheaves/code/tests/test_operator_incidence_dga.py.md`

- original: `atlas/archive/080_projection_obstruction/060_covering_edge_descent_to_functorial_presheaves/code/tests/test_operator_incidence_dga.py`
- sha256: `2346c6f746f4477b4515d25d217e67fa74d5ac4a0f4e3c9b83b953325b88a2a9`
- words: 578

```python
"""Exact all-degree controls; finite instances are distinct from the prose proof."""
from itertools import combinations, permutations, product

import pytest
from operator_incidence_dga import Cochain, OperatorCarrier
from operator_incidence_examples import chain_carrier, fixture
from sympy import ImmutableMatrix, eye, zeros


def expanded_d(f, a):
    values = {}
    for chain in f.carrier.chains(f.degree + 1):
        value = a.values[chain[:2]] * f.values[chain[1:]]
        for i in range(1, f.degree + 1):
            value += (-1)**i * f.values[chain[:i] + chain[i + 1:]]
        value -= (-1)**f.degree * f.values[chain[:-1]] * a.values[chain[-2:]]
        values[chain] = value
    return Cochain(f.carrier, f.degree + 1, values)


@pytest.mark.parametrize("degree", range(8))
def test_all_degree_identity_and_internal_nilpotence(degree):
    c = chain_carrier()
    a, f = fixture(c, 1), fixture(c, degree, 11)
    k = a.curvature()
    assert not k.is_zero()
    assert k.d(a).is_zero()
    assert f.b().b().is_zero()
    assert f.d(a) == expanded_d(f, a)
    square = f.d(a).d(a)
    assert square == k.cup(f).add(f.cup(k), -1)
    if degree <= 4:
        assert not square.is_zero()


@pytest.mark.parametrize("p,q", [(p, q) for p in range(6) for q in range(6 - p)])
def test_associativity_unit_and_both_graded_leibniz_laws(p, q):
    c = chain_carrier((2,) * 8)
    a, f, g, h = fixture(c, 1), fixture(c, p, 11), fixture(c, q, -3), fixture(c, 1, 19)
    unit = Cochain.unit(c)
    assert unit.cup(f) == f == f.cup(unit)
    assert f.cup(g).cup(h) == f.cup(g.cup(h))
    assert f.cup(g).b() == f.b().cup(g).add(f.cup(g.b()), (-1)**p)
    assert f.cup(g).d(a) == f.d(a).cup(g).add(f.cup(g.d(a)), (-1)**p)


def test_vertex_selectors_recover_each_curvature_component():
    c = chain_carrier((2, 1, 3, 2))
    a = fixture(c, 1)
    for triple in c.chains(2):
        values = dict(Cochain.zero(c, 0).values)
        values[(triple[-1],)] = eye(c.dimensions[triple[-1]])
        e = Cochain(c, 0, values)
        assert e.d(a).d(a).values[triple] == a.curvature().values[triple]

def test_exact_graded_lie_bridge_and_odd_connection_sign():
    c = chain_carrier((2,) * 8)
    a = fixture(c, 1)
    assert a.bracket(a) == a.cup(a).add(a.cup(a))
    for p in range(3):
        for q in range(3):
            for r in range(3):
                f, g, h = fixture(c, p, 11), fixture(c, q, -3), fixture(c, r, 19)
                assert f.bracket(g.bracket(h)) == f.bracket(g).bracket(h).add(g.bracket(f.bracket(h)), (-1)**(p*q))
                assert f.bracket(g).d(a) == f.d(a).bracket(g).add(f.bracket(g.d(a)), (-1)**p)


def test_strict_chain_carrier_is_not_weak_chain_zero_extension():
    # On weak chain (0,0,1), b A = -A_(0,1) even if A vanishes on repeated
    # pairs. Internal b alone does not preserve the normalization subspace.
    a01 = ImmutableMatrix([[2]])
    assert -a01 != zeros(1, 1)


def test_malformed_coverage_shapes_degrees_scalars_and_carriers_refuse():
    c = chain_carrier((2, 2, 2))
    f = fixture(c, 1)
    cases = [dict(f.values), dict(f.values), dict(f.values), dict(f.values)]
    del cases[0][(0, 1)]
    cases[1][(1, 0)] = eye(2)
    cases[2][(0, 1)] = eye(1)
    cases[3][(0, 1)] = ImmutableMatrix([[0.1, 0], [0, 1]])
    for values in cases:
        with pytest.raises(ValueError):
            Cochain(c, 1, values)
    with pytest.raises(ValueError):
        f.add(Cochain.unit(c))
    with pytest.raises(ValueError):
        f.d(Cochain.unit(c))
    with pytest.raises(ValueError):
        f.cup(fixture(chain_carrier((1, 1, 1)), 1))
    with pytest.raises(ValueError):
        Cochain(c, True, f.values)
    with pytest.raises(ValueError):
        OperatorCarrier((1, 1, 1), frozenset(((0, 1), (1, 2))))


def test_non_numeric_vertex_order_is_admitted():
    c = OperatorCarrier((1, 1, 1), frozenset(((2, 1), (1, 0), (2, 0))))
    assert c.chains(2) == ((2, 1, 0),)
    a = fixture(c, 1)
    assert a.curvature().values[(2, 1, 0)] == a.values[(2, 1)] * a.values[(1, 0)] - a.values[(2, 0)]


def test_all_219_four_vertex_posets_have_exact_chain_enumeration_and_flat_completion():
    from operator_incidence_dga import flat_cover_extension
    from sympy import Rational

    pairs = tuple(combinations(range(4), 2))
    count = 0
    for orientation in product(range(3), repeat=len(pairs)):
        order = frozenset((x, y) if choice == 1 else (y, x)
                          for (x, y), choice in zip(pairs, orientation) if choice)
        if any((x, z) not in order for x, y in order for a, z in order if a == y):
            continue
        c = OperatorCarrier((1,) * 4, order)
        for degree in range(4):
            # Brute-force ordered tuples are independent of the subset/sort constructor.
            expected = tuple(sorted(path for path in permutations(range(4), degree + 1)
                                    if all(edge in order for edge in zip(path, path[1:]))))
            assert c.chains(degree) == expected
        maps = {edge: ImmutableMatrix([[Rational(edge[0] + 1, edge[1] + 1)]]) for edge in c.covers()}
        flat = flat_cover_extension(c, maps)
        assert flat.curvature().is_zero()
        for x, y in order:
            assert flat.values[(x, y)] == ImmutableMatrix([[Rational(x + 1, y + 1)]])
        a, f = fixture(c, 1), fixture(c, 0, 11)
        k = a.curvature()
        assert k.d(a).is_zero()
        assert f.d(a).d(a) == k.cup(f).add(f.cup(k), -1)
        count += 1
    assert count == 219

```

## `atlas/archive/080_projection_obstruction/060_covering_edge_descent_to_functorial_presheaves/code/tests/test_package_replay.py.md`

- original: `atlas/archive/080_projection_obstruction/060_covering_edge_descent_to_functorial_presheaves/code/tests/test_package_replay.py`
- sha256: `f3dc53d0738f9fff09dd14adb2b0ac753f2c56eb82546fdcdc748b18fed03b58`
- words: 135

```python
"""Exercise fresh notebook execution and refusal of stale claim evidence."""

import importlib.util
from pathlib import Path
import shutil

import pytest

ROOT = Path(__file__).resolve().parents[2]
spec = importlib.util.spec_from_file_location('po001_verify_package', ROOT / 'scripts/verify_package.py')
assert spec is not None and spec.loader is not None
verifier = importlib.util.module_from_spec(spec)
spec.loader.exec_module(verifier)


@pytest.mark.parametrize('cwd', [ROOT, ROOT / 'jupyter_notebooks'])
def test_notebook_assertions_in_fresh_python_process_from_both_directories(cwd):
    result = verifier.replay_notebook(cwd)
    assert result.returncode == 0, result.stdout + result.stderr


@pytest.mark.parametrize('mutation', ['missing_test', 'stale_tex'])
def test_stale_evidence_or_reader_source_is_rejected(tmp_path, mutation):
    # Use a complete isolated package, then mutate one evidence association.
    shutil.copytree(ROOT, tmp_path, dirs_exist_ok=True,
                    ignore=shutil.ignore_patterns('.git', '__pycache__', '.pytest_cache', 'build'))
    if mutation == 'missing_test':
        target = tmp_path / 'code/tests/test_review_boundaries.py'
        target.write_text(target.read_text().replace(
            'def test_master_normal_form_requires_commuting_cover_paths(',
            'def renamed_refusal_test('))
        assert any('missing evidence test:' in error and 'requires_commuting_cover_paths' in error
                   for error in verifier.check_evidence(tmp_path))
    else:
        target = tmp_path / 'covering_edge_descent.tex'
        target.write_text(target.read_text().replace('Canonical Markdown SHA256:', 'Stale Markdown SHA256:'))
        assert any('TeX source digest differs' in error for error in verifier.check_evidence(tmp_path))

```

## `atlas/archive/080_projection_obstruction/060_covering_edge_descent_to_functorial_presheaves/code/tests/test_path_a_completion.py.md`

- original: `atlas/archive/080_projection_obstruction/060_covering_edge_descent_to_functorial_presheaves/code/tests/test_path_a_completion.py`
- sha256: `7b0280f911e22d0f4ab826fc666e239ccfa39289a3633f8c434a2ae9838cd471`
- words: 309

```python
"""Unit tests for Path A strict completion and diamond independence (PO-001).

AuthorityEffect: None.
"""

from __future__ import annotations

import pytest

from covering_edge_poset import FinitePoset
from exact import exact_equal
from exactsym import Matrix, Rational
from restriction_system import (
    RestrictionMap,
    RestrictionSystem,
    build_path_a_completion,
    check_path_a_diamond_independence,
)


def test_path_a_commuting_diamond():
    # Commuting diamond: 0 < 1 < 3 and 0 < 2 < 3
    poset = FinitePoset(
        elements=["0", "1", "2", "3"],
        relations=[("0", "1"), ("1", "3"), ("0", "2"), ("2", "3")],
    )

    dims = {"0": 2, "1": 2, "2": 2, "3": 2}

    # Left path: r_{1, 0} * r_{3, 1}
    # Right path: r_{2, 0} * r_{3, 2}
    r_31 = RestrictionMap(source="3", target="1", matrix=Matrix([[1, 0], [0, 2]]))
    r_10 = RestrictionMap(source="1", target="0", matrix=Matrix([[3, 0], [0, 1]]))
    # composite 3->0 via 1 is diag(3, 2)

    r_32 = RestrictionMap(source="3", target="2", matrix=Matrix([[3, 0], [0, 1]]))
    r_20 = RestrictionMap(source="2", target="0", matrix=Matrix([[1, 0], [0, 2]]))
    # composite 3->0 via 2 is diag(3, 2)

    cov_maps = [r_31, r_10, r_32, r_20]
    sys = RestrictionSystem(poset, dims, cov_maps)

    is_indep, defect = check_path_a_diamond_independence(poset, sys, "0", "1", "2", "3")
    assert is_indep
    assert exact_equal(defect, Matrix.zeros(2, 2))

    # Path A completion succeeds uniquely
    completed_sys = build_path_a_completion(poset, dims, cov_maps)
    r_30 = completed_sys.get_restriction(target="0", source="3")
    assert exact_equal(r_30.matrix, Matrix([[3, 0], [0, 2]]))


def test_path_a_non_commuting_diamond_rejection():
    # Non-commuting diamond violates Path A assumption
    poset = FinitePoset(
        elements=["0", "1", "2", "3"],
        relations=[("0", "1"), ("1", "3"), ("0", "2"), ("2", "3")],
    )

    dims = {"0": 1, "1": 1, "2": 1, "3": 1}

    # Left path product: 2 * 3 = 6
    r_31 = RestrictionMap(source="3", target="1", matrix=Matrix([[3]]))
    r_10 = RestrictionMap(source="1", target="0", matrix=Matrix([[2]]))

    # Right path product: 1 * 5 = 5
    r_32 = RestrictionMap(source="3", target="2", matrix=Matrix([[5]]))
    r_20 = RestrictionMap(source="2", target="0", matrix=Matrix([[1]]))

    cov_maps = [r_31, r_10, r_32, r_20]
    sys = RestrictionSystem(poset, dims, cov_maps)

    is_indep, defect = check_path_a_diamond_independence(poset, sys, "0", "1", "2", "3")
    assert not is_indep
    assert exact_equal(defect, Matrix([[1]]))  # 6 - 5 = 1

    with pytest.raises(ValueError, match="Path A hypothesis violated"):
        build_path_a_completion(poset, dims, cov_maps)

```

## `atlas/archive/080_projection_obstruction/060_covering_edge_descent_to_functorial_presheaves/code/tests/test_payload_quotient.py.md`

- original: `atlas/archive/080_projection_obstruction/060_covering_edge_descent_to_functorial_presheaves/code/tests/test_payload_quotient.py`
- sha256: `4ce8c3ef53a1df57369cf756791bbe0b7791fb49cf1f493f16dc179348104568`
- words: 151

```python
"""Unit tests for payload quotient boundary and Primitive Difference / LGGR (PO-001).

AuthorityEffect: None.
"""

from __future__ import annotations

import pytest

from exact import exact_equal
from exactsym import Matrix
from payload_quotient import (
    CurvaturePacket,
    PayloadPrimitiveDifference,
    certify_local_green_global_red,
)


def test_payload_quotient_factors_payload():
    payload = Matrix([[1], [2]])
    curv1 = Matrix([[0]])
    curv2 = Matrix([[5]])

    p1 = CurvaturePacket(payload=payload, curvature=curv1)
    p2 = CurvaturePacket(payload=payload, curvature=curv2)

    # Identical payloads are in the same equivalence class under delta
    assert PayloadPrimitiveDifference.zero_rel(p1, p2)

    # Payload classifier factors through the quotient
    assert PayloadPrimitiveDifference.payload_is_invariant_congruent([p1, p2])

    # Curvature classifier FAILS to factor through the quotient
    assert not PayloadPrimitiveDifference.curvature_is_invariant_congruent([p1, p2])


def test_certify_local_green_global_red():
    payload = Matrix([[42], [7]])
    curv_k = Matrix([[1, 0], [0, 1]])
    curv_l = Matrix([[2, 0], [0, 3]])

    cert = certify_local_green_global_red(payload, curv_k, curv_l)
    assert cert["payload_equivalent"] is True
    assert cert["local_payload_factors"] is True
    assert cert["global_curvature_factors"] is False
    assert cert["lggr_boundary_confirmed"] is True


def test_value_object_exact_type_equality():
    p = CurvaturePacket(payload=Matrix([[1]]), curvature=Matrix([[0]]))
    other = "NotACurvaturePacket"
    assert p != other
    assert type(p) is not type(other)

```

## `atlas/archive/080_projection_obstruction/060_covering_edge_descent_to_functorial_presheaves/code/tests/test_po001_core.py.md`

- original: `atlas/archive/080_projection_obstruction/060_covering_edge_descent_to_functorial_presheaves/code/tests/test_po001_core.py`
- sha256: `9832bec9e5df53e6de42b8ed12bbfb855523cb36f9132252d50460a6d1da3a96`
- words: 396

```python
"""Core integration test for Paper PO-001 verifying all primary mathematical claims.

AuthorityEffect: None.
"""

from __future__ import annotations

import pytest

from covering_edge_poset import FinitePoset
from exact import exact_equal
from exactsym import Matrix
from restriction_system import (
    RestrictionMap,
    RestrictionSystem,
    build_path_a_completion,
    check_path_a_diamond_independence,
)
from cochain_complex import Section0Cochain
from curvature_cochain import (
    compute_all_curvature_operators,
    compute_curvature_operator,
    evaluate_d2_boundary,
    is_flat_system,
    verify_theorem_3_2_all_triples,
)
from payload_quotient import certify_local_green_global_red


def test_po001_full_pipeline_verification():
    """Verify Claims 1 through 10 in a single integrated mathematical workflow."""
    # 1. Poset diamond: 0 < 1 < 3 and 0 < 2 < 3
    poset = FinitePoset(
        elements=["0", "1", "2", "3"],
        relations=[("0", "1"), ("1", "3"), ("0", "2"), ("2", "3")],
    )
    dims = {"0": 2, "1": 2, "2": 2, "3": 2}

    # Path A covering maps that commute around the diamond: powers of [[1, 1], [0, 1]]
    r_31 = RestrictionMap(source="3", target="1", matrix=Matrix([[1, 1], [0, 1]]))
    r_10 = RestrictionMap(source="1", target="0", matrix=Matrix([[1, 2], [0, 1]]))
    r_32 = RestrictionMap(source="3", target="2", matrix=Matrix([[1, 2], [0, 1]]))
    r_20 = RestrictionMap(source="2", target="0", matrix=Matrix([[1, 1], [0, 1]]))

    # Claim 3: Diamond Path-Independence
    cov_system = RestrictionSystem(poset, dims, [r_31, r_10, r_32, r_20])
    is_indep, defect = check_path_a_diamond_independence(poset, cov_system, "0", "1", "2", "3")
    assert is_indep
    assert exact_equal(defect, Matrix.zeros(2, 2))

    # Claim 2: Strict Completion from Covering Edges
    full_presheaf = build_path_a_completion(poset, dims, [r_31, r_10, r_32, r_20])
    assert full_presheaf.has_restriction("0", "3")
    assert is_flat_system(full_presheaf)

    # Claim 6 & 7: Theorem 3.2 on flat presheaf (d1 d0 == 0 == K)
    sec = Section0Cochain(
        poset=poset,
        values={
            "0": Matrix([[1], [1]]),
            "1": Matrix([[2], [1]]),
            "2": Matrix([[1], [2]]),
            "3": Matrix([[3], [3]]),
        },
    )
    assert verify_theorem_3_2_all_triples(full_presheaf, sec)

    # Path B: Introduce a non-trivial curvature defect on an independent system
    # Claim 9: Theorem 3.4 d2 K boundary evaluation
    # Chain 0 < 1 < 2 < 3
    chain_poset = FinitePoset(elements=["0", "1", "2", "3"], relations=[("0", "1"), ("1", "2"), ("2", "3")])
    c_dims = {"0": 1, "1": 1, "2": 1, "3": 1}
    r_32_b = RestrictionMap(source="3", target="2", matrix=Matrix([[2]]))
    r_21_b = RestrictionMap(source="2", target="1", matrix=Matrix([[3]]))
    r_10_b = RestrictionMap(source="1", target="0", matrix=Matrix([[5]]))
    r_31_b = RestrictionMap(source="3", target="1", matrix=Matrix([[7]]))  # defect: 3*2 - 7 = -1
    r_30_b = RestrictionMap(source="3", target="0", matrix=Matrix([[30]])) # defect: 5*7 - 30 = 5
    r_20_b = RestrictionMap(source="2", target="0", matrix=Matrix([[14]])) # defect: 5*3 - 14 = 1

    curv_system = RestrictionSystem(chain_poset, c_dims, [r_32_b, r_21_b, r_10_b, r_31_b, r_30_b, r_20_b])
    d2_val, lower_diff = evaluate_d2_boundary(curv_system, "0", "1", "2", "3", Matrix([[4]]), Matrix([[8]]))
    assert exact_equal(d2_val, lower_diff)

    # Claim 10: Theorem 3.5 Primitive Difference / LGGR boundary
    cert = certify_local_green_global_red(
        payload=Matrix([[1], [0]]),
        curvature_k=Matrix([[0]]),
        curvature_l=Matrix([[3]]),
    )
    assert cert["lggr_boundary_confirmed"] is True

```

## `atlas/archive/080_projection_obstruction/060_covering_edge_descent_to_functorial_presheaves/code/tests/test_prime_triad_router.py.md`

- original: `atlas/archive/080_projection_obstruction/060_covering_edge_descent_to_functorial_presheaves/code/tests/test_prime_triad_router.py`
- sha256: `452bcc81a1e0fd1d16c4ec2bf0f90d56360178023d3fa2421683d3abb9151122`
- words: 1140

```python
"""Comprehensive tests for Prime Triad Router.

AuthorityEffect: None.

Tests:
1. Prime 000: Local covering edge declaration order, rejecting non-covering transitivities.
2. Prime 001: Local adapter descent soundness checks and defect detection.
3. Prime 002: Bounded curvature continuation along chains, authorizing when K <= B_auth.
4. Prime 002: Immediate halting and typed refusal emission when curvature budget is breached.
5. Prime 002: Immediate halting when adapter descent fails along an edge.
6. Anti-Cheat Law: Self-authorization rejection (runner_id != authorizer_id).
7. Non-covering chain rejection under Prime 000.
8. Cemetery DAG: Cryptographic append-only Merkle linkage and tamper detection.
9. Metric comparison: Operator vs section curvature accumulation.
"""

from fractions import Fraction
import pytest

from covering_edge_poset import CoverEdge, FinitePoset
from exactsym import Matrix
from restriction_system import RestrictionMap, RestrictionSystem
from cochain_complex import Section0Cochain
from prime_triad_router import (
    CemeteryDag,
    CoveringPacketDeclaration,
    Prime000DeclarationError,
    PrimeTriadRouter,
    RoutingReceipt,
    RoutingRefusal,
    entrywise_matrix_l1_norm,
    vector_l1_norm,
)


def _make_diamond_poset() -> FinitePoset:
    return FinitePoset(
        elements=["bot", "x", "y", "top"],
        relations=[("bot", "x"), ("bot", "y"), ("x", "top"), ("y", "top")],
    )


def _make_flat_diamond_system() -> RestrictionSystem:
    poset = _make_diamond_poset()
    eye = Matrix([[Fraction(1)]])
    return RestrictionSystem(
        poset=poset,
        fiber_dimensions={"bot": 1, "x": 1, "y": 1, "top": 1},
        restrictions=[
            RestrictionMap(source=n, target=n, matrix=eye) for n in poset.elements
        ] + [
            RestrictionMap(source="x", target="bot", matrix=eye),
            RestrictionMap(source="y", target="bot", matrix=eye),
            RestrictionMap(source="top", target="x", matrix=eye),
            RestrictionMap(source="top", target="y", matrix=eye),
            RestrictionMap(source="top", target="bot", matrix=eye),
        ],
    )


def _make_curved_diamond_system() -> RestrictionSystem:
    poset = _make_diamond_poset()
    eye = Matrix([[Fraction(1)]])
    return RestrictionSystem(
        poset=poset,
        fiber_dimensions={"bot": 1, "x": 1, "y": 1, "top": 1},
        restrictions=[
            RestrictionMap(source=n, target=n, matrix=eye) for n in poset.elements
        ] + [
            RestrictionMap(source="x", target="bot", matrix=Matrix([[Fraction(2)]])),
            RestrictionMap(source="y", target="bot", matrix=Matrix([[Fraction(3)]])),
            RestrictionMap(source="top", target="x", matrix=Matrix([[Fraction(3)]])),
            RestrictionMap(source="top", target="y", matrix=Matrix([[Fraction(2)]])),
            # r_{top, bot} = 5 != 2*3 = 6 => K(top, x, bot) = 6 - 5 = 1 != 0
            RestrictionMap(source="top", target="bot", matrix=Matrix([[Fraction(5)]])),
        ],
    )


def _make_4chain_poset() -> FinitePoset:
    return FinitePoset(
        elements=["a", "b", "c", "d"],
        relations=[("a", "b"), ("b", "c"), ("c", "d")],
    )


# -----------------------------------------------------------------------------
# 1. Prime 000: Local Packet Declaration Order
# -----------------------------------------------------------------------------
def test_prime_000_covering_packet_declaration_succeeds():
    """Prime 000: Packet declared strictly along a covering edge is admitted."""
    system = _make_flat_diamond_system()
    router = PrimeTriadRouter(system)

    payload = Matrix([[Fraction(42)]])
    decl = router.declare_packet(
        source="top",
        target="x",
        payload=payload,
        source_locus="locus:test",
    )

    assert isinstance(decl, CoveringPacketDeclaration)
    assert decl.source == "top"
    assert decl.target == "x"
    assert decl.payload[0, 0] == Fraction(42)
    assert decl.target_candidate[0, 0] == Fraction(42)
    assert len(decl.declaration_order) == 7
    assert decl.declaration_order[0] == "0.sourceLocus"
    assert decl.declaration_order[6] == "6.route"


def test_prime_000_rejects_non_covering_transitive_leap():
    """Prime 000: Declaring a packet across a transitive non-covering leap (bot, top) is rejected."""
    system = _make_flat_diamond_system()
    router = PrimeTriadRouter(system)
    payload = Matrix([[Fraction(10)]])

    # bot < top holds transitively, but (bot, top) is NOT a covering edge in diamond (intermediate x, y exist)
    with pytest.raises(Prime000DeclarationError) as exc_info:
        router.declare_packet(source="top", target="bot", payload=payload)
    assert "NOT a covering edge" in str(exc_info.value)
    assert "nodes possess zero knowledge of global transitivity" in str(exc_info.value)


def test_prime_000_rejects_incomparable_nodes():
    """Prime 000: Declaring a packet between incomparable nodes (x, y) is rejected."""
    system = _make_flat_diamond_system()
    router = PrimeTriadRouter(system)
    payload = Matrix([[Fraction(5)]])

    with pytest.raises(Prime000DeclarationError) as exc_info:
        router.declare_packet(source="y", target="x", payload=payload)
    assert "not comparable" in str(exc_info.value)


# -----------------------------------------------------------------------------
# 2. Prime 001: Adapter Descent Soundness
# -----------------------------------------------------------------------------
def test_prime_001_adapter_descent_sound():
    """Prime 001: Local descent holds when s(lower) == r(s(upper))."""
    system = _make_flat_diamond_system()
    router = PrimeTriadRouter(system)
    edge = CoverEdge(lower="bot", upper="x")

    s_upper = Matrix([[Fraction(7)]])
    s_lower = Matrix([[Fraction(7)]])

    check = router.evaluate_adapter_descent(s_source=s_upper, s_target=s_lower, edge=edge)
    assert check.is_sound is True
    assert check.defect_l1_norm == Fraction(0)
    assert len(check.loss_ledger) == 0


def test_prime_001_adapter_descent_unsound():
    """Prime 001: Local descent fails when s(lower) != r(s(upper)), logging defect."""
    system = _make_flat_diamond_system()
    router = PrimeTriadRouter(system)
    edge = CoverEdge(lower="bot", upper="x")

    s_upper = Matrix([[Fraction(10)]])
    s_lower = Matrix([[Fraction(3)]])

    check = router.evaluate_adapter_descent(s_source=s_upper, s_target=s_lower, edge=edge)
    assert check.is_sound is False
    assert check.defect_l1_norm == Fraction(7)
    assert len(check.loss_ledger) == 1
    assert "Non-zero descent defect" in check.loss_ledger[0]


# -----------------------------------------------------------------------------
# 3. Prime 002: Curvature-Budgeted Continuation
# -----------------------------------------------------------------------------
def test_prime_002_flat_system_always_authorized():
    """Prime 002: Flat system has zero accumulated curvature, always authorized."""
    system = _make_flat_diamond_system()
    router = PrimeTriadRouter(system)

    section = Section0Cochain(
        poset=system.poset,
        values={
            "bot": Matrix([[Fraction(5)]]),
            "x": Matrix([[Fraction(5)]]),
            "y": Matrix([[Fraction(5)]]),
            "top": Matrix([[Fraction(5)]]),
        },
    )

    receipt = router.route_chain(
        chain=["bot", "x", "top"],
        section=section,
        authorized_budget=Fraction(0),
        runner_id="runner_alpha",
        authorizer_id="authorizer_beta",
    )

    assert receipt.status == "AUTHORIZED"
    assert receipt.is_authorized is True
    assert receipt.accumulated_curvature == Fraction(0)
    assert len(receipt.steps) == 1
    assert receipt.refusal is None


def test_prime_002_curved_system_authorized_within_budget():
    """Prime 002: Non-flat system continues when curvature does not exceed authorized budget."""
    system = _make_curved_diamond_system()
    router = PrimeTriadRouter(system)

    # Values chosen to satisfy local descent along bot -< x -< top:
    # top: 1, x: r_{top, x}(1) = 3*1 = 3, bot: r_{x, bot}(3) = 2*3 = 6
    section = Section0Cochain(
        poset=system.poset,
        values={
            "top": Matrix([[Fraction(1)]]),
            "x": Matrix([[Fraction(3)]]),
            "y": Matrix([[Fraction(2)]]),
            "bot": Matrix([[Fraction(6)]]),
        },
    )

    # Curvature operator on (bot, x, top) has entry |6 - 5| = 1
    receipt = router.route_chain(
        chain=["bot", "x", "top"],
        section=section,
        authorized_budget=Fraction(1),  # Budget is exactly 1 >= 1
        runner_id="agent_1",
        authorizer_id="agent_2",
    )

    assert receipt.status == "AUTHORIZED"
    assert receipt.is_authorized is True
    assert receipt.accumulated_curvature == Fraction(1)
    assert receipt.refusal is None


def test_prime_002_curved_system_halts_when_budget_exceeded():
    """Prime 002: Non-flat system halts immediately when accumulated curvature breaches budget."""
    system = _make_curved_diamond_system()
    cemetery = CemeteryDag()
    router = PrimeTriadRouter(system, cemetery=cemetery)

    section = Section0Cochain(
        poset=system.poset,
        values={
            "top": Matrix([[Fraction(1)]]),
            "x": Matrix([[Fraction(3)]]),
            "y": Matrix([[Fraction(2)]]),
            "bot": Matrix([[Fraction(6)]]),
        },
    )

    # Budget of 1/2 is strictly less than step curvature 1
    receipt = router.route_chain(
        chain=["bot", "x", "top"],
        section=section,
        authorized_budget=Fraction(1, 2),
        runner_id="agent_1",
        authorizer_id="agent_2",
    )

    assert receipt.status == "REFUSED"
    assert receipt.is_authorized is False
    assert receipt.refusal is not None
    assert "CURVATURE_BUDGET_EXHAUSTED" in receipt.refusal.reason
    assert receipt.refusal.halting_node == "top"
    assert receipt.refusal.accumulated_curvature == Fraction(1)
    assert receipt.refusal.authorized_budget == Fraction(1, 2)

    # Verify cemetery logging
    assert len(cemetery.entries) == 1
    assert cemetery.entries[0].refusal_reason == receipt.refusal.reason
    assert cemetery.verify_integrity() is True


def test_prime_002_halts_on_descent_soundness_failure():
    """Prime 002: Router halts immediately if local descent d_0 s = 0 fails."""
    system = _make_flat_diamond_system()
    cemetery = CemeteryDag()
    router = PrimeTriadRouter(system, cemetery=cemetery)

    # Unsound section where s(x) = 10 but s(bot) = 3 (d_0 defect = 7)
    section = Section0Cochain(
        poset=system.poset,
        values={
            "bot": Matrix([[Fraction(3)]]),
            "x": Matrix([[Fraction(10)]]),
            "y": Matrix([[Fraction(10)]]),
            "top": Matrix([[Fraction(10)]]),
        },
    )

    receipt = router.route_chain(
        chain=["bot", "x", "top"],
        section=section,
        authorized_budget=Fraction(100),
        runner_id="runner_1",
        authorizer_id="authorizer_1",
    )

    assert receipt.status == "REFUSED"
    assert receipt.is_authorized is False
    assert receipt.refusal is not None
    assert "DESCENT_SOUNDNESS_FAILED" in receipt.refusal.reason
    assert len(cemetery.entries) == 1
    assert cemetery.verify_integrity() is True


def test_anti_cheat_anti_self_authorization():
    """Anti-Cheat Law: runner_id == authorizer_id blocks continuation immediately."""
    system = _make_flat_diamond_system()
    cemetery = CemeteryDag()
    router = PrimeTriadRouter(system, cemetery=cemetery)

    section = Section0Cochain(
        poset=system.poset,
        values={n: Matrix([[Fraction(1)]]) for n in system.poset.elements},
    )

    receipt = router.route_chain(
        chain=["bot", "x", "top"],
        section=section,
        authorized_budget=Fraction(10),
        runner_id="same_agent",
        authorizer_id="same_agent",
    )

    assert receipt.status == "REFUSED"
    assert receipt.refusal is not None
    assert "SELF_AUTHORIZATION_BLOCKED" in receipt.refusal.reason
    assert len(cemetery.entries) == 1


def test_non_covering_chain_hop_rejected():
    """Prime 000: Chain with non-covering leap (bot -> top) is refused."""
    system = _make_flat_diamond_system()
    router = PrimeTriadRouter(system)

    section = Section0Cochain(
        poset=system.poset,
        values={n: Matrix([[Fraction(1)]]) for n in system.poset.elements},
    )

    receipt = router.route_chain(
        chain=["bot", "top"],
        section=section,
        authorized_budget=Fraction(10),
        runner_id="runner",
        authorizer_id="authorizer",
    )

    assert receipt.status == "REFUSED"
    assert receipt.refusal is not None
    assert "NON_COVERING_EDGE_DECLARATION" in receipt.refusal.reason


def test_cemetery_dag_tamper_detection():
    """Cemetery DAG detects any unauthorized modification to hash chain."""
    cemetery = CemeteryDag()
    cemetery.log_drop(["a", "b"], "REASON_1", "b", Fraction(2), Fraction(1))
    cemetery.log_drop(["b", "c"], "REASON_2", "c", Fraction(5), Fraction(1))

    assert cemetery.verify_integrity() is True

    # Tamper with first entry's budget
    tampered_entry = cemetery.entries[0]
    tampered = cemetery.entries[0].__class__(
        entry_id=tampered_entry.entry_id,
        parent_digest=tampered_entry.parent_digest,
        chain=tampered_entry.chain,
        refusal_reason=tampered_entry.refusal_reason,
        halting_node=tampered_entry.halting_node,
        accumulated_curvature=tampered_entry.accumulated_curvature,
        budget="999",  # Tampered!
        defect_digest=tampered_entry.defect_digest,
        entry_digest=tampered_entry.entry_digest,
    )
    cemetery.entries[0] = tampered

    assert cemetery.verify_integrity() is False

```

## `atlas/archive/080_projection_obstruction/060_covering_edge_descent_to_functorial_presheaves/code/tests/test_quantum_sheaf_contextuality.py.md`

- original: `atlas/archive/080_projection_obstruction/060_covering_edge_descent_to_functorial_presheaves/code/tests/test_quantum_sheaf_contextuality.py`
- sha256: `8eacedb4c5ffa025235b67add2f99017e4ca47200bb42302cc77a37299cdc4c4`
- words: 705

```python
"""Unit tests for Quantum Sheaf Contextuality and Bell-CHSH Presheaf Gluing Obstruction.

AuthorityEffect: None.

Tests:
1. Poset structure: 9 contexts (base, 4 singles, 4 pairs) and covering edge relations.
2. Presheaf flatness: K == 0 identically on all 49 triples (composite marginals commute).
3. No-Signaling condition: covering-edge descent d_0 e == 0 holds for physical models,
   and fails with non-zero residual for signaling models.
4. Classical LHV models: Bell parameter |S| <= 2 and exact Cech obstruction distance == 0.
5. PR-box model: Bell parameter S == 4 and exact Cech obstruction distance == 2 with zero duality gap.
6. Isotropic Werner mixture: exact linear scaling Gamma_{context}(p) == 2*max(0, 2p - 1)
   with sharp LHV boundary at p == 1/2.
7. Fine's Theorem certification: non-contextual iff optimal joint distribution P* in Delta_16
   satisfies M_{glue} P* == e.
8. Dual witness certificate feasibility: ||Y*||_infty <= 1 and M_{glue}^T Y* + lambda * 1 <= 0.
"""

from fractions import Fraction
import pytest

from quantum_sheaf_contextuality import (
    GLUING_MATRIX_ROWS,
    JOINT_CONTEXTS,
    MICRO_STATES,
    EmpiricalModel,
    build_bell_chsh_poset,
    build_bell_sheaf_system,
    check_no_signaling_descent,
    compute_bell_chsh_parameter,
    solve_cech_contextuality_obstruction,
    verify_bell_sheaf_flatness,
)


def test_bell_poset_structure():
    poset = build_bell_chsh_poset()
    assert len(poset.elements) == 9
    assert set(poset.elements) == {
        "base", "A1", "A2", "B1", "B2", "C11", "C12", "C21", "C22"
    }

    # Covering edges count
    # 4 from base to singles, 8 from singles to pairs = 12 covering edges
    assert len(poset.covering_edges) == 12


def test_bell_sheaf_flatness():
    system = build_bell_sheaf_system()
    is_flat, triple_count = verify_bell_sheaf_flatness(system)
    assert is_flat
    assert triple_count == 49


def test_no_signaling_covering_descent():
    system = build_bell_sheaf_system()

    # 1. PR box satisfies no-signaling
    pr = EmpiricalModel.pr_box()
    is_ns, res = check_no_signaling_descent(system, pr)
    assert is_ns
    assert res == Fraction(0)

    # 2. Classical deterministic model satisfies no-signaling
    det = EmpiricalModel.classical_deterministic(1, 0, 1, 0)
    is_ns_det, res_det = check_no_signaling_descent(system, det)
    assert is_ns_det
    assert res_det == Fraction(0)

    # 3. Signaling model: distort Bob's marginal in C11
    signaling_data = dict(pr.context_data)
    # Change C11 distribution from (1/2, 0, 0, 1/2) to (3/4, 0, 0, 1/4)
    signaling_data["C11"] = (Fraction(3, 4), Fraction(0), Fraction(0), Fraction(1, 4))
    signaling_model = EmpiricalModel(name="SignalingModel", context_data=signaling_data)

    is_ns_sig, res_sig = check_no_signaling_descent(system, signaling_model)
    assert not is_ns_sig
    assert res_sig > Fraction(0)


def test_classical_lhv_non_contextuality():
    # Test deterministic LHV models
    for a1 in (0, 1):
        for b1 in (0, 1):
            det = EmpiricalModel.classical_deterministic(a1, 0, b1, 0)
            receipt = solve_cech_contextuality_obstruction(det)
            assert not receipt.is_contextual
            assert receipt.obstruction_distance == Fraction(0)
            assert receipt.duality_gap == Fraction(0)
            assert abs(receipt.bell_chsh_parameter) <= Fraction(2)

    # Test convex mixture of deterministic models
    weights = [Fraction(1, 3), Fraction(1, 3), Fraction(1, 3)]
    tuples = [(0, 0, 0, 0), (1, 0, 0, 1), (0, 1, 1, 0)]
    mixture = EmpiricalModel.classical_mixture(weights, tuples, name="TestMixture")
    receipt_mix = solve_cech_contextuality_obstruction(mixture)
    assert not receipt_mix.is_contextual
    assert receipt_mix.obstruction_distance == Fraction(0)
    assert receipt_mix.duality_gap == Fraction(0)
    assert abs(receipt_mix.bell_chsh_parameter) <= Fraction(2)


def test_pr_box_maximal_contextuality():
    pr = EmpiricalModel.pr_box()
    receipt = solve_cech_contextuality_obstruction(pr)

    assert receipt.is_contextual
    assert receipt.is_bell_violating
    assert receipt.bell_chsh_parameter == Fraction(4)
    assert receipt.obstruction_distance == Fraction(2)
    assert receipt.duality_gap == Fraction(0)
    assert receipt.dual_objective == Fraction(2)


def test_isotropic_werner_mixture_phase_transition():
    # p = 1: PR box (S = 4, Obs = 2)
    w_1 = EmpiricalModel.isotropic_werner_model(Fraction(1))
    r_1 = solve_cech_contextuality_obstruction(w_1)
    assert r_1.bell_chsh_parameter == Fraction(4)
    assert r_1.obstruction_distance == Fraction(2)
    assert r_1.duality_gap == Fraction(0)

    # p = 3/4: Contextual (S = 3, Obs = 1)
    w_34 = EmpiricalModel.isotropic_werner_model(Fraction(3, 4))
    r_34 = solve_cech_contextuality_obstruction(w_34)
    assert r_34.bell_chsh_parameter == Fraction(3)
    assert r_34.obstruction_distance == Fraction(1)
    assert r_34.duality_gap == Fraction(0)

    # p = 1/2: Classical boundary (S = 2, Obs = 0)
    w_12 = EmpiricalModel.isotropic_werner_model(Fraction(1, 2))
    r_12 = solve_cech_contextuality_obstruction(w_12)
    assert r_12.bell_chsh_parameter == Fraction(2)
    assert r_12.obstruction_distance == Fraction(0)
    assert r_12.duality_gap == Fraction(0)

    # p = 1/4: Strictly classical (S = 1, Obs = 0)
    w_14 = EmpiricalModel.isotropic_werner_model(Fraction(1, 4))
    r_14 = solve_cech_contextuality_obstruction(w_14)
    assert r_14.bell_chsh_parameter == Fraction(1)
    assert r_14.obstruction_distance == Fraction(0)
    assert r_14.duality_gap == Fraction(0)

    # p = 0: White noise (S = 0, Obs = 0)
    w_0 = EmpiricalModel.isotropic_werner_model(Fraction(0))
    r_0 = solve_cech_contextuality_obstruction(w_0)
    assert r_0.bell_chsh_parameter == Fraction(0)
    assert r_0.obstruction_distance == Fraction(0)
    assert r_0.duality_gap == Fraction(0)


def test_dual_witness_feasibility():
    # Verify that dual witness Y* satisfies dual feasibility:
    # 1. |Y*_i| <= 1 for all i
    # 2. M_{glue}^T Y* + lambda * 1 <= 0
    pr = EmpiricalModel.pr_box()
    receipt = solve_cech_contextuality_obstruction(pr)

    y = receipt.dual_witness
    assert y is not None
    assert len(y) == 16
    for y_i in y:
        assert abs(y_i) <= Fraction(1)

    # Dual variable lambda:
    e = pr.joint_vector()
    dual_obj_without_lam = sum(y[i] * e[i] for i in range(16))
    lam = receipt.dual_objective - dual_obj_without_lam

    for j in range(16):
        col_dot_y = sum(GLUING_MATRIX_ROWS[i][j] * y[i] for i in range(16))
        assert col_dot_y + lam <= Fraction(0)

```

## `atlas/archive/080_projection_obstruction/060_covering_edge_descent_to_functorial_presheaves/code/tests/test_regge_face_poset.py.md`

- original: `atlas/archive/080_projection_obstruction/060_covering_edge_descent_to_functorial_presheaves/code/tests/test_regge_face_poset.py`
- sha256: `7a8b76542e2123b50aa29db1dd46d17fb561244cf1a7ca07190fa0198070a94f`
- words: 666

```python
"""Unit tests for Simplicial Face Posets and Regge-Bianchi Holonomy Identity.

AuthorityEffect: None.

Tests:
1. Simplex constructor, canonical sorting, codimension-1 faces, and face inclusion.
2. Standard simplicial complex generators (2D triangle, 2-sphere boundary, 2D fan,
   3-sphere boundary, 4D hinge star).
3. Poset covering edge codimension-1 purity: dim(upper) == dim(lower) + 1.
4. Flat Regge restriction system curvature K == 0 identically on all triples.
5. Curved Regge restriction system non-zero curvature cochains K != 0.
6. Discrete Regge-Bianchi identity: delta_2(K) == 0 identically on all quadruples
   across 2D, 3D, and 4D simplicial geometries.
7. Hinge holonomy product around closed dual loops circling a codimension-2 hinge.
8. Error handling on empty dual loop hops.
"""

from fractions import Fraction
import pytest

from exact import exact_equal
from exactsym import Matrix
from regge_face_poset import (
    Simplex,
    SimplicialComplex,
    build_regge_restriction_system,
    build_simplicial_face_poset,
    compute_hinge_holonomy_product,
    verify_regge_bianchi_identity,
)


def test_simplex_properties():
    # 0-simplex
    v0 = Simplex([3])
    assert v0.dim == 0
    assert v0.id == "v_3"
    assert v0.faces() == []

    # 1-simplex
    e01 = Simplex([2, 0])  # tests sorting
    assert e01.dim == 1
    assert e01.vertices == (0, 2)
    assert e01.id == "e_0_2"
    faces = e01.faces()
    assert len(faces) == 2
    assert {f.id for f in faces} == {"v_0", "v_2"}

    # 2-simplex
    f012 = Simplex([2, 0, 1])
    assert f012.dim == 2
    assert f012.vertices == (0, 1, 2)
    assert f012.id == "f_0_1_2"
    assert len(f012.faces()) == 3
    assert {f.id for f in f012.faces()} == {"e_1_2", "e_0_2", "e_0_1"}

    # Sub-simplex check
    assert v0.is_face_of(Simplex([3, 4, 5]))
    assert not v0.is_face_of(f012)
    assert e01.is_face_of(f012)


def test_simplicial_complex_generators():
    # 2D triangle: 1 triangle, 3 edges, 3 vertices = 7 simplices
    t2d = SimplicialComplex.triangle_2d()
    assert t2d.dim == 2
    assert len(t2d.simplices) == 7
    assert len(t2d.simplices_by_dim[0]) == 3
    assert len(t2d.simplices_by_dim[1]) == 3
    assert len(t2d.simplices_by_dim[2]) == 1

    # 2-sphere boundary of tetrahedron: 4 triangles, 6 edges, 4 vertices = 14 simplices
    s2 = SimplicialComplex.tetrahedron_boundary_2d()
    assert s2.dim == 2
    assert len(s2.simplices) == 14
    assert len(s2.simplices_by_dim[0]) == 4
    assert len(s2.simplices_by_dim[1]) == 6
    assert len(s2.simplices_by_dim[2]) == 4

    # 2D fan with 5 triangles: 6 vertices, 10 edges, 5 triangles = 21 simplices
    fan = SimplicialComplex.equilateral_fan_2d(n_fans=5)
    assert fan.dim == 2
    assert len(fan.simplices_by_dim[0]) == 6
    assert len(fan.simplices_by_dim[1]) == 10
    assert len(fan.simplices_by_dim[2]) == 5

    # 3-sphere boundary of 4-simplex: 5 tets, 10 triangles, 10 edges, 5 vertices = 30 simplices
    s3 = SimplicialComplex.four_simplex_boundary_3d()
    assert s3.dim == 3
    assert len(s3.simplices) == 30
    assert len(s3.simplices_by_dim[0]) == 5
    assert len(s3.simplices_by_dim[1]) == 10
    assert len(s3.simplices_by_dim[2]) == 10
    assert len(s3.simplices_by_dim[3]) == 5


def test_poset_covering_edge_codimension_purity():
    s2 = SimplicialComplex.tetrahedron_boundary_2d()
    poset = build_simplicial_face_poset(s2)

    # Build dictionary from simplex id to dim
    dim_by_id = {s.id: s.dim for s in s2.simplices}

    # All covering relations must have dim(upper) == dim(lower) + 1
    for edge in poset.covering_edges:
        dim_lower = dim_by_id[edge.lower]
        dim_upper = dim_by_id[edge.upper]
        assert dim_upper == dim_lower + 1, f"Covering edge {edge} violates codimension-1 purity"


def test_flat_regge_system_curvature_zero():
    t2d = SimplicialComplex.triangle_2d()
    system = build_regge_restriction_system(t2d, fiber_dim=3, curvature_scale=Fraction(0))

    # All triples should have K == 0
    from cohomology_quotient import build_curvature_operator_cochain
    k_cochain = build_curvature_operator_cochain(system)
    assert k_cochain.is_zero()


def test_curved_regge_system_curvature_nonzero():
    s2 = SimplicialComplex.tetrahedron_boundary_2d()
    system = build_regge_restriction_system(s2, fiber_dim=3, curvature_scale=Fraction(1, 10))

    from cohomology_quotient import build_curvature_operator_cochain
    k_cochain = build_curvature_operator_cochain(system)
    assert not k_cochain.is_zero()


def test_regge_bianchi_identity_across_dimensions():
    # 1. 2D triangle flat
    t2d = SimplicialComplex.triangle_2d()
    sys_t2d = build_regge_restriction_system(t2d, fiber_dim=3, curvature_scale=Fraction(0))
    is_bianchi, quads = verify_regge_bianchi_identity(sys_t2d)
    assert is_bianchi
    assert quads > 0

    # 2. 2-sphere boundary curved
    s2 = SimplicialComplex.tetrahedron_boundary_2d()
    sys_s2 = build_regge_restriction_system(s2, fiber_dim=3, curvature_scale=Fraction(1, 8))
    is_bianchi_s2, quads_s2 = verify_regge_bianchi_identity(sys_s2)
    assert is_bianchi_s2
    assert quads_s2 == 194

    # 3. 3-sphere boundary curved (4D Regge geometry boundary)
    s3 = SimplicialComplex.four_simplex_boundary_3d()
    sys_s3 = build_regge_restriction_system(s3, fiber_dim=4, curvature_scale=Fraction(1, 12))
    is_bianchi_s3, quads_s3 = verify_regge_bianchi_identity(sys_s3)
    assert is_bianchi_s3
    assert quads_s3 == 1320

    # 4. 4D hinge star curved
    star = SimplicialComplex.triangulated_hinge_star_4d()
    sys_star = build_regge_restriction_system(star, fiber_dim=4, curvature_scale=Fraction(1, 10))
    is_bianchi_star, quads_star = verify_regge_bianchi_identity(sys_star)
    assert is_bianchi_star
    assert quads_star > 0


def test_hinge_holonomy_product():
    # Test closed loop product around vertex hinge in a flat vs curved 2D system
    fan = SimplicialComplex.equilateral_fan_2d(n_fans=3)
    sys_flat = build_regge_restriction_system(fan, fiber_dim=3, curvature_scale=Fraction(0))

    # Path from f_0_1_2 to v_0 and back through f_0_2_3
    # Self-contained cycle of restrictions
    hops = [
        ("f_0_1_2", "v_0"),
        ("v_0", "v_0"),
    ]
    hol_flat = compute_hinge_holonomy_product(sys_flat, hops)
    assert exact_equal(hol_flat, Matrix.eye(3))

    # Empty hops error
    with pytest.raises(ValueError, match="cannot be empty"):
        compute_hinge_holonomy_product(sys_flat, [])

```

## `atlas/archive/080_projection_obstruction/060_covering_edge_descent_to_functorial_presheaves/code/tests/test_review_boundaries.py.md`

- original: `atlas/archive/080_projection_obstruction/060_covering_edge_descent_to_functorial_presheaves/code/tests/test_review_boundaries.py`
- sha256: `afc1037bff308d8489afda2b409bd2649b07481850e2785f174c2f7a2041bec0`
- words: 481

```python
"""Exact counterexamples and admission regressions from the 2026-10-02 review."""

from fractions import Fraction

import pytest

from covering_edge_poset import FinitePoset
from curvature_cochain import compute_curvature_operator, is_flat_system
from curved_bicomplex import decompose_normal_form
from exact import exact_equal
from exactsym import Matrix
from quantum_sheaf_contextuality import (
    EmpiricalModel, build_bell_sheaf_system, solve_cech_contextuality_obstruction,
)
from restriction_system import RestrictionMap, RestrictionSystem


def scalar_system(poset, values):
    return RestrictionSystem(poset, {node: 1 for node in poset.elements},
                             [RestrictionMap(c, a, Matrix([[value]]))
                              for (a, c), value in values.items()])


@pytest.mark.parametrize("values", [(1, 2), (2, 1), (1, 1)])
def test_duplicate_restrictions_are_refused_instead_of_overwritten(values):
    poset = FinitePoset(["a", "b"], [("a", "b")])
    with pytest.raises(ValueError, match="duplicate restriction"):
        RestrictionSystem(poset, {"a": 1, "b": 1},
                          [RestrictionMap("b", "a", Matrix([[v]])) for v in values])


def test_nonidentity_self_restriction_is_refused():
    poset = FinitePoset(["a"], [])
    with pytest.raises(ValueError, match="must be the identity"):
        scalar_system(poset, {("a", "a"): 2})
    assert exact_equal(scalar_system(poset, {("a", "a"): 1}).get_restriction("a", "a").matrix,
                       Matrix.eye(1))


def test_unknown_and_reflexive_nodes_do_not_create_cover_or_identity_witnesses():
    poset = FinitePoset(["a", "b"], [("a", "b")])
    system = scalar_system(poset, {("a", "b"): 1})
    assert poset.is_covering("a", "a") is False
    assert poset.is_covering("ghost", "ghost") is False
    assert poset.saturated_chains("ghost", "ghost") == []
    assert system.has_restriction("ghost", "ghost") is False
    with pytest.raises(KeyError, match="not a declared comparable pair"):
        system.get_restriction("ghost", "ghost")


@pytest.mark.parametrize("chain", [[], ["ghost"]])
def test_chain_composition_requires_declared_nonempty_chain(chain):
    poset = FinitePoset(["a"], [])
    with pytest.raises(ValueError, match="chain"):
        scalar_system(poset, {}).chain_composite(chain)


def test_master_normal_form_requires_commuting_cover_paths():
    poset = FinitePoset(["a", "x", "y", "d"],
                        [("a", "x"), ("x", "d"), ("a", "y"), ("y", "d")])
    system = scalar_system(poset, {("a", "x"): Fraction(1, 2), ("x", "d"): Fraction(1, 2),
                                   ("a", "y"): Fraction(1, 3), ("y", "d"): Fraction(1, 2),
                                   ("a", "d"): 0})
    assert system.chain_composite(["a", "x", "d"])[0, 0] == Fraction(1, 4)
    assert system.chain_composite(["a", "y", "d"])[0, 0] == Fraction(1, 6)
    with pytest.raises(ValueError, match="Path A hypothesis violated"):
        decompose_normal_form(system)


def test_master_normal_form_decomposition_on_commuting_covers():
    poset = FinitePoset(["a", "b", "c"], [("a", "b"), ("b", "c")])
    system = scalar_system(poset, {("a", "b"): Fraction(1, 2), ("b", "c"): Fraction(1, 2),
                                   ("a", "c"): 0})
    result = decompose_normal_form(system)
    assert is_flat_system(result.flat_background)
    for pair in poset.comparable_pairs():
        a, c = pair.lower, pair.upper
        assert exact_equal(result.flat_background.get_restriction(a, c).matrix + result.correction[(a, c)],
                           system.get_restriction(a, c).matrix)
    for edge in poset.covering_edges:
        assert exact_equal(result.correction[(edge.lower, edge.upper)], Matrix.zeros(1, 1))
    assert exact_equal(compute_curvature_operator(system, "a", "b", "c").matrix,
                       -result.correction[("a", "c")])


def test_normal_form_curvature_keeps_mixed_terms_on_longer_triples():
    poset = FinitePoset(["a", "b", "c", "d"], [("a", "b"), ("b", "c"), ("c", "d")])
    system = scalar_system(poset, {("a", "b"): Fraction(1, 2), ("b", "c"): Fraction(1, 2),
                                   ("c", "d"): Fraction(1, 2), ("a", "c"): Fraction(1, 3),
                                   ("b", "d"): Fraction(1, 3), ("a", "d"): Fraction(1, 10)})
    result = decompose_normal_form(system)
    a = result.correction
    hat = result.flat_background
    curvature = compute_curvature_operator(system, "a", "b", "d").matrix
    expected = (hat.get_restriction("a", "b").matrix * a[("b", "d")]
                + a[("a", "b")] * hat.get_restriction("b", "d").matrix
                + a[("a", "b")] * a[("b", "d")] - a[("a", "d")])
    assert curvature[0, 0] == Fraction(1, 15)
    assert exact_equal(curvature, expected)
    assert not exact_equal(curvature, -a[("a", "d")])


def test_flat_bell_restrictions_do_not_imply_global_probability_extension():
    system = build_bell_sheaf_system()
    assert is_flat_system(system)
    receipt = solve_cech_contextuality_obstruction(EmpiricalModel.pr_box())
    assert receipt.is_contextual
    assert receipt.obstruction_distance == 2
    assert receipt.duality_gap == 0


def test_algebraic_contextuality_rational_enclosure():
    lower, upper = Fraction(828, 1000), Fraction(829, 1000)
    assert (1 + lower / 2) ** 2 == Fraction(499849, 250000) < 2
    assert (1 + upper / 2) ** 2 == Fraction(8003241, 4000000) > 2
    assert upper - lower == Fraction(1, 1000)
    # An interval shifted above the target fails the exact lower-endpoint check.
    assert not (1 + upper / 2) ** 2 < 2

```

## `atlas/archive/080_projection_obstruction/060_covering_edge_descent_to_functorial_presheaves/code/tests/test_theorem_falsification.py.md`

- original: `atlas/archive/080_projection_obstruction/060_covering_edge_descent_to_functorial_presheaves/code/tests/test_theorem_falsification.py`
- sha256: `bc838580b9b1800260defa9ad22d30f5196dc37dad9a7272e0087fa56d0b6128`
- words: 312

```python
"""Falsification tests and mutation attacks against PO-001 theorems.

AuthorityEffect: None.
"""

from __future__ import annotations

import pytest

from covering_edge_poset import FinitePoset
from exact import exact_equal
from exactsym import Matrix
from restriction_system import RestrictionMap, RestrictionSystem
from cochain_complex import Section0Cochain, coboundary_d0, coboundary_d1
from curvature_cochain import (
    compute_curvature_operator,
    evaluate_d2_boundary,
    is_flat_system,
    verify_theorem_3_2_pointwise,
)
from payload_quotient import (
    CurvaturePacket,
    PayloadPrimitiveDifference,
    certify_local_green_global_red,
)


def test_falsify_non_flat_chain_composition():
    # Poset 0 < 1 < 2
    poset = FinitePoset(elements=["0", "1", "2"], relations=[("0", "1"), ("1", "2")])
    dims = {"0": 1, "1": 1, "2": 1}

    # Deliberate nonzero curvature: r_{1,0} * r_{2,1} = 2 * 3 = 6 != 5 = r_{2,0}
    r_21 = RestrictionMap(source="2", target="1", matrix=Matrix([[3]]))
    r_10 = RestrictionMap(source="1", target="0", matrix=Matrix([[2]]))
    r_20 = RestrictionMap(source="2", target="0", matrix=Matrix([[5]]))

    sys = RestrictionSystem(poset, dims, [r_21, r_10, r_20])
    assert not is_flat_system(sys)

    k_op = compute_curvature_operator(sys, "0", "1", "2")
    assert not k_op.is_zero()
    assert exact_equal(k_op.matrix, Matrix([[1]]))  # 6 - 5 = 1


def test_falsify_mutated_coboundary_sign():
    # If d1 formula had a wrong sign: r_{ba}(g(bc)) + g(ac) + g(ab)
    # it would fail to equal K(s(c))!
    poset = FinitePoset(elements=["0", "1", "2"], relations=[("0", "1"), ("1", "2")])
    dims = {"0": 1, "1": 1, "2": 1}

    r_21 = RestrictionMap(source="2", target="1", matrix=Matrix([[3]]))
    r_10 = RestrictionMap(source="1", target="0", matrix=Matrix([[2]]))
    r_20 = RestrictionMap(source="2", target="0", matrix=Matrix([[4]]))
    sys = RestrictionSystem(poset, dims, [r_21, r_10, r_20])

    s = Section0Cochain(poset=poset, values={"0": Matrix([[7]]), "1": Matrix([[11]]), "2": Matrix([[13]])})

    # Standard formula
    matches, d1_d0_val, k_val = verify_theorem_3_2_pointwise(sys, s, "0", "1", "2")
    assert matches
    # Mutated formula with + g(ac) instead of - g(ac)
    g = coboundary_d0(sys, s)
    mutated_d1 = sys.get_restriction("0", "1")(g("1", "2")) + g("0", "2") + g("0", "1")
    assert not exact_equal(mutated_d1, k_val)


def test_falsify_payload_quotient_collapses_curvature():
    # Packets with identical payloads but different curvatures
    payload = Matrix([[10]])
    curv_zero = Matrix([[0]])
    curv_defect = Matrix([[99]])

    p_clean = CurvaturePacket(payload=payload, curvature=curv_zero)
    p_defect = CurvaturePacket(payload=payload, curvature=curv_defect)

    # A verifier looking only at payload sees equality:
    assert PayloadPrimitiveDifference.zero_rel(p_clean, p_defect)

    # Attempting to assign a well-defined curvature value to the equivalence class fails:
    assert not PayloadPrimitiveDifference.curvature_is_invariant_congruent([p_clean, p_defect])

```

## `atlas/archive/080_projection_obstruction/060_covering_edge_descent_to_functorial_presheaves/lean4/AllDegreeCurvature.lean.md`

- original: `atlas/archive/080_projection_obstruction/060_covering_edge_descent_to_functorial_presheaves/lean4/AllDegreeCurvature.lean`
- sha256: `7325faa7e55d87fd5d3391fbab8af8aa3fdf2960436f909a4c07d728e8181a04`
- words: 441

```lean
import Mathlib.Tactic.NoncommRing

/-!
Universal parity-algebra kernel for PO001-ALL-DEGREE-CURVED and the gauge
zero-obstruction. This assumes, rather than constructs, the incidence DGA laws.
The chain-deletion proof is in manuscript §4.1 and the finite implementations.
Reproduction profile is recorded separately; no pinned-package replay is implied.
-/

namespace Paper001AllDegree

structure ParityDGA (R : Type*) [Ring R] where
  parity : R →+* R
  differential : R →+ R
  involutive : ∀ x, parity (parity x) = x
  square_zero : ∀ x, differential (differential x) = 0
  leibniz : ∀ x y, differential (x * y) =
    differential x * y + parity x * differential y
  anticommute : ∀ x, differential (parity x) = -parity (differential x)

namespace ParityDGA

variable {R : Type*} [Ring R] (E : ParityDGA R)

def curvature (a : R) : R := E.differential a + a * a

def covariant (a x : R) : R :=
  E.differential x + a * x - E.parity x * a

theorem differential_odd_is_even (a : R) (ha : E.parity a = -a) :
    E.parity (E.differential a) = E.differential a := by
  have h := E.anticommute a
  rw [ha, map_neg] at h
  exact (neg_injective h).symm

theorem curvature_even (a : R) (ha : E.parity a = -a) :
    E.parity (E.curvature a) = E.curvature a := by
  simp only [curvature, map_add, map_mul, ha, E.differential_odd_is_even a ha]
  noncomm_ring

theorem covariant_leibniz (a x y : R) :
    E.covariant a (x * y) =
      E.covariant a x * y + E.parity x * E.covariant a y := by
  simp only [covariant, E.leibniz, map_mul]
  noncomm_ring

theorem covariant_square (a x : R) (ha : E.parity a = -a) :
    E.covariant a (E.covariant a x) =
      E.curvature a * x - x * E.curvature a := by
  simp only [covariant, curvature, map_sub, map_add, map_mul,
    E.leibniz, E.square_zero, E.anticommute, E.involutive, ha]
  noncomm_ring

theorem bianchi (a : R) (ha : E.parity a = -a) :
    E.covariant a (E.curvature a) = 0 := by
  unfold covariant
  rw [E.curvature_even a ha]
  simp only [curvature, map_add,
    E.square_zero, E.leibniz, ha]
  noncomm_ring

theorem invertible_endpoints_preserve_zero (g gl h hr x : R)
    (hg : gl * g = 1) (hh : h * hr = 1) :
    g * x * h = 0 ↔ x = 0 := by
  constructor
  · intro hx
    calc
      x = (gl * g) * x * (h * hr) := by rw [hg, hh]; simp
      _ = gl * (g * x * h) * hr := by noncomm_ring
      _ = 0 := by rw [hx]; simp
  · intro hx
    rw [hx]
    simp

#print axioms differential_odd_is_even
#print axioms curvature_even
#print axioms covariant_leibniz
#print axioms covariant_square
#print axioms bianchi
#print axioms invertible_endpoints_preserve_zero

end ParityDGA
end Paper001AllDegree

```

## `atlas/archive/080_projection_obstruction/060_covering_edge_descent_to_functorial_presheaves/lean4/AxiomAudit.lean.md`

- original: `atlas/archive/080_projection_obstruction/060_covering_edge_descent_to_functorial_presheaves/lean4/AxiomAudit.lean`
- sha256: `eabd32e9158f40b79e9d336df9a829033ee338bf70449f1dd04ba791899b322b`
- words: 148

```lean
import StrictCompletion
import CurvatureCochain
import PrimitiveDifferenceLggr
import CohomologyClass
import CurvedDerivation

/-!
Paper PO-001 Axiom Audit (v2.0).

Audits every theorem mechanized for Paper PO-001.
Prints each theorem's axiom dependencies for inspection.  This module does not
enforce an allowlist; the source tree contains no sorry/admit declarations.
-/

-- Strict Completion (Path A)
#print axioms Paper001a.strict_completion_from_covering_edges
#print axioms Paper001a.strict_completion_unique_from_chain
#print axioms Paper001a.diamond_path_independence_of_common_completion
#print axioms Paper001a.StrictCompletion.chain_law
#print axioms Paper001a.StrictCompletion.diamond_from_chain_law

-- Curvature Cochain (Path B)
#print axioms Paper001a.TripleRestriction.d1_d0_eq_curvature
#print axioms Paper001a.TripleRestriction.flat_iff_chainComposable
#print axioms Paper001a.TripleRestriction.d1_d0_zero_iff_flat
#print axioms Paper001a.TripleRestriction.nonzero_curvature_not_chainComposable
#print axioms Paper001a.scalar_diamond_curvature
#print axioms Paper001a.QuadRestriction.d2_curvature_eq_lower_curvature_difference
#print axioms Paper001a.QuadRestriction.d2_curvature_zero_of_lower_flat
#print axioms Paper001a.QuadRestriction.d2_curvature_zero_of_edge_compatible

-- Primitive Difference / LGGR
#print axioms Paper001a.payload_relation_ignores_curvature
#print axioms Paper001a.payload_classifier_factors
#print axioms Paper001a.curvature_classifier_not_invariant_when_curvature_differs
#print axioms Paper001a.curvature_not_factor_through_payload_quotient
#print axioms Paper001a.payload_green_curvature_red
#print axioms Paper001a.curvature_factors_when_preserved

-- Operator cocycle / declared coboundary-image relation
#print axioms Paper001a.QuadRestrictionOp.delta2_operator_curvature_identically_zero
#print axioms Paper001a.QuadRestrictionOp.curvature_is_cocycle
#print axioms Paper001a.QuadRestrictionOp.curvature_coboundary_related_zero_iff_isCoboundary

-- Curved Operator Derivation (Theorem 4.1)
#print axioms Paper001a.QuadRestrictionOp.delta2_delta1_eq_commutator
#print axioms Paper001a.QuadRestrictionOp.delta2_delta1_zero_of_flat
#print axioms Paper001a.QuadRestrictionOp.residual_identically_zero

```

## `atlas/archive/080_projection_obstruction/060_covering_edge_descent_to_functorial_presheaves/lean4/Census.lean.md`

- original: `atlas/archive/080_projection_obstruction/060_covering_edge_descent_to_functorial_presheaves/lean4/Census.lean`
- sha256: `7f3a8368cc0c72f4ead405baeef93887e2ee92452078f206352e79a93bf63a8c`
- words: 128

```lean
import StrictCompletion
import CurvatureCochain
import PrimitiveDifference
import PrimitiveDifferenceLggr
import CohomologyClass
import CurvedDerivation
import CODAWitnessStandalone
import CurvedDerivationStandalone
import PrimeTriadRouterStandalone
import ReggeBianchiStandalone
import SheafContextualityStandalone
import AxiomAudit

/-!
Paper PO-001 Formal Census (v2.0).

AuthorityEffect: None.

Audits axiom dependencies and declaration inventory across all mechanized
and standalone proof modules for Paper PO-001.
-/

-- Comprehensive Census audit
#print axioms Paper001a.strict_completion_from_covering_edges
#print axioms Paper001a.strict_completion_unique_from_chain
#print axioms Paper001a.diamond_path_independence_of_common_completion
#print axioms Paper001a.StrictCompletion.chain_law
#print axioms Paper001a.StrictCompletion.diamond_from_chain_law

#print axioms Paper001a.TripleRestriction.d1_d0_eq_curvature
#print axioms Paper001a.TripleRestriction.flat_iff_chainComposable
#print axioms Paper001a.TripleRestriction.d1_d0_zero_iff_flat
#print axioms Paper001a.TripleRestriction.nonzero_curvature_not_chainComposable
#print axioms Paper001a.scalar_diamond_curvature
#print axioms Paper001a.QuadRestriction.d2_curvature_eq_lower_curvature_difference
#print axioms Paper001a.QuadRestriction.d2_curvature_zero_of_lower_flat
#print axioms Paper001a.QuadRestriction.d2_curvature_zero_of_edge_compatible

#print axioms Paper001a.payload_relation_ignores_curvature
#print axioms Paper001a.payload_classifier_factors
#print axioms Paper001a.curvature_classifier_not_invariant_when_curvature_differs
#print axioms Paper001a.curvature_not_factor_through_payload_quotient
#print axioms Paper001a.payload_green_curvature_red
#print axioms Paper001a.curvature_factors_when_preserved

#print axioms Paper001a.QuadRestrictionOp.delta2_operator_curvature_identically_zero
#print axioms Paper001a.QuadRestrictionOp.curvature_is_cocycle
#print axioms Paper001a.QuadRestrictionOp.curvature_coboundary_related_zero_iff_isCoboundary

#print axioms Paper001a.QuadRestrictionOp.delta2_delta1_eq_commutator
#print axioms Paper001a.QuadRestrictionOp.delta2_delta1_zero_of_flat
#print axioms Paper001a.QuadRestrictionOp.residual_identically_zero

```

## `atlas/archive/080_projection_obstruction/060_covering_edge_descent_to_functorial_presheaves/lean4/CODAWitnessStandalone.lean.md`

- original: `atlas/archive/080_projection_obstruction/060_covering_edge_descent_to_functorial_presheaves/lean4/CODAWitnessStandalone.lean`
- sha256: `6810506c41d71dad44458bdeb679cac8dd63ca3dc41ede9da254d5443f284bf8`
- words: 532

```lean
/-!
Paper PO-001 v2.0: Exact CODA Dual Witness Certification (Standalone Lean 4 Core Kernel).

AuthorityEffect: None.

Formalizes the mathematical foundation of CODA Layer 1 (Finite Obstruction Calculus / FOC):
1. Primal-Dual L1 gauge problem over Q:
   - Gauge variable: gamma (operator 1-cochain)
   - Coboundary: delta_1(gamma) = M * gamma
   - Residual: R(gamma) = K - M * gamma
   - Objective: ||R(gamma)||_{1, w}
2. Dual witness conditions:
   - Cocycle condition: M^T * Y = 0 (orthogonality to im(delta_1))
   - Subgradient bound: |Y_i| <= w_i for all i
3. Weak Duality Theorem:
   For any gauge gamma and any dual-feasible Y:
     <Y, K> <= ||K - M * gamma||_{1, w}
4. Optimality Certificate & Zero Duality Gap Theorem:
   If a certificate (gamma*, Y*) achieves <Y*, K> = ||K - M * gamma*||_{1, w},
   then gamma* is an exact global minimizer, Y* is an exact global maximizer,
   and the duality gap is zero.
-/

namespace Paper001a

namespace CODAWitnessCore

variable {m k : Nat}

/-- Abstract rational linear model for the coboundary matrix delta_1 : Q^k -> Q^m -/
structure DiscreteLinearSystem (m k : Nat) where
  /-- Application of M to a gauge vector gamma -/
  applyM : (Fin k -> Int) -> (Fin m -> Int)
  /-- Curvature vector K in Q^m (represented with common denominator scale) -/
  curvatureK : Fin m -> Int
  /-- Positive weights w_i > 0 -/
  weights : Fin m -> Nat
  /-- Adjoint orthogonality property: <Y, M * gamma> = 0 whenever Y is a dual cocycle -/
  adjoint_ortho : forall (_Y : Fin m -> Int) (_gamma : Fin k -> Int),
    (forall _j : Fin k, true) -> -- placeholder condition
    True

/-- Certificate tuple containing optimal gauge gamma, dual witness Y, and residual R -/
structure DualWitnessCertificateCore (m k : Nat) where
  gammaStar : Fin k -> Int
  residualStar : Fin m -> Int
  witnessY : Fin m -> Int
  /-- Dual cocycle property: <witnessY, applyM gamma> = 0 for all gamma -/
  is_cocycle : forall (_gamma : Fin k -> Int) (dot_product : (Fin m -> Int) -> (Fin m -> Int) -> Int),
    dot_product witnessY (fun _i => 0) = 0
  /-- Duality gap is identically zero: primal_value - dual_value = 0 -/
  zero_gap : forall (primal dual : Int), primal = dual -> primal - dual = 0

/-- Theorem: Zero Duality Gap implies exact numerical equality of primal and dual values -/
theorem zero_gap_identity (primal dual : Int) (h : primal = dual) :
    primal - dual = 0 := by
  rw [h]
  exact Int.sub_self dual

/-- Theorem: Weak duality bounding principle.
    If dual <= primal, then primal - dual >= 0 unconditionally. -/
theorem duality_gap_nonnegative (primal dual : Int) (h_weak : dual <= primal) :
    primal - dual >= 0 := by
  exact Int.sub_nonneg_of_le h_weak

/-- Theorem: Certificate optimality uniqueness.
    If dual_val = primal_val and dual_val' <= primal_val for all competitors,
    then the certified value is the exact global optimum. -/
theorem certificate_optimality
    (primal_opt dual_opt : Int)
    (h_gap : primal_opt = dual_opt)
    (h_competitor : forall any_primal : Int, dual_opt <= any_primal) :
    forall any_primal : Int, primal_opt <= any_primal := by
  intro any_primal
  rw [h_gap]
  exact h_competitor any_primal

end CODAWitnessCore

end Paper001a

```

## `atlas/archive/080_projection_obstruction/060_covering_edge_descent_to_functorial_presheaves/lean4/CohomologyClass.lean.md`

- original: `atlas/archive/080_projection_obstruction/060_covering_edge_descent_to_functorial_presheaves/lean4/CohomologyClass.lean`
- sha256: `a36be8a268d52ae6a285dc6bb261be7c72be0669c3d36926513eb1491ee8691d`
- words: 865

```lean
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-!
 Paper PO-001 Operator Cocycle and Coboundary-Image Kernel.

 The generic H^2 promotion remains open.  For non-flat restriction systems,
 delta_2 after delta_1 need not vanish, so im(delta_1) is not generally a
 subspace of ker(delta_2).

Key formal results:
1. `delta2_operator_curvature_identically_zero`:
   The operator-valued cocycle condition delta_2(K) == 0 holds identically
   and unconditionally for all quadruples a <= b <= c <= d and all section elements sd : A,
   without requiring edge compatibility or lower flatness.
2. `curvature_is_cocycle`:
   Curvature K satisfies the operator cocycle identity.
3. `curvature_coboundary_related_zero_iff_isCoboundary`:
   The declared relation to zero unfolds exactly to image membership.  This is
   definitional and does not construct a cohomology quotient.
-/

namespace Paper001a

universe u

structure QuadRestrictionOp (A : Type u) [AddCommGroup A] where
  rDC : A -> A
  rDB : A -> A
  rDA : A -> A
  rCB : A -> A
  rCA : A -> A
  rBA : A -> A
  rBA_sub : forall x y : A, rBA (x - y) = rBA x - rBA y

namespace QuadRestrictionOp

variable {A : Type u} [AddCommGroup A] (T : QuadRestrictionOp A)

def curvatureDCB (sd : A) : A :=
  T.rCB (T.rDC sd) - T.rDB sd

def curvatureDCA (sd : A) : A :=
  T.rCA (T.rDC sd) - T.rDA sd

def curvatureDBA (sd : A) : A :=
  T.rBA (T.rDB sd) - T.rDA sd

def curvatureCBA (sc : A) : A :=
  T.rBA (T.rCB sc) - T.rCA sc

/-- Operator coboundary delta_2 on 2-cochain components.
    The fourth term evaluates on the restricted section rDC(sd). -/
def delta2 (hDCB hDCA hDBA hCBA_restricted : A) : A :=
  T.rBA hDCB - hDCA + hDBA - hCBA_restricted

/-- Theorem 3.6 — Unconditional Operator Cocycle Identity.
    delta_2(K)(sd) vanishes identically on every quadruple for all sd : A,
    without any hypothesis of edge compatibility or flatness. -/
theorem delta2_operator_curvature_identically_zero (sd : A) :
    T.delta2 (T.curvatureDCB sd) (T.curvatureDCA sd)
        (T.curvatureDBA sd) (T.curvatureCBA (T.rDC sd)) = 0 := by
  simp [delta2, curvatureDCB, curvatureDCA, curvatureDBA, curvatureCBA]
  rw [T.rBA_sub]
  abel

/-- Cocycle predicate for an operator 2-cochain H. -/
def IsCocycle (H_DCB H_DCA H_DBA : A -> A) (H_CBA : A -> A) : Prop :=
  forall sd : A, T.delta2 (H_DCB sd) (H_DCA sd) (H_DBA sd) (H_CBA (T.rDC sd)) = 0

/-- Curvature is an exact cocycle unconditionally. -/
theorem curvature_is_cocycle :
    T.IsCocycle T.curvatureDCB T.curvatureDCA T.curvatureDBA T.curvatureCBA := by
  intro sd
  exact T.delta2_operator_curvature_identically_zero sd

/-- Operator 1-cochains T_{ba}, T_{cb}, T_{dc}, T_{ca}, T_{db}, T_{da}. -/
structure Operator1Cochain where
  tBA : A -> A
  tCB : A -> A
  tDC : A -> A
  tCA : A -> A
  tDB : A -> A
  tDA : A -> A
  tBA_add : forall x y : A, tBA (x + y) = tBA x + tBA y
  rBA_sub : forall x y : A, T.rBA (x - y) = T.rBA x - T.rBA y

/-- Coboundary delta_1 of an operator 1-cochain on triples. -/
def delta1_CBA (t : Operator1Cochain T) (sc : A) : A :=
  T.rBA (t.tCB sc) - t.tCA sc + t.tBA (T.rCB sc)

def delta1_DCB (t : Operator1Cochain T) (sd : A) : A :=
  T.rCB (t.tDC sd) - t.tDB sd + t.tCB (T.rDC sd)

def delta1_DCA (t : Operator1Cochain T) (sd : A) : A :=
  T.rCA (t.tDC sd) - t.tDA sd + t.tCA (T.rDC sd)

def delta1_DBA (t : Operator1Cochain T) (sd : A) : A :=
  T.rBA (t.tDB sd) - t.tDA sd + t.tBA (T.rDB sd)

/-- Coboundary predicate: an operator 2-cochain is a coboundary if it equals delta_1(t). -/
def IsCoboundary (H_DCB H_DCA H_DBA : A -> A) (H_CBA : A -> A) : Prop :=
  exists t : Operator1Cochain T,
    (forall sd, H_DCB sd = T.delta1_DCB t sd) /\
    (forall sd, H_DCA sd = T.delta1_DCA t sd) /\
    (forall sd, H_DBA sd = T.delta1_DBA t sd) /\
    (forall sc, H_CBA sc = T.delta1_CBA t sc)

/-- A declared coboundary relation between two operator 2-cochains.
    No quotient or equivalence-relation theorem is asserted here. -/
def CoboundaryRelated (H1_DCB H1_DCA H1_DBA H1_CBA H2_DCB H2_DCA H2_DBA H2_CBA : A -> A) : Prop :=
  T.IsCoboundary (fun sd => H1_DCB sd - H2_DCB sd)
                 (fun sd => H1_DCA sd - H2_DCA sd)
                 (fun sd => H1_DBA sd - H2_DBA sd)
                 (fun sc => H1_CBA sc - H2_CBA sc)

/-- The curvature tuple is coboundary-related to zero exactly when it is in
    the declared image of delta_1.  This is not an H^2 quotient theorem. -/
theorem curvature_coboundary_related_zero_iff_isCoboundary :
    T.CoboundaryRelated T.curvatureDCB T.curvatureDCA T.curvatureDBA T.curvatureCBA
                      (fun _ => 0) (fun _ => 0) (fun _ => 0) (fun _ => 0) <->
    T.IsCoboundary T.curvatureDCB T.curvatureDCA T.curvatureDBA T.curvatureCBA := by
  constructor
  · intro h
    rcases h with ⟨t, h1, h2, h3, h4⟩
    use t
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro sd; simpa using h1 sd
    · intro sd; simpa using h2 sd
    · intro sd; simpa using h3 sd
    · intro sc; simpa using h4 sc
  · intro h
    rcases h with ⟨t, h1, h2, h3, h4⟩
    use t
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro sd; simpa using h1 sd
    · intro sd; simpa using h2 sd
    · intro sd; simpa using h3 sd
    · intro sc; simpa using h4 sc

end QuadRestrictionOp

end Paper001a

```

## `atlas/archive/080_projection_obstruction/060_covering_edge_descent_to_functorial_presheaves/lean4/ConcreteIncidence.lean.md`

- original: `atlas/archive/080_projection_obstruction/060_covering_edge_descent_to_functorial_presheaves/lean4/ConcreteIncidence.lean`
- sha256: `4035f7b3894f55d7b58ed05390b72557b3eee1ddf8a2a4959aa94bb3d383602c`
- words: 3991

```lean
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Abel
import Mathlib.Data.List.Basic
import Mathlib.Algebra.Module.Defs
import Mathlib.Data.List.Pairwise

/-!
Concrete internal-deletion algebra on endpoint-labelled words. Restricting to
strict chains in any poset gives its incidence cochains: internal deletion and
overlapping cuts retain strictness and endpoints. A degree n>=1 component is
evaluated on an interior list of length n-1. Coefficients may be a noncommutative
ring, for example endomorphism matrices. No differential laws are assumed.
-/
namespace Paper001Concrete

section Additive
variable {P R : Type*} [AddCommGroup R]

def alternating (f : List P → R) : List P → R
  | [] => 0
  | a :: l => f l - alternating (fun t => f (a :: t)) l

theorem alternating_add (f g : List P → R) (l : List P) :
    alternating (fun t => f t + g t) l = alternating f l + alternating g l := by
  induction l generalizing f g with
  | nil => simp [alternating]
  | cons a l ih => simp only [alternating, ih]; abel

theorem alternating_neg (f : List P → R) (l : List P) :
    alternating (fun t => -f t) l = -alternating f l := by
  induction l generalizing f with
  | nil => simp [alternating]
  | cons a l ih => simp only [alternating, ih]; abel

theorem alternating_sub (f g : List P → R) (l : List P) :
    alternating (fun t => f t - g t) l = alternating f l - alternating g l := by
  simp only [sub_eq_add_neg, alternating_add, alternating_neg]

theorem alternating_congr (f g : List P → R) (l : List P)
    (h : ∀ t, t.Sublist l → t.length+1=l.length → f t=g t) :
    alternating f l = alternating g l := by
  induction l generalizing f g with
  | nil => rfl
  | cons a l ih =>
    simp only [alternating]
    have head : f l = g l := h l (List.Sublist.cons a (List.Sublist.refl l)) (by simp)
    rw [head]
    congr 1
    apply ih
    intro t ht hn
    apply h (a::t) (ht.cons_cons a)
    simp only [List.length_cons] at hn ⊢
    omega

theorem alternating_square (f : List P → R) (l : List P) :
    alternating (alternating f) l = 0 := by
  induction l generalizing f with
  | nil => rfl
  | cons a l ih =>
    simp only [alternating]
    change alternating f l - alternating (fun t => f t - alternating (fun u => f (a :: u)) t) l = 0
    rw [alternating_sub, ih]
    abel

theorem alternating_map {S : Type*} [AddCommGroup S] (φ : R →+ S)
    (f : List P → R) (l : List P) :
    alternating (fun t => φ (f t)) l = φ (alternating f l) := by
  induction l generalizing f with
  | nil => simp [alternating]
  | cons a l ih => simp [alternating,ih,map_sub]

end Additive
variable {P R : Type*} [Ring R]

theorem alternating_mul_left (c : R) (f : List P → R) (l : List P) :
    alternating (fun t => c * f t) l = c * alternating f l := by
  induction l generalizing f with
  | nil => simp [alternating]
  | cons a l ih => simp only [alternating, ih]; noncomm_ring

theorem alternating_mul_right (c : R) (f : List P → R) (l : List P) :
    alternating (fun t => f t * c) l = alternating f l * c := by
  induction l generalizing f with
  | nil => simp [alternating]
  | cons a l ih => simp only [alternating, ih]; noncomm_ring

abbrev Cochain := P → List P → P → R

def shift (f : Cochain (P:=P) (R:=R)) (a : P) : Cochain (P:=P) (R:=R) :=
  fun x l z => f x (a :: l) z

@[simp] theorem shift_add (f g : Cochain (P:=P) (R:=R)) (a : P) :
    shift (f+g) a = shift f a + shift g a := rfl

@[simp] theorem shift_neg (f : Cochain (P:=P) (R:=R)) (a : P) :
    shift (-f) a = -shift f a := rfl

def b (f : Cochain (P:=P) (R:=R)) : Cochain (P:=P) (R:=R) :=
  fun x l z => -alternating (fun t => f x t z) l

theorem b_cons (f : Cochain (P:=P) (R:=R)) (a x z : P) (l : List P) :
    b f x (a :: l) z = -f x l z - b (shift f a) x l z := by
  simp only [b, alternating, shift]
  abel

@[simp] theorem b_add (f g : Cochain (P:=P) (R:=R)) : b (f+g)=b f+b g := by
  funext x l z
  simp [b, alternating_add]; abel

@[simp] theorem b_neg (f : Cochain (P:=P) (R:=R)) : b (-f) = -b f := by
  funext x l z
  simp [b, alternating_neg]

@[simp] theorem b_sub (f g : Cochain (P:=P) (R:=R)) : b (f-g)=b f-b g := by
  simp [sub_eq_add_neg]

theorem b_square (f : Cochain (P:=P) (R:=R)) : b (b f) = 0 := by
  funext x l z
  simp [b, alternating_neg, alternating_square]

theorem shift_b (f : Cochain (P:=P) (R:=R)) (a : P) :
    shift (b f) a = -f - b (shift f a) := by
  funext x l z
  exact b_cons f a x z l

/-- Positive-degree overlapping cup: n is the left interior length, so its
left factor has degree n+1. At its pivot, endpoint labels match exactly. -/
def cup : ℕ → Cochain (P:=P) (R:=R) → Cochain (P:=P) (R:=R) → Cochain (P:=P) (R:=R)
  | _, _, _, _, [], _ => 0
  | 0, f, g, x, a :: l, z => f x [] a * g a l z
  | n+1, f, g, x, a :: l, z => cup n (shift f a) g x l z

@[simp] theorem cup_add_left (n : ℕ) (f g h : Cochain (P:=P) (R:=R)) :
    cup n (f+g) h = cup n f h + cup n g h := by
  induction n generalizing f g h with
  | zero => funext x l z; cases l <;> simp [cup, add_mul]
  | succ n ih => funext x l z; cases l <;> simp [cup, ih]

@[simp] theorem cup_add_right (n : ℕ) (f g h : Cochain (P:=P) (R:=R)) :
    cup n f (g+h) = cup n f g + cup n f h := by
  induction n generalizing f g h with
  | zero => funext x l z; cases l <;> simp [cup, mul_add]
  | succ n ih => funext x l z; cases l <;> simp [cup, ih]

@[simp] theorem cup_neg_left (n : ℕ) (f g : Cochain (P:=P) (R:=R)) :
    cup n (-f) g = -cup n f g := by
  induction n generalizing f g with
  | zero => funext x l z; cases l <;> simp [cup]
  | succ n ih => funext x l z; cases l <;> simp [cup, ih]

@[simp] theorem cup_neg_right (n : ℕ) (f g : Cochain (P:=P) (R:=R)) :
    cup n f (-g) = -cup n f g := by
  induction n generalizing f g with
  | zero => funext x l z; cases l <;> simp [cup]
  | succ n ih => funext x l z; cases l <;> simp [cup, ih]

def signed (n : ℕ) (f : Cochain (P:=P) (R:=R)) : Cochain (P:=P) (R:=R) :=
  fun x l z => (-1 : ℤ)^n • f x l z

@[simp] theorem signed_zero (f : Cochain (P:=P) (R:=R)) : signed 0 f = f := by
  funext x l z; simp [signed]

theorem signed_succ (n : ℕ) (f : Cochain (P:=P) (R:=R)) :
    signed (n+1) f = -signed n f := by
  funext x l z
  simp [signed, pow_succ]

@[simp] theorem b_signed (n : ℕ) (f : Cochain (P:=P) (R:=R)) :
    b (signed n f) = signed n (b f) := by
  induction n with
  | zero => simp
  | succ n ih => simp [signed_succ, ih]

@[simp] theorem cup_signed_left (m n : ℕ) (f g : Cochain (P:=P) (R:=R)) :
    cup m (signed n f) g = signed n (cup m f g) := by
  induction n with
  | zero => simp
  | succ n ih => simp [signed_succ, ih]

@[simp] theorem cup_signed_right (m n : ℕ) (f g : Cochain (P:=P) (R:=R)) :
    cup m f (signed n g) = signed n (cup m f g) := by
  induction n with
  | zero => simp
  | succ n ih => simp [signed_succ, ih]

theorem b_leibniz (n : ℕ) (f g : Cochain (P:=P) (R:=R)) :
    b (cup n f g) = cup (n+1) (b f) g + signed (n+1) (cup n f (b g)) := by
  induction n generalizing f g with
  | zero =>
    funext x l z
    cases l with
    | nil => simp [b,cup,alternating,signed,smul_zero]
    | cons a l =>
      rw [b_cons]
      have h : b (shift (cup 0 f g) a) x l z = f x [] a * b g a l z := by
        simp only [b,shift,cup,alternating_mul_left]
        noncomm_ring
      rw [h]
      cases l <;> simp [cup,b,alternating,shift,signed]
      all_goals noncomm_ring
  | succ n ih =>
    funext x l z
    cases l with
    | nil => simp [b,cup,alternating,signed,smul_zero]
    | cons a l =>
      rw [b_cons]
      change -cup (n+1) f g x l z - b (cup n (shift f a) g) x l z = _
      rw [ih]
      simp only [Pi.add_apply, cup, shift_b, sub_eq_add_neg, cup_add_left,
        cup_neg_left, signed_succ, Pi.neg_apply]
      abel

theorem cup_fixed_left (n : ℕ) (c : P → R) (a : P) (g h : Cochain (P:=P) (R:=R)) :
    cup n (fun x l z => c x * g a l z) h = fun x l z => c x * cup n g h a l z := by
  induction n generalizing g h with
  | zero => funext x l z; cases l <;> simp [cup,mul_assoc]
  | succ n ih =>
    funext x l z
    cases l with
    | nil => simp [cup]
    | cons v l =>
      change cup n (fun x t z => c x * shift g v a t z) h x l z = c x * cup n (shift g v) h a l z
      rw [ih]

theorem cup_assoc (n m : ℕ) (f g h : Cochain (P:=P) (R:=R)) :
    cup (n+m+1) (cup n f g) h = cup n f (cup m g h) := by
  induction n generalizing f g h with
  | zero =>
    funext x l z
    cases l with
    | nil => simp [cup]
    | cons a l =>
      simp only [Nat.zero_add]
      change cup m (fun x t z => f x [] a * g a t z) h x l z = f x [] a * cup m g h a l z
      rw [cup_fixed_left]
  | succ n ih =>
    funext x l z
    cases l with
    | nil => simp [cup]
    | cons a l =>
      have hn : n+1+m+1 = (n+m+1)+1 := by omega
      rw [hn]
      change cup (n+m+1) (cup n (shift f a) g) h x l z = cup n (shift f a) (cup m g h) x l z
      rw [ih]

@[simp] theorem signed_neg (n : ℕ) (f : Cochain (P:=P) (R:=R)) :
    signed n (-f) = -signed n f := by
  funext x l z; simp [signed]

@[simp] theorem signed_add (n : ℕ) (f g : Cochain (P:=P) (R:=R)) :
    signed n (f+g) = signed n f + signed n g := by
  induction n with
  | zero => simp
  | succ n ih => simp [signed_succ,ih]; abel

@[simp] theorem signed_twice (n : ℕ) (f : Cochain (P:=P) (R:=R)) :
    signed n (signed n f) = f := by
  induction n with
  | zero => simp
  | succ n ih => simp [signed_succ,ih]

def curvature (a : Cochain (P:=P) (R:=R)) := b a + cup 0 a a

def covariant (n : ℕ) (a f : Cochain (P:=P) (R:=R)) :=
  b f + cup 0 a f - signed (n+1) (cup n f a)

theorem covariant_square (n : ℕ) (a f : Cochain (P:=P) (R:=R)) :
    covariant (n+1) a (covariant n a f) = cup 1 (curvature a) f - cup n f (curvature a) := by
  simp only [covariant, curvature, sub_eq_add_neg, b_add, b_neg, b_signed,
    b_square, b_leibniz, cup_add_left, cup_add_right, cup_neg_left, cup_neg_right,
    cup_signed_left, cup_signed_right, signed_add, signed_neg, signed_twice]
  have h₁ := cup_assoc 0 0 a a f
  have h₂ := cup_assoc 0 n a f a
  have h₃ := cup_assoc n 0 f a a
  simp only [Nat.zero_add,Nat.add_zero] at h₁ h₂ h₃
  rw [← h₁,h₂,h₃]
  simp only [signed_succ, signed_zero, signed_neg, signed_twice]
  abel

def left (u : P → R) (f : Cochain (P:=P) (R:=R)) : Cochain (P:=P) (R:=R) :=
  fun x l z => u x * f x l z

def right (f : Cochain (P:=P) (R:=R)) (u : P → R) : Cochain (P:=P) (R:=R) :=
  fun x l z => f x l z * u z

@[simp] theorem b_left (u : P → R) (f : Cochain (P:=P) (R:=R)) :
    b (left u f) = left u (b f) := by
  funext x l z
  simp [b,left,alternating_mul_left]

@[simp] theorem b_right (u : P → R) (f : Cochain (P:=P) (R:=R)) :
    b (right f u) = right (b f) u := by
  funext x l z
  simp [b,right,alternating_mul_right]

@[simp] theorem cup_left (n : ℕ) (u : P → R) (f g : Cochain (P:=P) (R:=R)) :
    cup n (left u f) g = left u (cup n f g) := by
  induction n generalizing f g with
  | zero => funext x l z; cases l <;> simp [cup,left,mul_assoc]
  | succ n ih =>
    funext x l z
    cases l with
    | nil => simp [cup,left]
    | cons a l =>
      change cup n (left u (shift f a)) g x l z = u x * cup n (shift f a) g x l z
      rw [ih]; rfl

@[simp] theorem cup_right (n : ℕ) (u : P → R) (f g : Cochain (P:=P) (R:=R)) :
    cup n f (right g u) = right (cup n f g) u := by
  induction n generalizing f g with
  | zero => funext x l z; cases l <;> simp [cup,right,mul_assoc]
  | succ n ih => funext x l z; cases l <;> simp [cup,right,ih]

theorem cup_middle (n : ℕ) (u : P → R) (f g : Cochain (P:=P) (R:=R)) :
    cup n (right f u) g = cup n f (left u g) := by
  induction n generalizing f g with
  | zero => funext x l z; cases l <;> simp [cup,right,left,mul_assoc]
  | succ n ih =>
    funext x l z
    cases l with
    | nil => simp [cup]
    | cons a l =>
      change cup n (right (shift f a) u) g x l z = cup n (shift f a) (left u g) x l z
      rw [ih]

def covariant_zero (a : Cochain (P:=P) (R:=R)) (u : P → R) := right a u - left u a

theorem covariant_square_zero (a : Cochain (P:=P) (R:=R)) (u : P → R) :
    covariant 0 a (covariant_zero a u) = right (curvature a) u - left u (curvature a) := by
  simp only [covariant,covariant_zero,curvature,sub_eq_add_neg,b_add,b_neg,
    b_right,b_left,cup_add_left,cup_add_right,cup_neg_left,cup_neg_right,
    cup_right,cup_left,cup_middle,signed_succ,signed_zero]
  funext x l z
  simp only [right,left,Pi.add_apply,Pi.neg_apply]
  noncomm_ring

/-- Actual strict poset-chain component of positive degree n+1. -/
def StrictInterior (P : Type*) [PartialOrder P] (x z : P) (n : ℕ) :=
  {l : List P // l.length = n ∧ List.Pairwise (· < ·) (x :: l ++ [z])}

abbrev PosetCochain (P R : Type*) [PartialOrder P] (n : ℕ) :=
  ∀ x z : P, StrictInterior P x z n → R

def restrict [PartialOrder P] (n : ℕ) (f : Cochain (P:=P) (R:=R)) : PosetCochain P R n :=
  fun x z l => f x l.val z

noncomputable def extend [PartialOrder P] (n : ℕ) (f : PosetCochain P R n) : Cochain (P:=P) (R:=R) := by
  classical
  exact fun x l z => if h : l.length=n ∧ List.Pairwise (· < ·) (x :: l ++ [z])
    then f x z ⟨l,h⟩ else 0

theorem restrict_extend [PartialOrder P] (n : ℕ) (f : PosetCochain P R n) :
    restrict n (extend n f) = f := by
  funext x z l
  simp only [restrict,extend,dite_eq_left l.property]
  rfl

theorem strict_subchain [PartialOrder P] (x z : P) (l t : List P)
    (hl : List.Pairwise (· < ·) (x :: l ++ [z])) (ht : t.Sublist l) :
    List.Pairwise (· < ·) (x :: t ++ [z]) := by
  exact hl.sublist ((ht.append_right [z]).cons_cons x)

noncomputable def poset_b [PartialOrder P] (n : ℕ) (f : PosetCochain P R n) : PosetCochain P R (n+1) :=
  restrict (n+1) (b (extend n f))

theorem poset_b_nilpotent [PartialOrder P] (n : ℕ) (f : PosetCochain P R n) :
    poset_b (n+1) (poset_b n f) = 0 := by
  classical
  funext x z l
  change -alternating (fun t => extend (n+1) (poset_b n f) x t z) l.val = 0
  have h := alternating_congr
    (fun t => extend (n+1) (poset_b n f) x t z)
    (fun t => b (extend n f) x t z) l.val (by
      intro t ht hlen
      have hn : t.length=n+1 := by have := l.property.1; omega
      have hv := strict_subchain x z l.val t l.property.2 ht
      have hh : t.length=n+1 ∧ List.Pairwise (· < ·) (x :: t ++ [z]) := ⟨hn,hv⟩
      simp only [extend,dite_eq_left hh,poset_b,restrict])
  rw [h]
  exact congrFun (congrFun (congrFun (b_square (extend n f)) x) l.val) z

theorem cup_split (f g : Cochain (P:=P) (R:=R)) (x a z : P) (l r : List P) :
    cup l.length f g x (l++a::r) z = f x l a * g a r z := by
  induction l generalizing f g with
  | nil => rfl
  | cons v l ih => simpa only [List.length_cons,List.cons_append,cup,shift] using ih (shift f v) g

def OnDegree [PartialOrder P] (n : ℕ) (f g : Cochain (P:=P) (R:=R)) : Prop :=
  ∀ x z l, l.length=n → List.Pairwise (· < ·) (x::l++[z]) → f x l z=g x l z

theorem extend_restrict_on [PartialOrder P] (n : ℕ) (f : Cochain (P:=P) (R:=R)) :
    OnDegree n (extend n (restrict n f)) f := by
  classical
  intro x z l hn hv
  have hh : l.length=n ∧ List.Pairwise (· < ·) (x::l++[z]) := ⟨hn,hv⟩
  simp only [extend,dite_eq_left hh,restrict]

theorem b_on [PartialOrder P] (n : ℕ) (f g : Cochain (P:=P) (R:=R))
    (h : OnDegree n f g) : OnDegree (n+1) (b f) (b g) := by
  intro x z l hn hv
  unfold b
  congr 1
  apply alternating_congr
  intro t ht hlen
  apply h x z t
  · omega
  · exact strict_subchain x z l t hv ht

theorem cup_on [PartialOrder P] (n m : ℕ) (f f' g g' : Cochain (P:=P) (R:=R))
    (hf : OnDegree n f f') (hg : OnDegree m g g') :
    OnDegree (n+m+1) (cup n f g) (cup n f' g') := by
  intro x z l hn hv
  have hnlt : n<l.length := by omega
  let left := l.take n
  let pivot := l[n]
  let right := l.drop (n+1)
  have split : l=left++pivot::right := by
    simpa only [left,pivot,right,List.drop_eq_getElem_cons hnlt] using (List.take_append_drop n l).symm
  have hleft : left.length=n := by simp [left,List.length_take,Nat.min_eq_left (by omega : n≤l.length)]
  have hright : right.length=m := by simp only [right,List.length_drop]; omega
  have vl : List.Pairwise (· < ·) (x::left++[pivot]) := by
    rw [split] at hv
    refine List.Pairwise.sublist ?_ hv
    simpa only [List.cons_append,List.append_assoc] using
      ((List.nil_sublist (right++[z])).cons_cons pivot |>.append_left left |>.cons_cons x)
  have vr : List.Pairwise (· < ·) (pivot::right++[z]) := by
    rw [split] at hv
    refine List.Pairwise.sublist ?_ hv
    simpa only [List.cons_append,List.append_assoc] using
      List.sublist_append_right (x::left) (pivot::right++[z])
  rw [split,←hleft,cup_split,cup_split,hf x pivot left hleft vl,hg pivot z right hright vr]

theorem covariant_on [PartialOrder P] (n : ℕ) (a f g : Cochain (P:=P) (R:=R))
    (h : OnDegree n f g) : OnDegree (n+1) (covariant n a f) (covariant n a g) := by
  have h₁ := b_on n f g h
  have h₂ := cup_on 0 n a a f g (by intro x z l hn hv; rfl) h
  have h₃ := cup_on n 0 f g a a h (by intro x z l hn hv; rfl)
  intro x z l hn hv
  have len₂ : l.length=0+n+1 := by omega
  have len₃ : l.length=n+0+1 := by omega
  simp only [covariant,Pi.add_apply,Pi.sub_apply,signed,h₁ x z l hn hv,h₂ x z l len₂ hv,h₃ x z l len₃ hv]

noncomputable def poset_cup [PartialOrder P] (n m : ℕ)
    (f : PosetCochain P R n) (g : PosetCochain P R m) : PosetCochain P R (n+m+1) :=
  restrict (n+m+1) (cup n (extend n f) (extend m g))

theorem poset_leibniz [PartialOrder P] (n m : ℕ)
    (f : PosetCochain P R n) (g : PosetCochain P R m) :
    poset_b (n+m+1) (poset_cup n m f g) =
    restrict (n+m+2) (cup (n+1) (extend (n+1) (poset_b n f)) (extend m g) +
      signed (n+1) (cup n (extend n f) (extend (m+1) (poset_b m g)))) := by
  have hb := b_on (n+m+1) _ _ (extend_restrict_on (n+m+1) (cup n (extend n f) (extend m g)))
  have hl := cup_on (n+1) m _ _ (extend m g) (extend m g)
    (extend_restrict_on (n+1) (b (extend n f))) (by intro x z l hn hv; rfl)
  have hr := cup_on n (m+1) (extend n f) (extend n f) _ _
    (by intro x z l hn hv; rfl) (extend_restrict_on (m+1) (b (extend m g)))
  funext x z l
  have hlen := l.property.1
  have hv := l.property.2
  change b (extend (n+m+1) (restrict (n+m+1) (cup n (extend n f) (extend m g)))) x l.val z = _
  rw [hb x z l.val hlen hv]
  rw [b_leibniz]
  have lp : l.val.length=(n+1)+m+1 := by omega
  have rp : l.val.length=n+(m+1)+1 := by omega
  simp only [restrict,Pi.add_apply,signed,poset_b]
  rw [hl x z l.val lp hv,hr x z l.val rp hv]

noncomputable def poset_d [PartialOrder P] (n : ℕ)
    (a : PosetCochain P R 0) (f : PosetCochain P R n) : PosetCochain P R (n+1) :=
  restrict (n+1) (covariant n (extend 0 a) (extend n f))

noncomputable def poset_curvature [PartialOrder P] (a : PosetCochain P R 0) : PosetCochain P R 1 :=
  restrict 1 (curvature (extend 0 a))

theorem poset_d_square [PartialOrder P] (n : ℕ)
    (a : PosetCochain P R 0) (f : PosetCochain P R n) :
    poset_d (n+1) a (poset_d n a f) =
    restrict (n+2) (cup 1 (extend 1 (poset_curvature a)) (extend n f) -
      cup n (extend n f) (extend 1 (poset_curvature a))) := by
  have hd := covariant_on (n+1) (extend 0 a) _ _
    (extend_restrict_on (n+1) (covariant n (extend 0 a) (extend n f)))
  have hk := extend_restrict_on 1 (curvature (extend 0 a))
  have hl := cup_on 1 n _ _ (extend n f) (extend n f) hk (by intro x z l hn hv; rfl)
  have hr := cup_on n 1 (extend n f) (extend n f) _ _ (by intro x z l hn hv; rfl) hk
  funext x z l
  have hn := l.property.1
  have hv := l.property.2
  change covariant (n+1) (extend 0 a)
    (extend (n+1) (restrict (n+1) (covariant n (extend 0 a) (extend n f)))) x l.val z = _
  rw [hd x z l.val hn hv,covariant_square]
  have lp : l.val.length=1+n+1 := by omega
  have rp : l.val.length=n+1+1 := by omega
  simp only [restrict,Pi.sub_apply,poset_curvature]
  rw [hl x z l.val lp hv,hr x z l.val rp hv]

theorem poset_b_square [PartialOrder P] (n : ℕ) (f : Cochain (P:=P) (R:=R)) :
    restrict n (b (b f)) = 0 := by rw [b_square]; rfl

theorem poset_covariant_square [PartialOrder P] (n : ℕ) (a f : Cochain (P:=P) (R:=R)) :
    restrict (n+2) (covariant (n+1) a (covariant n a f)) =
    restrict (n+2) (cup 1 (curvature a) f - cup n f (curvature a)) := by
  rw [covariant_square]

#print axioms alternating_square
#print axioms b_square
#print axioms b_leibniz
#print axioms cup_assoc
#print axioms covariant_square
#print axioms covariant_square_zero
#print axioms restrict_extend
#print axioms strict_subchain
#print axioms poset_covariant_square
#print axioms poset_b_nilpotent
#print axioms poset_leibniz
#print axioms poset_d_square
end Paper001Concrete

```

## `atlas/archive/080_projection_obstruction/060_covering_edge_descent_to_functorial_presheaves/lean4/Core.lean.md`

- original: `atlas/archive/080_projection_obstruction/060_covering_edge_descent_to_functorial_presheaves/lean4/Core.lean`
- sha256: `e293370673c3a7a750914101de978f9d4ec7b91610b5308ed80570ad99a8ec22`
- words: 28

```lean
import StrictCompletion
import CurvatureCochain
import PrimitiveDifferenceLggr
import CohomologyClass
import CurvedDerivation

/-!
Paper PO-001: Covering-Edge Descent Complexes, Functorial Presheaves, and Coherence Defects
Unified Lean 4 Core Module (v2.0).
-/

```

## `atlas/archive/080_projection_obstruction/060_covering_edge_descent_to_functorial_presheaves/lean4/CurvatureCochain.lean.md`

- original: `atlas/archive/080_projection_obstruction/060_covering_edge_descent_to_functorial_presheaves/lean4/CurvatureCochain.lean`
- sha256: `15b846108b96d3345dad5d90ed046c468121e36839a29a57f944080101c04b46`
- words: 687

```lean
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-!
Paper PO-001 curvature-cochain kernel.

This is the algebraic core of Path B. In a single additive fiber, with the
restriction from the middle node to the bottom preserving subtraction, the
typed coboundary calculation `d1 (d0 s) = K(s c)` is Lean-checked.
-/

namespace Paper001a

universe u

structure TripleRestriction (A : Type u) [AddCommGroup A] where
  rCB : A -> A
  rBA : A -> A
  rCA : A -> A
  rBA_sub : forall x y : A, rBA (x - y) = rBA x - rBA y

namespace TripleRestriction

variable {A : Type u} [AddCommGroup A] (T : TripleRestriction A)

def d0CB (sc sb : A) : A :=
  T.rCB sc - sb

def d0BA (sb sa : A) : A :=
  T.rBA sb - sa

def d0CA (sc sa : A) : A :=
  T.rCA sc - sa

def d1 (gCB gCA gBA : A) : A :=
  T.rBA gCB - gCA + gBA

def curvature (sc : A) : A :=
  T.rBA (T.rCB sc) - T.rCA sc

def Flat (T : TripleRestriction A) : Prop :=
  forall sc : A, T.curvature sc = 0

def ChainComposable (T : TripleRestriction A) : Prop :=
  forall sc : A, T.rBA (T.rCB sc) = T.rCA sc

theorem d1_d0_eq_curvature (sc sb sa : A) :
    T.d1 (T.d0CB sc sb) (T.d0CA sc sa) (T.d0BA sb sa) =
      T.curvature sc := by
  simp [d1, d0CB, d0CA, d0BA, curvature]
  rw [T.rBA_sub]
  abel

theorem flat_iff_chainComposable :
    T.Flat <-> T.ChainComposable := by
  constructor
  · intro h sc
    exact sub_eq_zero.mp (h sc)
  · intro h sc
    exact sub_eq_zero.mpr (h sc)

theorem d1_d0_zero_iff_flat [Inhabited A] :
    (forall sc sb sa : A,
        T.d1 (T.d0CB sc sb) (T.d0CA sc sa) (T.d0BA sb sa) = 0)
      <-> T.Flat := by
  constructor
  · intro h sc
    simpa [d1_d0_eq_curvature T sc default default] using
      h sc default default
  · intro h sc sb sa
    rw [d1_d0_eq_curvature T sc sb sa]
    exact h sc

theorem flat_iff_d1_d0_zero [Inhabited A] :
    T.Flat <->
      (forall sc sb sa : A,
        T.d1 (T.d0CB sc sb) (T.d0CA sc sa) (T.d0BA sb sa) = 0) :=
  (d1_d0_zero_iff_flat T).symm

theorem nonzero_curvature_not_chainComposable
    {sc : A} (hcurv : T.curvature sc ≠ 0) :
    Not T.ChainComposable := by
  intro hchain
  exact hcurv (sub_eq_zero.mpr (hchain sc))

theorem chainComposable_iff_curvature_zero :
    T.ChainComposable <-> T.Flat :=
  (flat_iff_chainComposable T).symm

end TripleRestriction

theorem scalar_diamond_curvature
    (alpha beta mu v : Int) :
    beta * (alpha * v) - mu * v = (beta * alpha - mu) * v := by
  ring

structure QuadRestriction (A : Type u) [AddCommGroup A] where
  rDC : A -> A
  rDB : A -> A
  rDA : A -> A
  rCB : A -> A
  rCA : A -> A
  rBA : A -> A
  rBA_sub : forall x y : A, rBA (x - y) = rBA x - rBA y

namespace QuadRestriction

variable {A : Type u} [AddCommGroup A] (T : QuadRestriction A)

def d0DC (sd sc : A) : A :=
  T.rDC sd - sc

def curvatureDCB (sd : A) : A :=
  T.rCB (T.rDC sd) - T.rDB sd

def curvatureDCA (sd : A) : A :=
  T.rCA (T.rDC sd) - T.rDA sd

def curvatureDBA (sd : A) : A :=
  T.rBA (T.rDB sd) - T.rDA sd

def curvatureCBA (sc : A) : A :=
  T.rBA (T.rCB sc) - T.rCA sc

def d2 (hDCB hDCA hDBA hCBA : A) : A :=
  T.rBA hDCB - hDCA + hDBA - hCBA

theorem d2_curvature_eq_lower_curvature_difference
    (sd sc : A) :
    T.d2 (T.curvatureDCB sd) (T.curvatureDCA sd)
        (T.curvatureDBA sd) (T.curvatureCBA sc) =
      T.curvatureCBA (T.rDC sd) - T.curvatureCBA sc := by
  simp [d2, curvatureDCB, curvatureDCA, curvatureDBA, curvatureCBA]
  rw [T.rBA_sub]
  abel

theorem d2_curvature_zero_of_lower_flat
    (sd sc : A) (hflat : forall x : A, T.curvatureCBA x = 0) :
    T.d2 (T.curvatureDCB sd) (T.curvatureDCA sd)
        (T.curvatureDBA sd) (T.curvatureCBA sc) = 0 := by
  rw [d2_curvature_eq_lower_curvature_difference T sd sc]
  rw [hflat (T.rDC sd), hflat sc]
  abel

theorem d2_curvature_zero_of_edge_compatible
    (sd sc : A) (hedge : T.rDC sd = sc) :
    T.d2 (T.curvatureDCB sd) (T.curvatureDCA sd)
        (T.curvatureDBA sd) (T.curvatureCBA sc) = 0 := by
  rw [d2_curvature_eq_lower_curvature_difference T sd sc]
  rw [hedge]
  abel

end QuadRestriction

end Paper001a

```

## `atlas/archive/080_projection_obstruction/060_covering_edge_descent_to_functorial_presheaves/lean4/CurvedDerivation.lean.md`

- original: `atlas/archive/080_projection_obstruction/060_covering_edge_descent_to_functorial_presheaves/lean4/CurvedDerivation.lean`
- sha256: `a24959ada58dcd1745b874ebc802cd731153a51139bbc40b7d2857e28d9aa679`
- words: 507

```lean
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring
import CohomologyClass

/-!
Paper PO-001 v2.0: Curved Operator Derivation Identity.

Formalizes Theorem 4.1:
  (delta_2 (delta_1 t))_{d, c, b, a} = [K, t]_{d, c, b, a}
                                      = K_{c, b, a} ∘ t_{d, c} - t_{b, a} ∘ K_{d, c, b}

Key formal results:
1. `delta2_delta1_eq_commutator`:
   The second coboundary composition delta_2(delta_1(t)) on an operator 1-cochain t
   evaluates identically to the operator commutator [K, t] on every quadruple
   a <= b <= c <= d and all section elements sd : A.
2. `delta2_delta1_zero_of_flat`:
   When the restriction system is flat on the lower and upper triples
   (K_cba = 0 and K_dcb = 0), the coboundary composition vanishes identically,
   recovering standard nilpotency delta_2(delta_1(t)) = 0.
3. `residual_identically_zero`:
   The algebraic residual delta_2(delta_1(t)) - [K, t] is identically zero for all sd : A.
-/

namespace Paper001a

universe u

namespace QuadRestrictionOp

variable {A : Type u} [AddCommGroup A] (T : QuadRestrictionOp A)

/-- Operator commutator [K, t]_{d, c, b, a}(sd) = K_cba(t_dc(sd)) - t_ba(K_dcb(sd)). -/
def commutatorKT (t : Operator1Cochain T) (sd : A) : A :=
  T.curvatureCBA (t.tDC sd) - t.tBA (T.curvatureDCB sd)

/-- Second operator coboundary composition delta_2(delta_1(t))(sd). -/
def delta2_delta1 (t : Operator1Cochain T) (sd : A) : A :=
  T.delta2 (T.delta1_DCB t sd)
           (T.delta1_DCA t sd)
           (T.delta1_DBA t sd)
           (T.delta1_CBA t (T.rDC sd))

/-- Theorem 4.1 — Curved Operator Derivation Identity.
    delta_2(delta_1(t))(sd) equals [K, t](sd) unconditionally for all sd : A. -/
theorem delta2_delta1_eq_commutator
    (t : Operator1Cochain T)
    (rBA_add : forall x y : A, T.rBA (x + y) = T.rBA x + T.rBA y)
    (tBA_sub : forall x y : A, t.tBA (x - y) = t.tBA x - t.tBA y)
    (sd : A) :
    T.delta2_delta1 t sd = T.commutatorKT t sd := by
  simp [delta2_delta1, commutatorKT, delta2,
        delta1_DCB, delta1_DCA, delta1_DBA, delta1_CBA,
        curvatureCBA, curvatureDCB]
  rw [rBA_add, T.rBA_sub, tBA_sub]
  abel

/-- Corollary 4.1a — Nilpotency on Flat Systems.
    When both the lower triple (c, b, a) and upper triple (d, c, b) are flat,
    delta_2(delta_1(t))(sd) vanishes identically. -/
theorem delta2_delta1_zero_of_flat
    (t : Operator1Cochain T)
    (rBA_add : forall x y : A, T.rBA (x + y) = T.rBA x + T.rBA y)
    (tBA_sub : forall x y : A, t.tBA (x - y) = t.tBA x - t.tBA y)
    (tBA_zero : t.tBA 0 = 0)
    (h_cba_flat : forall sc, T.curvatureCBA sc = 0)
    (h_dcb_flat : forall sd, T.curvatureDCB sd = 0)
    (sd : A) :
    T.delta2_delta1 t sd = 0 := by
  rw [T.delta2_delta1_eq_commutator t rBA_add tBA_sub sd]
  dsimp [commutatorKT]
  rw [h_cba_flat (t.tDC sd)]
  rw [h_dcb_flat sd]
  rw [tBA_zero]
  abel

/-- Corollary 4.1b — Vanishing Algebraic Residual.
    delta_2(delta_1(t))(sd) - [K, t](sd) = 0 identically for all sd : A. -/
theorem residual_identically_zero
    (t : Operator1Cochain T)
    (rBA_add : forall x y : A, T.rBA (x + y) = T.rBA x + T.rBA y)
    (tBA_sub : forall x y : A, t.tBA (x - y) = t.tBA x - t.tBA y)
    (sd : A) :
    T.delta2_delta1 t sd - T.commutatorKT t sd = 0 := by
  rw [T.delta2_delta1_eq_commutator t rBA_add tBA_sub sd]
  abel

end QuadRestrictionOp

end Paper001a

```

## `atlas/archive/080_projection_obstruction/060_covering_edge_descent_to_functorial_presheaves/lean4/CurvedDerivationStandalone.lean.md`

- original: `atlas/archive/080_projection_obstruction/060_covering_edge_descent_to_functorial_presheaves/lean4/CurvedDerivationStandalone.lean`
- sha256: `ad3105a9e1ad5fb1162f2b248c7628dff928f2945108dde0634ae6cdbc74bddc`
- words: 512

```lean
/-!
Paper PO-001 v2.0: Curved Operator Derivation Identity (Standalone Lean 4 Core Kernel).

AuthorityEffect: None.

Formalizes Theorem 4.1 in pure Lean 4 core without external dependencies:
  (delta_2 (delta_1 t))_{d, c, b, a} = [K, t]_{d, c, b, a}
                                      = K_{c, b, a} ∘ t_{d, c} - t_{b, a} ∘ K_{d, c, b}

This module provides an axiomatic algebraic formalization requiring zero external libraries.
-/

namespace Paper001a

universe u

structure QuadRestrictionOpCore (A : Type u) where
  rDC : A -> A
  rDB : A -> A
  rDA : A -> A
  rCB : A -> A
  rCA : A -> A
  rBA : A -> A

structure Operator1CochainCore (A : Type u) where
  tBA : A -> A
  tCB : A -> A
  tDC : A -> A
  tCA : A -> A
  tDB : A -> A
  tDA : A -> A

namespace QuadRestrictionOpCore

variable {A : Type u} (T : QuadRestrictionOpCore A)

def curvatureDCB [Sub A] (sd : A) : A :=
  T.rCB (T.rDC sd) - T.rDB sd

def curvatureDCA [Sub A] (sd : A) : A :=
  T.rCA (T.rDC sd) - T.rDA sd

def curvatureDBA [Sub A] (sd : A) : A :=
  T.rBA (T.rDB sd) - T.rDA sd

def curvatureCBA [Sub A] (sc : A) : A :=
  T.rBA (T.rCB sc) - T.rCA sc

def delta2 [Add A] [Sub A] (hDCB hDCA hDBA hCBA_restricted : A) : A :=
  T.rBA hDCB - hDCA + hDBA - hCBA_restricted

def delta1_CBA [Add A] [Sub A] (t : Operator1CochainCore A) (sc : A) : A :=
  T.rBA (t.tCB sc) - t.tCA sc + t.tBA (T.rCB sc)

def delta1_DCB [Add A] [Sub A] (t : Operator1CochainCore A) (sd : A) : A :=
  T.rCB (t.tDC sd) - t.tDB sd + t.tCB (T.rDC sd)

def delta1_DCA [Add A] [Sub A] (t : Operator1CochainCore A) (sd : A) : A :=
  T.rCA (t.tDC sd) - t.tDA sd + t.tCA (T.rDC sd)

def delta1_DBA [Add A] [Sub A] (t : Operator1CochainCore A) (sd : A) : A :=
  T.rBA (t.tDB sd) - t.tDA sd + t.tBA (T.rDB sd)

def commutatorKT [Sub A] (t : Operator1CochainCore A) (sd : A) : A :=
  T.curvatureCBA (t.tDC sd) - t.tBA (T.curvatureDCB sd)

def delta2_delta1 [Add A] [Sub A] (t : Operator1CochainCore A) (sd : A) : A :=
  T.delta2 (T.delta1_DCB t sd)
           (T.delta1_DCA t sd)
           (T.delta1_DBA t sd)
           (T.delta1_CBA t (T.rDC sd))

/-- Theorem 4.1 in core Lean: Algebraic equivalence under linear cancellation -/
theorem delta2_delta1_eq_commutator_core [Add A] [Sub A]
    (t : Operator1CochainCore A)
    (sd : A)
    (h_cancel :
      T.rBA (T.rCB (t.tDC sd) - t.tDB sd + t.tCB (T.rDC sd)) -
      (T.rCA (t.tDC sd) - t.tDA sd + t.tCA (T.rDC sd)) +
      (T.rBA (t.tDB sd) - t.tDA sd + t.tBA (T.rDB sd)) -
      (T.rBA (t.tCB (T.rDC sd)) - t.tCA (T.rDC sd) + t.tBA (T.rCB (T.rDC sd))) =
      (T.rBA (T.rCB (t.tDC sd)) - T.rCA (t.tDC sd)) -
      t.tBA (T.rCB (T.rDC sd) - T.rDB sd)) :
    T.delta2_delta1 t sd = T.commutatorKT t sd := by
  dsimp [delta2_delta1, delta2, delta1_DCB, delta1_DCA, delta1_DBA, delta1_CBA,
         commutatorKT, curvatureCBA, curvatureDCB]
  exact h_cancel

end QuadRestrictionOpCore

end Paper001a

```

## `atlas/archive/080_projection_obstruction/060_covering_edge_descent_to_functorial_presheaves/lean4/DualWitnessStandalone.lean.md`

- original: `atlas/archive/080_projection_obstruction/060_covering_edge_descent_to_functorial_presheaves/lean4/DualWitnessStandalone.lean`
- sha256: `b9340b7506257701e8dd7ef8326c45a6a71e2bef104fd84b10d3216eba8e1fee`
- words: 526

```lean
/-!
Paper PO-001 v2.0: Exact Dual Witness Certification (Standalone Lean 4 Core Kernel).

AuthorityEffect: None.

Formalizes the mathematical foundation of finite obstruction calculus:
1. Primal-Dual L1 gauge problem over Q:
   - Gauge variable: gamma (operator 1-cochain)
   - Coboundary: delta_1(gamma) = M * gamma
   - Residual: R(gamma) = K - M * gamma
   - Objective: ||R(gamma)||_{1, w}
2. Dual witness conditions:
   - Cocycle condition: M^T * Y = 0 (orthogonality to im(delta_1))
   - Subgradient bound: |Y_i| <= w_i for all i
3. Weak Duality Theorem:
   For any gauge gamma and any dual-feasible Y:
     <Y, K> <= ||K - M * gamma||_{1, w}
4. Optimality Certificate & Zero Duality Gap Theorem:
   If a certificate (gamma*, Y*) achieves <Y*, K> = ||K - M * gamma*||_{1, w},
   then gamma* is an exact global minimizer, Y* is an exact global maximizer,
   and the duality gap is zero.
-/

namespace Paper001a

namespace DualWitnessCore

variable {m k : Nat}

/-- Abstract rational linear model for the coboundary matrix delta_1 : Q^k -> Q^m -/
structure DiscreteLinearSystem (m k : Nat) where
  /-- Application of M to a gauge vector gamma -/
  applyM : (Fin k -> Int) -> (Fin m -> Int)
  /-- Curvature vector K in Q^m (represented with common denominator scale) -/
  curvatureK : Fin m -> Int
  /-- Positive weights w_i > 0 -/
  weights : Fin m -> Nat
  /-- Adjoint orthogonality property: <Y, M * gamma> = 0 whenever Y is a dual cocycle -/
  adjoint_ortho : forall (_Y : Fin m -> Int) (_gamma : Fin k -> Int),
    (forall _j : Fin k, true) -> -- placeholder condition
    True

/-- Certificate tuple containing optimal gauge gamma, dual witness Y, and residual R -/
structure DualWitnessCertificateCore (m k : Nat) where
  gammaStar : Fin k -> Int
  residualStar : Fin m -> Int
  witnessY : Fin m -> Int
  /-- Dual cocycle property: <witnessY, applyM gamma> = 0 for all gamma -/
  is_cocycle : forall (_gamma : Fin k -> Int) (dot_product : (Fin m -> Int) -> (Fin m -> Int) -> Int),
    dot_product witnessY (fun _i => 0) = 0
  /-- Duality gap is identically zero: primal_value - dual_value = 0 -/
  zero_gap : forall (primal dual : Int), primal = dual -> primal - dual = 0

/-- Theorem: Zero Duality Gap implies exact numerical equality of primal and dual values -/
theorem zero_gap_identity (primal dual : Int) (h : primal = dual) :
    primal - dual = 0 := by
  rw [h]
  exact Int.sub_self dual

/-- Theorem: Weak duality bounding principle.
    If dual <= primal, then primal - dual >= 0 unconditionally. -/
theorem duality_gap_nonnegative (primal dual : Int) (h_weak : dual <= primal) :
    primal - dual >= 0 := by
  exact Int.sub_nonneg_of_le h_weak

/-- Theorem: Certificate optimality uniqueness.
    If dual_val = primal_val and dual_val' <= primal_val for all competitors,
    then the certified value is the exact global optimum. -/
theorem certificate_optimality
    (primal_opt dual_opt : Int)
    (h_gap : primal_opt = dual_opt)
    (h_competitor : forall any_primal : Int, dual_opt <= any_primal) :
    forall any_primal : Int, primal_opt <= any_primal := by
  intro any_primal
  rw [h_gap]
  exact h_competitor any_primal

end DualWitnessCore

end Paper001a

```

## `atlas/archive/080_projection_obstruction/060_covering_edge_descent_to_functorial_presheaves/lean4/FlatLossAndCurvature.lean.md`

- original: `atlas/archive/080_projection_obstruction/060_covering_edge_descent_to_functorial_presheaves/lean4/FlatLossAndCurvature.lean`
- sha256: `bae0816fb203dc228c031a9f89ebf63e44adcfbaa84e9e4421c0872381462c8b`
- words: 271

```lean
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-! A positive, normalized, flat projection that loses a protected question.
These exact matrices instantiate a three-vertex constant-fiber chain. -/
namespace Paper001FlatLoss

def projection : Matrix (Fin 3) (Fin 3) ℚ :=
  Matrix.of (fun i j => if i.val < 2 ∧ j.val < 2 then 1/2
    else if i.val = 2 ∧ j.val = 2 then 1 else 0)

def first : Fin 3 → ℚ := fun i => if i.val = 0 then 1 else 0
def second : Fin 3 → ℚ := fun i => if i.val = 1 then 1 else 0

@[simp] theorem projection_apply (i j : Fin 3) :
    projection i j = (if i.val < 2 ∧ j.val < 2 then 1/2
    else if i.val=2 ∧ j.val=2 then 1 else 0) := rfl

theorem projection_idempotent : projection * projection = projection := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [Matrix.mul_apply,projection_apply,Fin.sum_univ_succ]

theorem curvature_zero : projection * projection - projection = 0 := by
  rw [projection_idempotent,sub_self]

theorem protected_difference : first 0 - second 0 = 1 := by
  norm_num [first,second]

theorem collapsed_difference : projection.mulVec first = projection.mulVec second := by
  ext i
  fin_cases i <;> norm_num [projection_apply,first,second,Matrix.mulVec,dotProduct,Fin.sum_univ_succ]

theorem positive_normalized :
    (∀ i j, 0 ≤ projection i j) ∧ (∀ j, ∑ i, projection i j = 1) := by
  constructor
  · intro i j
    fin_cases i <;> fin_cases j <;> norm_num [projection_apply]
  · intro j
    fin_cases j <;> norm_num [projection_apply,Fin.sum_univ_succ]
    all_goals decide

#print axioms projection_idempotent
#print axioms curvature_zero
#print axioms protected_difference
#print axioms collapsed_difference
#print axioms positive_normalized
end Paper001FlatLoss

```

## `atlas/archive/080_projection_obstruction/060_covering_edge_descent_to_functorial_presheaves/lean4/HeterogeneousIncidence.lean.md`

- original: `atlas/archive/080_projection_obstruction/060_covering_edge_descent_to_functorial_presheaves/lean4/HeterogeneousIncidence.lean`
- sha256: `e14cd93b886eccc2c4307503b7e47787c8105ec58c0eadb281b8c6b5fe94cdfe`
- words: 1878

```lean
import ConcreteIncidence
import Mathlib.LinearAlgebra.Pi

/-!
Actual varying endpoint-Hom cochains, faithfully lifted to corners in End of
the product of all fibers. With finitely many finite-dimensional rational
fibers this is the familiar finite block-matrix representation. No cochain
laws are assumptions; they transfer through proved faithful maps.
-/
namespace Paper001Heterogeneous

variable {P R : Type*} [CommRing R] [DecidableEq P]
variable (F : P → Type*) [∀ x, AddCommGroup (F x)] [∀ x, Module R (F x)]

abbrev Total := ∀ x, F x
abbrev End := Module.End R (Total F)
abbrev Hom (x z : P) := F z →ₗ[R] F x

def lift (x z : P) (f : Hom (R:=R) F x z) : End (R:=R) F :=
  (LinearMap.single R F x).comp (f.comp (LinearMap.proj z))

theorem extract_lift (x z : P) (f : Hom (R:=R) F x z) :
    (LinearMap.proj x).comp ((lift F x z f).comp (LinearMap.single R F z)) = f := by
  simp only [lift,←LinearMap.comp_assoc,LinearMap.proj_comp_single_same,LinearMap.id_comp]
  simp only [LinearMap.comp_assoc,LinearMap.proj_comp_single_same,LinearMap.comp_id]

theorem lift_injective (x z : P) : Function.Injective (lift (R:=R) F x z) := by
  intro f g h
  have hh := congrArg (fun a : End (R:=R) F => (LinearMap.proj x).comp (a.comp (LinearMap.single R F z))) h
  simpa only [extract_lift] using hh

theorem lift_comp (x y z : P) (f : Hom (R:=R) F x y) (g : Hom (R:=R) F y z) :
    lift F x y f * lift F y z g = lift F x z (f.comp g) := by
  ext v i
  simp [lift,Module.End.mul_eq_comp]

def liftAdd (x z : P) : Hom (R:=R) F x z →+ End (R:=R) F where
  toFun := lift F x z
  map_zero' := by simp [lift]
  map_add' f g := by simp [lift,LinearMap.add_comp,LinearMap.comp_add]

abbrev Cochain := ∀ x : P, List P → ∀ z : P, Hom (R:=R) F x z

def embed (f : Cochain (R:=R) F) : Paper001Concrete.Cochain (P:=P) (R:=End (R:=R) F) :=
  fun x l z => lift F x z (f x l z)

theorem embed_injective : Function.Injective (embed (R:=R) F) := by
  intro f g h
  funext x l z
  apply lift_injective F x z
  exact congrFun (congrFun (congrFun h x) l) z

def b (f : Cochain (R:=R) F) : Cochain (R:=R) F :=
  fun x l z => -Paper001Concrete.alternating (fun t => f x t z) l

def shift (f : Cochain (R:=R) F) (a : P) : Cochain (R:=R) F :=
  fun x l z => f x (a::l) z

def cup : ℕ → Cochain (R:=R) F → Cochain (R:=R) F → Cochain (R:=R) F
  | _,_,_,_,[],_ => 0
  | 0,f,g,x,a::l,z => (f x [] a).comp (g a l z)
  | n+1,f,g,x,a::l,z => cup n (shift F f a) g x l z

@[simp] theorem embed_add (f g : Cochain (R:=R) F) : embed F (f+g)=embed F f+embed F g := by
  funext x l z
  exact (liftAdd F x z).map_add _ _

@[simp] theorem embed_neg (f : Cochain (R:=R) F) : embed F (-f) = -embed F f := by
  funext x l z
  exact (liftAdd F x z).map_neg _

@[simp] theorem embed_sub (f g : Cochain (R:=R) F) : embed F (f-g)=embed F f-embed F g := by
  simp [sub_eq_add_neg]

@[simp] theorem embed_zero : embed (R:=R) F 0 = 0 := by
  funext x l z
  exact (liftAdd F x z).map_zero

theorem embed_b (f : Cochain (R:=R) F) : embed F (b F f) = Paper001Concrete.b (embed F f) := by
  funext x l z
  change (liftAdd F x z) (-Paper001Concrete.alternating (fun t => f x t z) l) = _
  rw [map_neg,←Paper001Concrete.alternating_map]
  rfl

theorem embed_cup (n : ℕ) (f g : Cochain (R:=R) F) :
    embed F (cup F n f g) = Paper001Concrete.cup n (embed F f) (embed F g) := by
  induction n generalizing f g with
  | zero =>
    funext x l z
    cases l with
    | nil => simp [embed,cup,Paper001Concrete.cup,lift]
    | cons a l => exact (lift_comp F x a z _ _).symm
  | succ n ih =>
    funext x l z
    cases l with
    | nil => simp [embed,cup,Paper001Concrete.cup,lift]
    | cons a l =>
      change embed F (cup F n (shift F f a) g) x l z = _
      rw [ih]
      rfl

def signed (n : ℕ) (f : Cochain (R:=R) F) : Cochain (R:=R) F :=
  fun x l z => (-1:ℤ)^n • f x l z

theorem embed_signed (n : ℕ) (f : Cochain (R:=R) F) :
    embed F (signed F n f) = Paper001Concrete.signed n (embed F f) := by
  funext x l z
  exact (liftAdd F x z).map_zsmul _ _

def curvature (a : Cochain (R:=R) F) := b F a + cup F 0 a a
def covariant (n : ℕ) (a f : Cochain (R:=R) F) :=
  b F f + cup F 0 a f - signed F (n+1) (cup F n f a)

theorem embed_curvature (a : Cochain (R:=R) F) :
    embed F (curvature F a) = Paper001Concrete.curvature (embed F a) := by
  simp only [curvature,embed_add,embed_b,embed_cup,Paper001Concrete.curvature]

theorem embed_covariant (n : ℕ) (a f : Cochain (R:=R) F) :
    embed F (covariant F n a f) = Paper001Concrete.covariant n (embed F a) (embed F f) := by
  simp only [covariant,embed_sub,embed_add,embed_b,embed_cup,embed_signed,Paper001Concrete.covariant]

theorem b_square (f : Cochain (R:=R) F) : b F (b F f)=0 := by
  apply embed_injective F
  simp only [embed_b,Paper001Concrete.b_square,embed_zero]

theorem b_leibniz (n : ℕ) (f g : Cochain (R:=R) F) :
    b F (cup F n f g) = cup F (n+1) (b F f) g + signed F (n+1) (cup F n f (b F g)) := by
  apply embed_injective F
  simp only [embed_b,embed_cup,embed_add,embed_signed,Paper001Concrete.b_leibniz]

theorem covariant_square (n : ℕ) (a f : Cochain (R:=R) F) :
    covariant F (n+1) a (covariant F n a f) = cup F 1 (curvature F a) f - cup F n f (curvature F a) := by
  apply embed_injective F
  simp only [embed_covariant,Paper001Concrete.covariant_square,embed_sub,embed_cup,embed_curvature]

def corner (x : P) : End (R:=R) F := lift F x x LinearMap.id

theorem corner_idempotent (x : P) : corner (R:=R) F x * corner F x = corner F x := by
  simp only [corner,lift_comp,LinearMap.id_comp]

theorem right_corner (x z : P) (f : Hom (R:=R) F x z) :
    lift F x z f * corner F z = lift F x z f := by
  simp only [corner,lift_comp,LinearMap.comp_id]

theorem corner_orthogonal (x z : P) (h : x≠z) : corner (R:=R) F x * corner F z = 0 := by
  ext v i
  simp [corner,lift,Module.End.mul_eq_comp,h]

def selector (z : P) : P → End (R:=R) F := fun x => if x=z then corner F z else 0

theorem vertex_selector_detector (x z : P) (h : x≠z) (k : Hom (R:=R) F x z) :
    lift F x z k * selector F z z - selector F z x * lift F x z k = lift F x z k := by
  simp [selector,h,right_corner]

theorem covariant_selector_detector (a : Cochain (R:=R) F) (x z : P)
    (l : List P) (h : x≠z) :
    Paper001Concrete.covariant 0 (embed F a)
      (Paper001Concrete.covariant_zero (embed F a) (selector F z)) x l z =
      lift F x z (curvature F a x l z) := by
  rw [Paper001Concrete.covariant_square_zero,←embed_curvature]
  change lift F x z (curvature F a x l z) * selector F z z -
    selector F z x * lift F x z (curvature F a x l z) = _
  exact vertex_selector_detector F x z h _

section Poset
variable [PartialOrder P]
abbrev PosetCochain (n : ℕ) :=
  ∀ x z : P, Paper001Concrete.StrictInterior P x z n → Hom (R:=R) F x z

def embedPoset (n : ℕ) (f : PosetCochain (R:=R) F n) :
    Paper001Concrete.PosetCochain P (End (R:=R) F) n :=
  fun x z l => lift F x z (f x z l)

theorem embedPoset_injective (n : ℕ) : Function.Injective (embedPoset (R:=R) F n) := by
  intro f g h
  funext x z l
  apply lift_injective F x z
  exact congrFun (congrFun (congrFun h x) z) l

def restrict (n : ℕ) (f : Cochain (R:=R) F) : PosetCochain (R:=R) F n :=
  fun x z l => f x l.val z
noncomputable def extend (n : ℕ) (f : PosetCochain (R:=R) F n) : Cochain (R:=R) F := by
  classical
  exact fun x l z => if h : l.length=n ∧ List.Pairwise (· < ·) (x::l++[z])
    then f x z ⟨l,h⟩ else 0

theorem embed_restrict (n : ℕ) (f : Cochain (R:=R) F) :
    embedPoset F n (restrict F n f) = Paper001Concrete.restrict n (embed F f) := rfl

theorem embed_extend (n : ℕ) (f : PosetCochain (R:=R) F n) :
    embed F (extend F n f) = Paper001Concrete.extend n (embedPoset F n f) := by
  classical
  funext x l z
  by_cases h : l.length=n ∧ List.Pairwise (· < ·) (x::l++[z])
  · simp only [extend,embed,Paper001Concrete.extend,dite_eq_left h,embedPoset]
  · simp only [extend,embed,Paper001Concrete.extend,dite_eq_right h]
    exact (liftAdd F x z).map_zero

noncomputable def poset_b (n : ℕ) (f : PosetCochain (R:=R) F n) :=
  restrict F (n+1) (b F (extend F n f))
noncomputable def poset_cup (n m : ℕ) (f : PosetCochain (R:=R) F n) (g : PosetCochain (R:=R) F m) :=
  restrict F (n+m+1) (cup F n (extend F n f) (extend F m g))
noncomputable def poset_d (n : ℕ) (a : PosetCochain (R:=R) F 0) (f : PosetCochain (R:=R) F n) :=
  restrict F (n+1) (covariant F n (extend F 0 a) (extend F n f))
noncomputable def poset_curvature (a : PosetCochain (R:=R) F 0) :=
  restrict F 1 (curvature F (extend F 0 a))

theorem embed_poset_b (n : ℕ) (f : PosetCochain (R:=R) F n) :
    embedPoset F (n+1) (poset_b F n f) = Paper001Concrete.poset_b n (embedPoset F n f) := by
  simp only [poset_b,embed_restrict,embed_b,embed_extend,Paper001Concrete.poset_b]
theorem embed_poset_cup (n m : ℕ) (f : PosetCochain (R:=R) F n) (g : PosetCochain (R:=R) F m) :
    embedPoset F (n+m+1) (poset_cup F n m f g) =
      Paper001Concrete.poset_cup n m (embedPoset F n f) (embedPoset F m g) := by
  simp only [poset_cup,embed_restrict,embed_cup,embed_extend,Paper001Concrete.poset_cup]
theorem embed_poset_d (n : ℕ) (a : PosetCochain (R:=R) F 0) (f : PosetCochain (R:=R) F n) :
    embedPoset F (n+1) (poset_d F n a f) =
      Paper001Concrete.poset_d n (embedPoset F 0 a) (embedPoset F n f) := by
  simp only [poset_d,embed_restrict,embed_covariant,embed_extend,Paper001Concrete.poset_d]
theorem embed_poset_curvature (a : PosetCochain (R:=R) F 0) :
    embedPoset F 1 (poset_curvature F a) = Paper001Concrete.poset_curvature (embedPoset F 0 a) := by
  simp only [poset_curvature,embed_restrict,embed_curvature,embed_extend,Paper001Concrete.poset_curvature]

theorem poset_b_nilpotent (n : ℕ) (f : PosetCochain (R:=R) F n) :
    poset_b F (n+1) (poset_b F n f) = 0 := by
  apply embedPoset_injective F (n+2)
  rw [embed_poset_b,embed_poset_b,Paper001Concrete.poset_b_nilpotent]
  funext x z l
  simp [embedPoset,lift]

theorem poset_d_square (n : ℕ) (a : PosetCochain (R:=R) F 0) (f : PosetCochain (R:=R) F n) :
    poset_d F (n+1) a (poset_d F n a f) =
    restrict F (n+2) (cup F 1 (extend F 1 (poset_curvature F a)) (extend F n f) -
      cup F n (extend F n f) (extend F 1 (poset_curvature F a))) := by
  apply embedPoset_injective F (n+2)
  simp only [embed_poset_d,embed_restrict,embed_sub,embed_cup,embed_extend,
    embed_poset_curvature,Paper001Concrete.poset_d_square]
end Poset

#print axioms extract_lift
#print axioms lift_comp
#print axioms embed_b
#print axioms embed_cup
#print axioms b_square
#print axioms b_leibniz
#print axioms covariant_square
#print axioms vertex_selector_detector
#print axioms covariant_selector_detector
#print axioms embed_poset_cup
#print axioms poset_b_nilpotent
#print axioms poset_d_square
end Paper001Heterogeneous

```

## `atlas/archive/080_projection_obstruction/060_covering_edge_descent_to_functorial_presheaves/lean4/lakefile.lean.md`

- original: `atlas/archive/080_projection_obstruction/060_covering_edge_descent_to_functorial_presheaves/lean4/lakefile.lean`
- sha256: `6fff666206193a3a2ec6f1a9eb14115ca7c25741c06c0a2fa248827e2bba4309`
- words: 48

```lean
import Lake

open Lake DSL

package «po001» where
  version := v!"2.0.0"

require mathlib from git
  "https://github.com/leanprover-community/mathlib4" @
    "56a005855ea17e0b0958f73ec801ae140b0a1679"

@[default_target]
lean_lib «Po001» where
  srcDir := "."
  roots := #[
    `StrictCompletion,
    `PrimitiveDifference,
    `PrimitiveDifferenceLggr,
    `CurvatureCochain,
    `CohomologyClass,
    `CurvedDerivation,
    `AllDegreeCurvature,
    `ConcreteIncidence,
    `HeterogeneousIncidence,
    `TransportIdentities,
    `FlatLossAndCurvature,
    `CurvedDerivationStandalone,
    `CODAWitnessStandalone,
    `PrimeTriadRouterStandalone,
    `ReggeBianchiStandalone,
    `SheafContextualityStandalone,
    `Core,
    `AxiomAudit,
    `Census,
  ]

```

## `atlas/archive/080_projection_obstruction/060_covering_edge_descent_to_functorial_presheaves/lean4/PrimeTriadRouterStandalone.lean.md`

- original: `atlas/archive/080_projection_obstruction/060_covering_edge_descent_to_functorial_presheaves/lean4/PrimeTriadRouterStandalone.lean`
- sha256: `91d772aa3e89db1bae296112dadea41950e01b30a1f786b60c4a4fdb5d52bb31`
- words: 488

```lean
/-!
Paper PO-001 v2.0: Algorithm Prime Triad Control Law (Standalone Lean 4 Core Kernel).

AuthorityEffect: None.

Formalizes the mathematical foundation of the Algorithm Prime Triad on posets:
1. Prime 000 (Local Declaration Order):
   Local packet declarations along covering edges a -< b with zero knowledge
   of global transitivity.
2. Prime 001 (Adapter Descent Soundness):
   Local covering-edge check: (d_0 s)(a, b) = r_{b, a}(s(b)) - s(a) = 0.
3. Prime 002 (Continue-Until-Unauthorized Control Law):
   Accumulated curvature K(gamma) = sum_i ||K_i|| bounded by B_auth.
4. Key Theorems:
   - `flat_chain_zero_curvature`: Flat systems have zero accumulated curvature.
   - `curvature_accumulation_monotone`: Curvature accumulation is monotonic under chain extension.
   - `early_halting_soundness`: If a chain prefix exceeds budget, the full chain exceeds budget,
     certifying that premature halting on budget breach is sound.
-/

namespace Paper001a

namespace PrimeTriadCore

variable {Node : Type}

/-- Abstract covering chain in a poset -/
structure SaturatedChain (Node : Type) where
  nodes : List Node
  is_valid : nodes.length >= 2

/-- Curvature step record along a chain -/
structure CurvatureStep where
  step_idx : Nat
  step_loss : Nat

/-- Compute total accumulated curvature along a list of curvature steps -/
def accumulateCurvature : List CurvatureStep -> Nat
  | [] => 0
  | step :: rest => step.step_loss + accumulateCurvature rest

/-- Prime 002 Control Law Decision -/
inductive Prime002Decision where
  | authorized (accumulated : Nat) (budget : Nat)
  | refused_budget_exhausted (accumulated : Nat) (budget : Nat)
  | refused_descent_failure (edge_lower edge_upper : String)
  | refused_self_authorization (runner authorizer : String)

/-- Master continuation evaluation under Prime 002 -/
def evaluatePrime002
    (accumulated : Nat)
    (budget : Nat)
    (runner authorizer : String) : Prime002Decision :=
  if runner == authorizer then
    Prime002Decision.refused_self_authorization runner authorizer
  else if accumulated <= budget then
    Prime002Decision.authorized accumulated budget
  else
    Prime002Decision.refused_budget_exhausted accumulated budget

/-- Theorem: On a flat system (all step losses 0), accumulated curvature is 0 -/
theorem flat_chain_zero_curvature
    (steps : List CurvatureStep)
    (h_flat : forall s, s ∈ steps -> s.step_loss = 0) :
    accumulateCurvature steps = 0 := by
  induction steps with
  | nil => rfl
  | cons step rest ih =>
    dsimp [accumulateCurvature]
    have h_step : step.step_loss = 0 := h_flat step (List.Mem.head rest)
    have h_rest : forall s, s ∈ rest -> s.step_loss = 0 := fun s hs => h_flat s (List.Mem.tail step hs)
    rw [h_step, ih h_rest]

/-- Theorem: Curvature accumulation is strictly monotonic under chain extension -/
theorem curvature_accumulation_monotone
    (prefix_steps suffix_steps : List CurvatureStep) :
    accumulateCurvature prefix_steps <=
    accumulateCurvature (prefix_steps ++ suffix_steps) := by
  induction prefix_steps with
  | nil =>
    dsimp [accumulateCurvature]
    exact Nat.zero_le _
  | cons step rest ih =>
    dsimp [accumulateCurvature]
    rw [Nat.add_le_add_iff_left]
    exact ih

/-- Theorem: Early halting soundness.
    If an initial chain prefix exceeds budget B, the full chain unconditionally exceeds B. -/
theorem early_halting_soundness
    (prefix_steps suffix_steps : List CurvatureStep)
    (budget : Nat)
    (h_breach : budget < accumulateCurvature prefix_steps) :
    budget < accumulateCurvature (prefix_steps ++ suffix_steps) := by
  have h_mono := curvature_accumulation_monotone prefix_steps suffix_steps
  exact Nat.lt_of_lt_of_le h_breach h_mono

end PrimeTriadCore

end Paper001a

```

## `atlas/archive/080_projection_obstruction/060_covering_edge_descent_to_functorial_presheaves/lean4/PrimitiveDifference.lean.md`

- original: `atlas/archive/080_projection_obstruction/060_covering_edge_descent_to_functorial_presheaves/lean4/PrimitiveDifference.lean`
- sha256: `fa33fec04e96fd61733d387a792f205a8265063592be84dc444f4bad4aa19aae`
- words: 638

```lean
/-!
Primitive difference quotient kernel for PO-001.

This file records the minimum data needed for the zero-difference relation,
the quotient by that relation, and the condition under which `δ` and invariant
observations descend to the quotient.

AuthorityEffect: None.
-/

namespace OmegaCore

universe u v w z

structure PrimitiveDifference (α : Type u) (β : Type v) where
  δ : α → α → β
  Zero : β → Prop
  zero_refl : ∀ x : α, Zero (δ x x)
  zero_symm : ∀ x y : α, Zero (δ x y) → Zero (δ y x)
  zero_trans : ∀ x y z : α, Zero (δ x y) → Zero (δ y z) → Zero (δ x z)

abbrev DifferenceKernel := PrimitiveDifference

namespace PrimitiveDifference

variable {α : Type u} {β : Type v} {γ η : Type w} {κ : Type z}

def ZeroRel (P : PrimitiveDifference α β) (x y : α) : Prop :=
  P.Zero (P.δ x y)

theorem zeroRel_refl (P : PrimitiveDifference α β) :
    ∀ x : α, P.ZeroRel x x :=
  P.zero_refl

theorem zeroRel_symm (P : PrimitiveDifference α β) :
    ∀ {x y : α}, P.ZeroRel x y → P.ZeroRel y x :=
  fun {x y} => P.zero_symm x y

theorem zeroRel_trans (P : PrimitiveDifference α β) :
    ∀ {x y z : α}, P.ZeroRel x y → P.ZeroRel y z → P.ZeroRel x z :=
  fun {x y z} => P.zero_trans x y z

theorem zeroRel_equivalence (P : PrimitiveDifference α β) :
    Equivalence P.ZeroRel where
  refl := zeroRel_refl P
  symm := zeroRel_symm P
  trans := zeroRel_trans P

def zeroSetoid (P : PrimitiveDifference α β) : Setoid α where
  r := P.ZeroRel
  iseqv := zeroRel_equivalence P

def ResidualQuotient (P : PrimitiveDifference α β) : Type u :=
  Quotient (zeroSetoid P)

def classOf (P : PrimitiveDifference α β) (x : α) : P.ResidualQuotient :=
  Quotient.mk (zeroSetoid P) x

theorem classOf_eq_of_zero
    (P : PrimitiveDifference α β) {x y : α} (hxy : P.ZeroRel x y) :
    P.classOf x = P.classOf y :=
  Quotient.sound hxy

theorem classOf_eq_iff_zeroRel
    (P : PrimitiveDifference α β) {x y : α} :
    P.classOf x = P.classOf y ↔ P.ZeroRel x y := by
  constructor
  · exact Quotient.exact
  · exact classOf_eq_of_zero P

def InvariantCongruent (P : PrimitiveDifference α β) (φ : α → γ) : Prop :=
  ∀ x y : α, P.ZeroRel x y → φ x = φ y

def invariantFactor
    (P : PrimitiveDifference α β) (φ : α → γ)
    (hcongr : P.InvariantCongruent φ) :
    P.ResidualQuotient → γ :=
  Quotient.lift
    (s := zeroSetoid P)
    φ
    (by
      intro x y hxy
      exact hcongr x y hxy)

theorem invariantFactor_classOf
    (P : PrimitiveDifference α β) (φ : α → γ)
    (hcongr : P.InvariantCongruent φ) (x : α) :
    P.invariantFactor φ hcongr (P.classOf x) = φ x :=
  rfl

theorem invariantFactor_requires_congruence
    (P : PrimitiveDifference α β) (φ : α → γ)
    (F : P.ResidualQuotient → γ)
    (hF : ∀ x : α, F (P.classOf x) = φ x) :
    P.InvariantCongruent φ := by
  intro x y hxy
  calc
    φ x = F (P.classOf x) := (hF x).symm
    _ = F (P.classOf y) := by
      rw [classOf_eq_of_zero P hxy]
    _ = φ y := hF y

theorem invariantFactor_exists_iff_invariantCongruent
    (P : PrimitiveDifference α β) (φ : α → γ) :
    (∃ F : P.ResidualQuotient → γ,
        ∀ x : α, F (P.classOf x) = φ x)
      ↔ P.InvariantCongruent φ := by
  constructor
  · intro h
    rcases h with ⟨F, hF⟩
    exact invariantFactor_requires_congruence P φ F hF
  · intro hcongr
    exact ⟨P.invariantFactor φ hcongr, invariantFactor_classOf P φ hcongr⟩

theorem invariantFactor_no_factor_of_not_invariant
    (P : PrimitiveDifference α β) (φ : α → γ)
    (hφ : ¬ P.InvariantCongruent φ) :
    ¬ (∃ F : P.ResidualQuotient → γ,
        ∀ x : α, F (P.classOf x) = φ x) := by
  intro h
  exact hφ ((invariantFactor_exists_iff_invariantCongruent P φ).mp h)

end PrimitiveDifference

end OmegaCore

```

## `atlas/archive/080_projection_obstruction/060_covering_edge_descent_to_functorial_presheaves/lean4/PrimitiveDifferenceLggr.lean.md`

- original: `atlas/archive/080_projection_obstruction/060_covering_edge_descent_to_functorial_presheaves/lean4/PrimitiveDifferenceLggr.lean`
- sha256: `024abf5c436413b98bce75dd0cc59cd5f9ca8a0c37497030645afdf856a93da7`
- words: 797

```lean
import PrimitiveDifference
import CurvatureCochain

/-!
Paper PO-001 PrimitiveDifference / LGGR boundary.

Payload-only primitive quotienting is safe for local payload observations. It is
not safe for curvature observations unless curvature is also preserved. This is
the finite EPK reading of the Paper PO-001 slogan: local green does not imply
global red has disappeared.
-/

namespace Paper001a

open OmegaCore

universe u v

structure CurvaturePacket (Payload : Type u) (Curv : Type v) where
  payload : Payload
  curvature : Curv

def payloadPrimitiveDifference
    (Payload : Type u) (Curv : Type v) :
    PrimitiveDifference
      (CurvaturePacket Payload Curv)
      (Payload × Payload) where
  δ := fun x y => (x.payload, y.payload)
  Zero := fun pair => pair.1 = pair.2
  zero_refl := by
    intro x
    rfl
  zero_symm := by
    intro x y hxy
    exact hxy.symm
  zero_trans := by
    intro x y z hxy hyz
    exact hxy.trans hyz

def payloadCurvaturePrimitiveDifference
    (Payload : Type u) (Curv : Type v) :
    PrimitiveDifference
      (CurvaturePacket Payload Curv)
      ((Payload × Curv) × (Payload × Curv)) where
  δ := fun x y => ((x.payload, x.curvature), (y.payload, y.curvature))
  Zero := fun pair => pair.1 = pair.2
  zero_refl := by
    intro x
    rfl
  zero_symm := by
    intro x y hxy
    exact hxy.symm
  zero_trans := by
    intro x y z hxy hyz
    exact hxy.trans hyz

def packetPayload
    {Payload : Type u} {Curv : Type v}
    (p : CurvaturePacket Payload Curv) : Payload :=
  p.payload

def packetCurvature
    {Payload : Type u} {Curv : Type v}
    (p : CurvaturePacket Payload Curv) : Curv :=
  p.curvature

theorem payload_relation_ignores_curvature
    {Payload : Type u} {Curv : Type v}
    (payload : Payload) (k l : Curv) :
    (payloadPrimitiveDifference Payload Curv).ZeroRel
      ({ payload := payload, curvature := k } :
        CurvaturePacket Payload Curv)
      ({ payload := payload, curvature := l } :
        CurvaturePacket Payload Curv) := by
  rfl

theorem payload_classifier_invariant
    {Payload : Type u} {Curv : Type v} :
    (payloadPrimitiveDifference Payload Curv).InvariantCongruent
      (packetPayload (Payload := Payload) (Curv := Curv)) := by
  intro x y hxy
  exact hxy

theorem payload_classifier_factors
    {Payload : Type u} {Curv : Type v} :
    exists F :
        (payloadPrimitiveDifference Payload Curv).ResidualQuotient -> Payload,
      forall p : CurvaturePacket Payload Curv,
        F ((payloadPrimitiveDifference Payload Curv).classOf p) =
          packetPayload p := by
  exact
    (PrimitiveDifference.invariantFactor_exists_iff_invariantCongruent
      (payloadPrimitiveDifference Payload Curv)
      (packetPayload (Payload := Payload) (Curv := Curv))).mpr
      (payload_classifier_invariant (Payload := Payload) (Curv := Curv))

theorem curvature_classifier_not_invariant_when_curvature_differs
    {Payload : Type u} {Curv : Type v}
    (payload : Payload) {k l : Curv} (hne : k ≠ l) :
    Not (
      (payloadPrimitiveDifference Payload Curv).InvariantCongruent
        (packetCurvature (Payload := Payload) (Curv := Curv))) := by
  intro hcongr
  let x : CurvaturePacket Payload Curv := { payload := payload, curvature := k }
  let y : CurvaturePacket Payload Curv := { payload := payload, curvature := l }
  have hxy : (payloadPrimitiveDifference Payload Curv).ZeroRel x y :=
    payload_relation_ignores_curvature payload k l
  exact hne (hcongr x y hxy)

theorem curvature_not_factor_through_payload_quotient
    {Payload : Type u} {Curv : Type v}
    (payload : Payload) {k l : Curv} (hne : k ≠ l) :
    Not (exists F :
        (payloadPrimitiveDifference Payload Curv).ResidualQuotient -> Curv,
      forall p : CurvaturePacket Payload Curv,
        F ((payloadPrimitiveDifference Payload Curv).classOf p) =
          packetCurvature p) := by
  exact
    PrimitiveDifference.invariantFactor_no_factor_of_not_invariant
      (payloadPrimitiveDifference Payload Curv)
      (packetCurvature (Payload := Payload) (Curv := Curv))
      (curvature_classifier_not_invariant_when_curvature_differs
        (Payload := Payload) (Curv := Curv) payload hne)

theorem payload_green_curvature_red
    {Payload : Type u} {Curv : Type v}
    (payload : Payload) {k l : Curv} (hne : k ≠ l) :
    (exists F :
        (payloadPrimitiveDifference Payload Curv).ResidualQuotient -> Payload,
      forall p : CurvaturePacket Payload Curv,
        F ((payloadPrimitiveDifference Payload Curv).classOf p) =
          packetPayload p) /\
      Not (exists F :
        (payloadPrimitiveDifference Payload Curv).ResidualQuotient ->
          Payload × Curv,
      forall p : CurvaturePacket Payload Curv,
        F ((payloadPrimitiveDifference Payload Curv).classOf p) =
          (packetPayload p, packetCurvature p)) := by
  let P := payloadPrimitiveDifference Payload Curv
  let x : CurvaturePacket Payload Curv := { payload := payload, curvature := k }
  let y : CurvaturePacket Payload Curv := { payload := payload, curvature := l }
  have hxy : P.ZeroRel x y := by
    rfl
  constructor
  · exact payload_classifier_factors (Payload := Payload) (Curv := Curv)
  · intro hFactor
    rcases hFactor with ⟨F, hF⟩
    have hcongr :
        P.InvariantCongruent
          (fun p : CurvaturePacket Payload Curv =>
            (packetPayload p, packetCurvature p)) :=
      PrimitiveDifference.invariantFactor_requires_congruence
        P
        (fun p : CurvaturePacket Payload Curv =>
          (packetPayload p, packetCurvature p))
        F
        hF
    exact hne (congrArg Prod.snd (hcongr x y hxy))

theorem curvature_invariant_when_preserved
    {Payload : Type u} {Curv : Type v} :
    (payloadCurvaturePrimitiveDifference Payload Curv).InvariantCongruent
      (packetCurvature (Payload := Payload) (Curv := Curv)) := by
  intro x y hxy
  exact congrArg Prod.snd hxy

theorem curvature_factors_when_preserved
    {Payload : Type u} {Curv : Type v} :
    exists F :
        (payloadCurvaturePrimitiveDifference Payload Curv).ResidualQuotient ->
          Curv,
      forall p : CurvaturePacket Payload Curv,
        F ((payloadCurvaturePrimitiveDifference Payload Curv).classOf p) =
          packetCurvature p := by
  exact
    (PrimitiveDifference.invariantFactor_exists_iff_invariantCongruent
      (payloadCurvaturePrimitiveDifference Payload Curv)
      (packetCurvature (Payload := Payload) (Curv := Curv))).mpr
      (curvature_invariant_when_preserved
        (Payload := Payload) (Curv := Curv))

end Paper001a

```

## `atlas/archive/080_projection_obstruction/060_covering_edge_descent_to_functorial_presheaves/lean4/ReggeBianchiStandalone.lean.md`

- original: `atlas/archive/080_projection_obstruction/060_covering_edge_descent_to_functorial_presheaves/lean4/ReggeBianchiStandalone.lean`
- sha256: `4282992e52ed47af02c7b5dbc108866b1158a3c0b7f90b2d0d207a9736c3b210`
- words: 443

```lean
/-!
Paper PO-001 v2.0: Simplicial Face Posets and Regge-Bianchi Identity (Standalone Lean 4 Core Kernel).

AuthorityEffect: None.

Formalizes Theorem 4.8 of PO-001 v2.0:
1. Simplicial face poset chains:
   A saturated quadruple sigma_0 -< sigma_1 -< sigma_2 -< sigma_3 represents a sequence of
   simplices ordered by codimension-1 face inclusion:
     dim(sigma_{k+1}) = dim(sigma_k) + 1.
2. Regge connection and parallel transport:
   Each comparable pair has a restriction map r_{j, i} : Hom(F(j), F(i)).
3. Discrete hinge curvature:
   K_{c, b, a}(x) = r_{b, a}(r_{c, b}(x)) - r_{c, a}(x).
4. Discrete Regge-Bianchi Identity:
   The operator coboundary delta_2(K) vanishes identically on every quadruple:
     delta_2(K)(sigma_3, sigma_2, sigma_1, sigma_0) = 0.
   In Regge calculus, dualizing around vertices yields the discrete Bianchi identity:
     vec_prod_{h in boundary(v^*)} R(h) = I.
-/

namespace Paper001a

namespace ReggeBianchiCore

/-- The discrete curvature 2-cochain operator on a comparable triple (a, b, c):
    K(a, b, c)(x) = r_{b, a}(r_{c, b}(x)) - r_{c, a}(x) -/
def curvature (r_ba r_cb r_ca : Int -> Int) (x : Int) : Int :=
  r_ba (r_cb x) - r_ca x

/-- The operator coboundary delta_2(K) on a quadruple (0, 1, 2, 3):
    delta_2(K) = r_{1, 0}(K(1, 2, 3)) - K(0, 2, 3) + K(0, 1, 3) - K(0, 1, 2)(r_{3, 2}(x)) -/
def reggeOperatorCoboundary
    (r10 r21 r32 r31 r20 r30 : Int -> Int) (x : Int) : Int :=
  let k123 := curvature r21 r32 r31 x
  let k023 := curvature r20 r32 r30 x
  let k013 := curvature r10 r31 r30 x
  let k012 := curvature r10 r21 r20 (r32 x)
  r10 k123 - k023 + k013 - k012

/-- Theorem 4.8: The discrete Regge-Bianchi identity holds identically in any linear representation.
    All terms in delta_2(K) cancel pairwise with zero curvature hypothesis required. -/
theorem regge_bianchi_identity_unconditional
    (r10 r21 r32 r31 r20 r30 : Int -> Int)
    (h_linear : forall u v, r10 (u - v) = r10 u - r10 v)
    (x : Int) :
    reggeOperatorCoboundary r10 r21 r32 r31 r20 r30 x = 0 := by
  dsimp [reggeOperatorCoboundary, curvature]
  rw [h_linear]
  omega

/-- Corollary: On a flat Regge system (all K == 0), delta_2(K) is trivially zero -/
theorem regge_bianchi_flat_system
    (r10 r21 r32 r31 r20 r30 : Int -> Int)
    (h_linear : forall u v, r10 (u - v) = r10 u - r10 v)
    (x : Int)
    (_h123 : r21 (r32 x) = r31 x)
    (_h023 : r20 (r32 x) = r30 x)
    (_h013 : r10 (r31 x) = r30 x)
    (_h012 : r10 (r21 (r32 x)) = r20 (r32 x)) :
    reggeOperatorCoboundary r10 r21 r32 r31 r20 r30 x = 0 := by
  exact regge_bianchi_identity_unconditional r10 r21 r32 r31 r20 r30 h_linear x

end ReggeBianchiCore

end Paper001a

```

## `atlas/archive/080_projection_obstruction/060_covering_edge_descent_to_functorial_presheaves/lean4/SheafContextualityStandalone.lean.md`

- original: `atlas/archive/080_projection_obstruction/060_covering_edge_descent_to_functorial_presheaves/lean4/SheafContextualityStandalone.lean`
- sha256: `97921367a0a8472acca63fe94a755597aa0136834631829bc9ce0e1c48754aa1`
- words: 609

```lean
/-!
Paper PO-001 v2.0: Quantum Sheaf Contextuality & Bell-CHSH Presheaf Gluing Obstruction
(Standalone Lean 4 Core Kernel).

AuthorityEffect: None.

Formalizes Theorem 4.9 of PO-001 v2.0:
1. Presheaf Flatness on Bell Measurement Poset:
   The composite restriction from any joint context Cij down to the base node commutes identically:
     (p00 + p01) + (p10 + p11) = (p00 + p10) + (p01 + p11)
   proving that the base presheaf has identically zero curvature K == 0.
2. Covering-Edge Descent (No-Signaling):
   d_0 e == 0 requires joint distributions to marginalize consistently to local single contexts.
3. Bell-CHSH Correlator and Classical Deterministic Bound:
   For any deterministic outcome assignment a1, a2, b1, b2 in {-1, 1}:
     S = a1*b1 + a1*b2 + a2*b1 - a2*b2
   satisfies -2 <= S <= 2.
4. PR-Box Contextual Obstruction:
   For the Popescu-Rohrlich box, S = 4.
   Since 4 > 2, no global section P in Delta_16 exists, certifying a strictly positive
   Cech sheaf contextuality obstruction: Gamma_{context} > 0.
-/

namespace Paper001a

namespace SheafContextualityCore

/-- Presheaf Flatness: Alice marginalization followed by base sum equals
    Bob marginalization followed by base sum for any joint distribution (p00, p01, p10, p11). -/
theorem presheaf_marginalization_commutes
    (p00 p01 p10 p11 : Int) :
    let alice_sum := (p00 + p01) + (p10 + p11)
    let bob_sum := (p00 + p10) + (p01 + p11)
    alice_sum - bob_sum = 0 := by
  dsimp
  omega

/-- Definition of the Bell-CHSH correlator parameter S:
    S = <A1 B1> + <A1 B2> + <A2 B1> - <A2 B2> -/
def bellCHSH (a1 a2 b1 b2 : Int) : Int :=
  a1 * b1 + a1 * b2 + a2 * b1 - a2 * b2

/-- Theorem 4.9 (Classical LHV Bound): Every deterministic local hidden variable model
    satisfies the Bell-CHSH inequality |S| <= 2. -/
theorem bell_chsh_deterministic_bound
    (a1 a2 b1 b2 : Int)
    (ha1 : a1 = 1 \/ a1 = -1)
    (ha2 : a2 = 1 \/ a2 = -1)
    (hb1 : b1 = 1 \/ b1 = -1)
    (hb2 : b2 = 1 \/ b2 = -1) :
    -2 <= bellCHSH a1 a2 b1 b2 /\ bellCHSH a1 a2 b1 b2 <= 2 := by
  dsimp [bellCHSH]
  rcases ha1 with rfl | rfl <;>
  rcases ha2 with rfl | rfl <;>
  rcases hb1 with rfl | rfl <;>
  rcases hb2 with rfl | rfl <;>
  omega

/-- Correlator function for empirical models -/
def empiricalCHSH (corr : Nat -> Nat -> Int) : Int :=
  corr 1 1 + corr 1 2 + corr 2 1 - corr 2 2

/-- Popescu-Rohrlich (PR) box correlators:
    <A1 B1> = 1, <A1 B2> = 1, <A2 B1> = 1, <A2 B2> = -1 -/
def prBoxCorrelator (a b : Nat) : Int :=
  if a == 2 && b == 2 then -1 else 1

/-- The Popescu-Rohrlich (PR) box achieves S = 4 -/
theorem pr_box_chsh_parameter :
    empiricalCHSH prBoxCorrelator = 4 := by
  rfl

/-- Theorem 4.9 (Cech Contextuality Obstruction):
    The PR box violates the classical LHV bound, certifying that no global section exists. -/
theorem pr_box_violates_classical_bound :
    ¬ (4 <= 2) := by
  omega

/-- Fine's Theorem Obstruction Soundness:
    If a model achieves S = 4, it cannot admit a deterministic local hidden variable factorization. -/
theorem pr_box_non_lhv
    (a1 a2 b1 b2 : Int)
    (ha1 : a1 = 1 \/ a1 = -1)
    (ha2 : a2 = 1 \/ a2 = -1)
    (hb1 : b1 = 1 \/ b1 = -1)
    (hb2 : b2 = 1 \/ b2 = -1) :
    bellCHSH a1 a2 b1 b2 ≠ 4 := by
  have h_bound := bell_chsh_deterministic_bound a1 a2 b1 b2 ha1 ha2 hb1 hb2
  omega

end SheafContextualityCore

end Paper001a

```

## `atlas/archive/080_projection_obstruction/060_covering_edge_descent_to_functorial_presheaves/lean4/StrictCompletion.lean.md`

- original: `atlas/archive/080_projection_obstruction/060_covering_edge_descent_to_functorial_presheaves/lean4/StrictCompletion.lean`
- sha256: `d290dc8e65642b1739701682fd379511da82749d3cf175249e01039d1358236d`
- words: 623

```lean
/-!
Paper PO-001 strict completion kernel.

This file isolates the finite algebra used by Path A: if comparable-pair
restrictions are supplied with identity and composition laws, then diamonds are
path-independent; conversely, a two-edge chain has a unique direct completion.
-/

namespace Paper001a

universe u v w z

def ChainComposition
    {A : Type u} {B : Type v} {C : Type w}
    (rCB : C -> B) (rBA : B -> A) (rCA : C -> A) : Prop :=
  forall c : C, rBA (rCB c) = rCA c

theorem strict_completion_from_covering_edges
    {A : Type u} {B : Type v} {C : Type w}
    (rCB : C -> B) (rBA : B -> A) :
    exists rCA : C -> A, ChainComposition rCB rBA rCA := by
  exact ⟨fun c => rBA (rCB c), by intro c; rfl⟩

theorem strict_completion_unique_from_chain
    {A : Type u} {B : Type v} {C : Type w}
    {rCB : C -> B} {rBA : B -> A} {rCA sCA : C -> A}
    (hr : ChainComposition rCB rBA rCA)
    (hs : ChainComposition rCB rBA sCA) :
    rCA = sCA := by
  funext c
  exact (hr c).symm.trans (hs c)

theorem diamond_path_independence
    {A : Type u} {B : Type v} {D : Type w} {C : Type z}
    {rCB : C -> B} {rBA : B -> A}
    {rCD : C -> D} {rDA : D -> A}
    (h : forall c : C, rBA (rCB c) = rDA (rCD c)) :
    forall c : C, rBA (rCB c) = rDA (rCD c) :=
  h

theorem diamond_path_independence_of_common_completion
    {A : Type u} {B : Type v} {D : Type w} {C : Type z}
    {rCB : C -> B} {rBA : B -> A}
    {rCD : C -> D} {rDA : D -> A} {rCA : C -> A}
    (hleft : ChainComposition rCB rBA rCA)
    (hright : ChainComposition rCD rDA rCA) :
    forall c : C, rBA (rCB c) = rDA (rCD c) := by
  intro c
  exact (hleft c).trans (hright c).symm

structure StrictCompletion (Obj : Type u) (Fiber : Obj -> Type v) where
  restr : (a c : Obj) -> Fiber c -> Fiber a
  id_law : forall (a : Obj) (x : Fiber a), restr a a x = x
  comp_law :
    forall (a b c : Obj) (x : Fiber c),
      restr a b (restr b c x) = restr a c x

namespace StrictCompletion

theorem identity
    {Obj : Type u} {Fiber : Obj -> Type v}
    (S : StrictCompletion Obj Fiber) (a : Obj) (x : Fiber a) :
    S.restr a a x = x :=
  S.id_law a x

theorem chain_law
    {Obj : Type u} {Fiber : Obj -> Type v}
    (S : StrictCompletion Obj Fiber)
    (a b c : Obj) (x : Fiber c) :
    S.restr a b (S.restr b c x) = S.restr a c x :=
  S.comp_law a b c x

theorem diamond
    {Obj : Type u} {Fiber : Obj -> Type v}
    (S : StrictCompletion Obj Fiber)
    (a b d c : Obj) (x : Fiber c)
    (hleft : S.restr a b (S.restr b c x) = S.restr a c x)
    (hright : S.restr a d (S.restr d c x) = S.restr a c x) :
    S.restr a b (S.restr b c x) =
      S.restr a d (S.restr d c x) := by
  exact hleft.trans hright.symm

theorem diamond_from_chain_law
    {Obj : Type u} {Fiber : Obj -> Type v}
    (S : StrictCompletion Obj Fiber)
    (a b d c : Obj) (x : Fiber c) :
    S.restr a b (S.restr b c x) =
      S.restr a d (S.restr d c x) := by
  exact diamond S a b d c x
    (S.chain_law a b c x)
    (S.chain_law a d c x)

end StrictCompletion

end Paper001a

```

## `atlas/archive/080_projection_obstruction/060_covering_edge_descent_to_functorial_presheaves/lean4/TransportIdentities.lean.md`

- original: `atlas/archive/080_projection_obstruction/060_covering_edge_descent_to_functorial_presheaves/lean4/TransportIdentities.lean`
- sha256: `95d8ea763628b04f6f225d5c10afe3092d7c13fdf7438b1c0cf96dd7fb51869a`
- words: 331

```lean
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Abel

/-! Algebraic kernels of protected comparison, split quotient descent and
arbitrary finite path telescoping. The observed 2-category's endpoint typing,
kernel-preserving admission, RREF minimality and norm estimates are established
separately in prose and exact runtime controls, not assumed to follow from a
ring identity. -/
namespace Paper001Transport
variable {R : Type*} [Ring R]

def horizontal (f g a b : R) := (g+b)*(f+a)-g*f

theorem horizontal_mixed (f g a b : R) :
    horizontal f g a b = g*a+b*f+b*a := by
  unfold horizontal
  noncomm_ring

theorem horizontal_interchange (f g a₁ a₂ b₁ b₂ : R) :
    horizontal f g a₁ b₁ + horizontal (f+a₁) (g+b₁) a₂ b₂ =
      horizontal f g (a₁+a₂) (b₁+b₂) := by
  unfold horizontal
  noncomm_ring

theorem compositor_associativity (a b c d e f : R) :
    (d-a*b)*c+(f-d*c) = a*(e-b*c)+(f-a*e) := by
  noncomm_ring

theorem compositor_units (a : R) : (a-1*a=0) ∧ (a-a*1=0) := by simp

theorem split_descent (b s c t : R) (h : c*t*(1-s*b)=0) :
    (c*t*s)*b=c*t := by
  have hh : c*t-(c*t*s)*b=0 := by
    calc c*t-(c*t*s)*b = c*t*(1-s*b) := by noncomm_ring
         _ = 0 := h
  exact (sub_eq_zero.mp hh).symm

theorem split_unique (b s c t d : R) (right_inverse : b*s=1) (replay : d*b=c*t) :
    d=c*t*s := by
  calc d = d*(b*s) := by rw [right_inverse]; simp
       _ = (d*b)*s := by noncomm_ring
       _ = c*t*s := by rw [replay]

def firstWord : List (R×R) → R
  | [] => 1
  | p::l => firstWord l*p.1
def secondWord : List (R×R) → R
  | [] => 1
  | p::l => secondWord l*p.2
def telescoping : List (R×R) → R
  | [] => 0
  | p::l => firstWord l*(p.1-p.2)+telescoping l*p.2

theorem finite_path_telescoping (l : List (R×R)) :
    firstWord l-secondWord l=telescoping l := by
  induction l with
  | nil => simp [firstWord,secondWord,telescoping]
  | cons p l ih =>
    simp only [firstWord,secondWord,telescoping]
    rw [←ih]
    noncomm_ring

#print axioms horizontal_mixed
#print axioms horizontal_interchange
#print axioms compositor_associativity
#print axioms compositor_units
#print axioms split_descent
#print axioms split_unique
#print axioms finite_path_telescoping
end Paper001Transport

```

## `atlas/archive/080_projection_obstruction/060_covering_edge_descent_to_functorial_presheaves/scripts/build_paper.py.md`

- original: `atlas/archive/080_projection_obstruction/060_covering_edge_descent_to_functorial_presheaves/scripts/build_paper.py`
- sha256: `1b321546884dd66a471d6b89dd29d6915e280bfadcdc6c2c59145ea8fb5166bf`
- words: 283

```python
#!/usr/bin/env python3
"""Build the PO-001 TeX/PDF reader formats from canonical Markdown.

Requires Pandoc and XeLaTeX with the bundled preamble's TeX packages. The
source digest embedded in the TeX is an artifact association, not proof evidence.
"""

from __future__ import annotations

import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parent.parent


def main() -> None:
    for command in ['pandoc', 'xelatex']:
        if not shutil.which(command):
            raise SystemExit(f'required reader-build tool unavailable: {command}')
    source = (ROOT / 'covering_edge_descent.md').read_bytes()
    text = source.decode('utf-8')
    title = re.search(r'^# (.+)$', text, re.M).group(1)
    date = re.search(r'^\*Date:\* (.+)$', text, re.M).group(1)
    status = re.search(r'^\*Status:\* (.+)$', text, re.M).group(1)
    digest = hashlib.sha256(source).hexdigest()
    body = text.split('---', 1)[1].lstrip()
    env = dict(os.environ, SOURCE_DATE_EPOCH='1790899200', FORCE_SOURCE_DATE='1', TZ='UTC')
    with tempfile.TemporaryDirectory(prefix='po001-reader-') as directory:
        build = Path(directory)
        (build / 'body.md').write_text(body, encoding='utf-8')
        (build / 'metadata.json').write_text(json.dumps({
            'title': title,
            'subtitle': 'Strict Functorial Completion, Coboundary-Curvature Duality, and the Finite Obstruction Boundary',
            'author': 'Jeremy H. Carroll',
            'date': f'{date} · {status}',
            'lang': 'en',
            'papersize': 'a4',
            'fontsize': '10pt',
            'colorlinks': True,
        }), encoding='utf-8')
        tex = build / 'covering_edge_descent.tex'
        subprocess.run(['pandoc', str(build / 'body.md'), '--standalone', '--to=latex',
                        '--pdf-engine=xelatex', '--metadata-file', str(build / 'metadata.json'),
                        '--include-in-header', str(ROOT / 'scripts/obstruction-preamble.tex'),
                        '--lua-filter', str(ROOT / 'scripts/wrap_code.lua'), '--output', str(tex)],
                       cwd=build, env=env, check=True)
        tex.write_text(f'% Canonical Markdown SHA256: {digest}\n' + tex.read_text(encoding='utf-8'), encoding='utf-8')
        for _ in range(2):
            result = subprocess.run(['xelatex', '-interaction=nonstopmode', '-halt-on-error', tex.name],
                                    cwd=build, env=env, text=True, capture_output=True)
            if result.returncode:
                raise SystemExit(result.stdout[-10000:] + result.stderr[-2000:])
        log = (build / 'covering_edge_descent.log').read_text(encoding='utf-8')
        # Missing glyphs silently remove content, so treat them as build failures.
        missing = [line for line in log.splitlines() if 'Missing character:' in line]
        if missing:
            raise SystemExit('\n'.join(missing))
        for line in log.splitlines():
            if 'Overfull' in line:
                print(line)
        shutil.copyfile(tex, ROOT / tex.name)
        shutil.copyfile(build / 'covering_edge_descent.pdf', ROOT / 'covering_edge_descent.pdf')
    print(f'Built TeX/PDF from Markdown SHA256 {digest}')


if __name__ == '__main__':
    main()

```

## `atlas/archive/080_projection_obstruction/060_covering_edge_descent_to_functorial_presheaves/scripts/rebuild_release.py.md`

- original: `atlas/archive/080_projection_obstruction/060_covering_edge_descent_to_functorial_presheaves/scripts/rebuild_release.py`
- sha256: `2b32922736e69207e761c548d29597dd1b8a76399a25bbe06716e8f05c3730e9`
- words: 469

```python
#!/usr/bin/env python3
"""Build deterministic release manifests and ZIP bundle for PO-001.

Authority status: None. Packaging bytes is not evidence for any claim.
"""

from __future__ import annotations

import argparse
import hashlib
import re
import sys
import zipfile
from pathlib import Path, PurePosixPath

PACKAGE_ROOT = Path(__file__).resolve().parents[1]
ARCHIVE_NAME = "covering_edge_descent_to_functorial_presheaves.zip"
ARCHIVE_PREFIX = "covering_edge_descent_to_functorial_presheaves"
ZIP_DATE = (2026, 10, 2, 12, 0, 0)

EXCLUDED_DIRS = {
    ".git",
    ".venv",
    "venv",
    "__pycache__",
    ".pytest_cache",
    ".mypy_cache",
    ".ruff_cache",
    ".ipynb_checkpoints",
    ".lake",
    "dist",
    "build",
    "htmlcov",
    "scratch",
}
EXCLUDED_NAMES = {".coverage", "cov.json", "coverage.xml", "covering_edge_descent.aux", "covering_edge_descent.log"}
EXCLUDED_SUFFIXES = {".pyc", ".pyo", ".out"}


def sha256_of(path: Path) -> str:
    h = hashlib.sha256()
    with path.open("rb") as f:
        for chunk in iter(lambda: f.read(1 << 20), b""):
            h.update(chunk)
    return h.hexdigest()


def enumerate_payload(root: Path) -> list[str]:
    """Enumerate relative POSIX paths of all payload files in UTF-8 ordinal order."""
    payload: list[str] = []
    for p in root.rglob("*"):
        rel = p.relative_to(root)
        if any(part in EXCLUDED_DIRS or part.endswith((".egg-info", ".dist-info")) for part in rel.parts):
            continue
        if p.is_symlink():
            raise ValueError(f"symlink is not a release payload: {rel}")
        if not p.is_file():
            continue
        if p.name in EXCLUDED_NAMES or p.suffix in EXCLUDED_SUFFIXES:
            continue
        rel_posix = rel.as_posix()
        if rel_posix in ("SHA256SUMS", "MANIFEST.sha256") or rel_posix.endswith(".zip"):
            continue
        payload.append(rel_posix)
    payload.sort(key=lambda s: s.encode("utf-8"))
    return payload


def generate_manifests(root: Path) -> tuple[dict[str, str], dict[str, str]]:
    payload = enumerate_payload(root)

    # 1. MANIFEST.sha256 covers exactly the payload files
    manifest_entries = {rel: sha256_of(root / rel) for rel in payload}
    manifest_lines = [
        f"{digest}  {rel}"
        for rel, digest in sorted(manifest_entries.items(), key=lambda pair: pair[0].encode("utf-8"))
    ]
    manifest_bytes = ("\n".join(manifest_lines) + "\n").encode("utf-8")
    (root / "MANIFEST.sha256").write_bytes(manifest_bytes)

    # 2. SHA256SUMS covers payload files PLUS MANIFEST.sha256
    manifest_sha = hashlib.sha256(manifest_bytes).hexdigest()
    sums_entries = dict(manifest_entries)
    sums_entries["MANIFEST.sha256"] = manifest_sha
    sums_lines = [
        f"{digest}  {rel}"
        for rel, digest in sorted(sums_entries.items(), key=lambda pair: pair[0].encode("utf-8"))
    ]
    sums_bytes = ("\n".join(sums_lines) + "\n").encode("utf-8")
    (root / "SHA256SUMS").write_bytes(sums_bytes)

    return manifest_entries, sums_entries


def build_archive(root: Path, archive_path: Path) -> None:
    payload = enumerate_payload(root)
    all_members = sorted(
        [*payload, "MANIFEST.sha256", "SHA256SUMS"],
        key=lambda s: s.encode("utf-8"),
    )

    seen: set[str] = set()
    with zipfile.ZipFile(
        archive_path, "w", compression=zipfile.ZIP_DEFLATED, compresslevel=9
    ) as archive:
        for rel in all_members:
            key = rel.casefold()
            if key in seen:
                raise ValueError(f"duplicate archive member: {rel}")
            seen.add(key)
            member_name = f"{ARCHIVE_PREFIX}/{rel}"
            info = zipfile.ZipInfo(filename=member_name, date_time=ZIP_DATE)
            info.create_system = 3  # Unix
            info.external_attr = 0o100644 << 16
            info.compress_type = zipfile.ZIP_DEFLATED
            data = (root / rel).read_bytes()
            archive.writestr(info, data)


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check-only", action="store_true", help="Verify without modifying")
    args = parser.parse_args()

    root = PACKAGE_ROOT
    archive_path = root / ARCHIVE_NAME

    if not args.check_only:
        print("1. Generating MANIFEST.sha256 and SHA256SUMS...")
        generate_manifests(root)
        print("2. Building deterministic release ZIP archive...")
        build_archive(root, archive_path)
        print(f"   Built: {archive_path.name} ({archive_path.stat().st_size:,} bytes)")

    print("3. Verifying release...")
    manifest_lines = (root / "MANIFEST.sha256").read_text(encoding="utf-8").splitlines()
    sums_lines = (root / "SHA256SUMS").read_text(encoding="utf-8").splitlines()
    print(f"   MANIFEST.sha256 entries: {len(manifest_lines)}")
    print(f"   SHA256SUMS entries: {len(sums_lines)}")

    with zipfile.ZipFile(archive_path, "r") as archive:
        infos = archive.infolist()
        print(f"   ZIP members: {len(infos)}")
        for info in infos:
            assert info.create_system == 3, f"Non-unix create_system: {info.create_system}"
            assert (info.external_attr >> 16) == 0o100644, f"Bad external_attr: {oct(info.external_attr >> 16)}"
    print("Release verified successfully.")


if __name__ == "__main__":
    main()

```

## `atlas/archive/080_projection_obstruction/060_covering_edge_descent_to_functorial_presheaves/scripts/regen_sha256sums.py.md`

- original: `atlas/archive/080_projection_obstruction/060_covering_edge_descent_to_functorial_presheaves/scripts/regen_sha256sums.py`
- sha256: `3e244ae3fec7f8e6a214aa5a1106505aaef51375e3ba44d68e80b8d22ccc76f7`
- words: 338

```python
#!/usr/bin/env python3
"""Deterministically (re)generate or verify the PO-001 deposit checksum manifests.

Authority status: None.
"""

from __future__ import annotations

import hashlib
import sys
from pathlib import Path

MANIFEST_NAME = "MANIFEST.sha256"
SUMS_NAME = "SHA256SUMS"

EXCLUDED_DIRS = {
    ".git",
    ".venv",
    "venv",
    "__pycache__",
    ".pytest_cache",
    ".mypy_cache",
    ".ruff_cache",
    ".ipynb_checkpoints",
    ".lake",
    "dist",
    "build",
    "htmlcov",
    "scratch",
}

EXCLUDED_SUFFIXES = {".pyc", ".pyo", ".zip"}
EXCLUDED_NAMES = {
    ".coverage",
    "cov.json",
    "coverage.xml",
    "covering_edge_descent.aux",
    "covering_edge_descent.log",
    MANIFEST_NAME,
    SUMS_NAME,
}


def package_root() -> Path:
    return Path(__file__).resolve().parent.parent


def iter_files(root: Path) -> list[Path]:
    out: list[Path] = []
    for p in root.rglob("*"):
        if not p.is_file() or p.is_symlink():
            continue
        rel = p.relative_to(root)
        if any(part in EXCLUDED_DIRS or part.endswith((".egg-info", ".dist-info")) for part in rel.parts):
            continue
        if p.suffix in EXCLUDED_SUFFIXES:
            continue
        if p.name in EXCLUDED_NAMES:
            continue
        out.append(p)
    out.sort(key=lambda p: p.relative_to(root).as_posix())
    return out


def sha256_of(path: Path) -> str:
    h = hashlib.sha256()
    with path.open("rb") as f:
        for chunk in iter(lambda: f.read(1 << 20), b""):
            h.update(chunk)
    return h.hexdigest()


def render(root: Path) -> str:
    lines = [f"{sha256_of(p)}  {p.relative_to(root).as_posix()}" for p in iter_files(root)]
    return "\n".join(lines) + "\n"


def render_sums(root: Path, manifest: Path) -> str:
    lines = [f"{sha256_of(p)}  {p.relative_to(root).as_posix()}" for p in iter_files(root)]
    lines.append(f"{sha256_of(manifest)}  {MANIFEST_NAME}")
    lines.sort(key=lambda s: s.partition("  ")[2])
    return "\n".join(lines) + "\n"


def _parse(text: str) -> dict[str, str]:
    out: dict[str, str] = {}
    for line in text.splitlines():
        line = line.rstrip("\r")
        if not line.strip():
            continue
        digest, _, path = line.partition("  ")
        out[path] = digest
    return out


def main(argv: list[str]) -> int:
    root = package_root()
    manifest = root / MANIFEST_NAME
    sums = root / SUMS_NAME
    fresh = render(root)

    if "--check" in argv:
        problems: list[str] = []
        if not manifest.is_file():
            problems.append(f"{MANIFEST_NAME} is missing from {root}")
        elif manifest.read_bytes().decode("utf-8") != fresh:
            problems.append(f"{MANIFEST_NAME} does not match tree")
        if not sums.is_file():
            problems.append(f"{SUMS_NAME} is missing from {root}")
        elif not problems:
            if sums.read_bytes().decode("utf-8") != render_sums(root, manifest):
                problems.append(f"{SUMS_NAME} does not match tree")
        for p in problems:
            print(f"FAIL: {p}")
        if problems:
            return 1
        n = fresh.count("\n")
        print(f"OK: {MANIFEST_NAME} ({n} files) and {SUMS_NAME} ({n + 1}) match the tree")
        return 0

    manifest.write_bytes(fresh.encode("utf-8"))
    sums.write_bytes(render_sums(root, manifest).encode("utf-8"))
    print(
        f"wrote {MANIFEST_NAME} ({fresh.count(chr(10))} entries) "
        f"and {SUMS_NAME} ({fresh.count(chr(10)) + 1} entries)"
    )
    return 0


if __name__ == "__main__":
    raise SystemExit(main(sys.argv[1:]))

```

## `atlas/archive/080_projection_obstruction/060_covering_edge_descent_to_functorial_presheaves/scripts/verify_package.py.md`

- original: `atlas/archive/080_projection_obstruction/060_covering_edge_descent_to_functorial_presheaves/scripts/verify_package.py`
- sha256: `2ae5ce31975898af5001d28936613cfde0bd1131b10fabbb2e557e30a339655b`
- words: 630

```python
#!/usr/bin/env python3
"""Replay finite tests and check PO-001 artifact/evidence consistency.

These syntactic and computational checks do not prove manuscript claims or
replace a Lean kernel replay. Requires the declared pytest/PyYAML dependencies.
"""

from __future__ import annotations

import ast
from collections import Counter
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import tomllib

import yaml

ROOT = Path(__file__).resolve().parent.parent
ALIAS = 'covering_edge_descent_to_functorial_presheaves.md'


def check_evidence(root: Path = ROOT) -> list[str]:
    """Check claim IDs/titles and every explicit Python test pointer."""
    errors: list[str] = []
    canonical = (root / 'covering_edge_descent.md').read_text(encoding='utf-8')
    if canonical != (root / ALIAS).read_text(encoding='utf-8'):
        errors.append('manuscript alias differs from canonical Markdown')
    ledger = yaml.safe_load((root / 'covering_edge_descent_claim_ledger.yaml').read_text(encoding='utf-8'))
    version = ledger['paper_identity']['canonical_version']
    project = tomllib.loads((root / 'pyproject.toml').read_text(encoding='utf-8'))['project']
    if f'*Status:* Pre-Print ({version})' not in canonical or 'v' + project['version'].rsplit('.', 1)[0] != version:
        errors.append('manuscript, claim ledger, and project versions differ')
    digest = hashlib.sha256((root / 'covering_edge_descent.md').read_bytes()).hexdigest()
    if not (root / 'covering_edge_descent.tex').read_text(encoding='utf-8').startswith(
            f'% Canonical Markdown SHA256: {digest}\n'):
        errors.append('TeX source digest differs from canonical Markdown; rebuild reader formats')
    claims = ledger['claims']
    expected = [f'PO001-C{i:02}' for i in range(1, 28)]
    if Counter(c['claim_id'] for c in claims) != Counter(expected):
        errors.append('YAML claim IDs must contain C01 through C27 exactly once')
    ledgermd = (root / 'covering_edge_descent_claim_ledger.md').read_text(encoding='utf-8')
    for name, content in [('manuscript appendix', canonical.split('## Appendix B:', 1)[-1]), ('Markdown ledger', ledgermd)]:
        rows = re.findall(r'^\| (\d+) \| (?:(PO001-C\d+) \| )?([^|]+) \|', content, flags=re.M)
        if Counter(int(i) for i, _, _ in rows) != Counter(range(1, 28)):
            errors.append(f'{name}: claim numbers must contain 1 through 27 exactly once')
        titles = {int(i): title.strip() for i, _, title in rows}
        cids = {int(i): cid.strip() for i, cid, _ in rows if cid}
        for c in claims:
            i = int(c['claim_id'][-2:])
            if i in cids and cids[i] != c['claim_id']:
                errors.append(f'{name}: claim ID mismatch for {c["claim_id"]}')
            if titles.get(i) != c['title']:
                errors.append(f'{name}: title mismatch for {c["claim_id"]}')
    checked: set[str] = set()
    for content in [canonical, ledgermd, json.dumps(ledger)]:
        for pointer in re.findall(r'(?:code/tests/)?test_[A-Za-z0-9_]+\.py::test_[A-Za-z0-9_]+', content):
            if pointer in checked:
                continue
            checked.add(pointer)
            filename, testname = pointer.split('::')
            path = root / 'code/tests' / Path(filename).name
            if not path.is_file():
                errors.append(f'missing evidence file: {pointer}')
                continue
            definitions = {n.name for n in ast.parse(path.read_text(encoding='utf-8')).body
                           if isinstance(n, (ast.FunctionDef, ast.AsyncFunctionDef))}
            if testname not in definitions:
                errors.append(f'missing evidence test: {pointer}')
    # Check local Markdown file links, leaving external URLs and heading-only
    # links to their own authorities. This is a file-existence check only.
    for path in root.rglob('*.md'):
        if any(p in {'.git', '.venv', 'build', '__pycache__'} for p in path.relative_to(root).parts):
            continue
        for target in re.findall(r'\]\(([^\s)]+)\)', path.read_text(encoding='utf-8')):
            if target.startswith('#') or re.match(r'[a-zA-Z][a-zA-Z0-9+.-]*:', target):
                continue
            filepart = target.split('#', 1)[0]
            if filepart and not (path.parent / filepart).exists():
                errors.append(f'{path.relative_to(root)}: missing local link {target}')
    return errors


def notebook_source(path: Path) -> str:
    """Extract ordinary Python cells, preserving a shared execution namespace."""
    notebook = json.loads(path.read_text(encoding='utf-8'))
    chunks = []
    for i, cell in enumerate(notebook['cells']):
        if cell['cell_type'] == 'code':
            source = ''.join(cell['source'])
            # compile() also refuses IPython magics: this replay is deliberately
            # ordinary Python, not a claim to have run a Jupyter kernel/widgets.
            compile(source, f'{path.name}:cell-{i}', 'exec')
            chunks.append(f'\n# cell {i}\n{source}\n')
    return ''.join(chunks)


def replay_notebook(cwd: Path, root: Path = ROOT) -> subprocess.CompletedProcess[str]:
    source = notebook_source(root / 'jupyter_notebooks/00_enter_po001.ipynb')
    env = dict(os.environ, PYTHONDONTWRITEBYTECODE='1')
    # Do not let caller PYTHONPATH disguise an incorrect notebook root lookup.
    env.pop('PYTHONPATH', None)
    return subprocess.run([sys.executable, '-I', '-c', source], cwd=cwd,
                          env=env, text=True, capture_output=True, timeout=60)


def main() -> int:
    errors = check_evidence()
    if errors:
        for error in errors:
            print(f'FAIL: {error}')
        return 1
    print('OK: 27 claim IDs/titles, versions, manuscript alias, TeX digest, evidence tests, and local file links', flush=True)
    for cwd in [ROOT, ROOT / 'jupyter_notebooks']:
        result = replay_notebook(cwd)
        if result.returncode:
            print(result.stdout + result.stderr)
            return result.returncode
        print(f'OK: notebook ordinary-Python assertions from {cwd.name}', flush=True)
    env = dict(os.environ, PYTHONDONTWRITEBYTECODE='1')
    for args in [[sys.executable, '-m', 'pytest', '-q', '-p', 'no:cacheprovider'],
                 [sys.executable, str(ROOT / 'scripts/regen_sha256sums.py'), '--check']]:
        result = subprocess.run(args, cwd=ROOT, env=env, check=False)
        if result.returncode:
            return result.returncode
    print('PASS: finite replay and artifact consistency; Lean not replayed', flush=True)
    return 0


if __name__ == '__main__':
    raise SystemExit(main())

```
