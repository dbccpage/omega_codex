"""Simplicial complexes, difference operators (d0, d1, d2), divergence, and cycle rank.

AuthorityEffect: None; not PROVED; exact rational simplicial cochain calculus.
"""

from __future__ import annotations

from dataclasses import dataclass
from fractions import Fraction
from typing import Sequence, Union

from .core import require_fraction, require_int

Vertex = Union[int, str]
Edge = tuple[Vertex, Vertex]
Face = tuple[Vertex, Vertex, Vertex]
Tetrahedron = tuple[Vertex, Vertex, Vertex, Vertex]
Matrix = tuple[tuple[Fraction, ...], ...]


@dataclass(frozen=True)
class FiniteComplex:
    """Finite oriented simplicial complex over discrete sets."""
    vertices: tuple[Vertex, ...]
    edges: tuple[Edge, ...]
    faces: tuple[Face, ...] = ()
    tetrahedra: tuple[Tetrahedron, ...] = ()

    def __post_init__(self) -> None:
        object.__setattr__(self, "vertices", tuple(self.vertices))
        object.__setattr__(self, "edges", tuple(self.edges))
        object.__setattr__(self, "faces", tuple(self.faces))
        object.__setattr__(self, "tetrahedra", tuple(self.tetrahedra))


def d0_matrix(complex_: FiniteComplex) -> Matrix:
    """Construct the degree-0 coboundary matrix d0: C0 -> C1.

    Each row corresponds to an oriented edge e = (u, v):
    (d0 f)(u, v) = f(v) - f(u).
    Entry at column v is +1, entry at column u is -1.
    """
    v_idx = {v: i for i, v in enumerate(complex_.vertices)}
    rows: list[tuple[Fraction, ...]] = []
    n_v = len(complex_.vertices)

    for u, v in complex_.edges:
        row = [Fraction(0, 1)] * n_v
        if u not in v_idx or v not in v_idx:
            raise ValueError(f"Edge ({u}, {v}) contains vertex not in vertices")
        row[v_idx[v]] = Fraction(1, 1)
        row[v_idx[u]] = row[v_idx[u]] - Fraction(1, 1)
        rows.append(tuple(row))

    return tuple(rows)


def d1_matrix(complex_: FiniteComplex) -> Matrix:
    """Construct the degree-1 coboundary matrix d1: C1 -> C2.

    Each row corresponds to an oriented face f = (u, v, w):
    (d1 h)(u, v, w) = h(v, w) - h(u, w) + h(u, v).
    """
    edge_idx: dict[Edge, tuple[int, int]] = {}
    for i, (u, v) in enumerate(complex_.edges):
        edge_idx[(u, v)] = (i, 1)
        edge_idx[(v, u)] = (i, -1)

    n_e = len(complex_.edges)
    rows: list[tuple[Fraction, ...]] = []

    for u, v, w in complex_.faces:
        row = [Fraction(0, 1)] * n_e
        # + h(v, w)
        if (v, w) in edge_idx:
            i, s = edge_idx[(v, w)]
            row[i] += Fraction(s, 1)
        else:
            raise ValueError(f"Face boundary edge ({v}, {w}) not in edge set")

        # - h(u, w)
        if (u, w) in edge_idx:
            i, s = edge_idx[(u, w)]
            row[i] -= Fraction(s, 1)
        else:
            raise ValueError(f"Face boundary edge ({u}, {w}) not in edge set")

        # + h(u, v)
        if (u, v) in edge_idx:
            i, s = edge_idx[(u, v)]
            row[i] += Fraction(s, 1)
        else:
            raise ValueError(f"Face boundary edge ({u}, {v}) not in edge set")

        rows.append(tuple(row))

    return tuple(rows)


def d2_matrix(complex_: FiniteComplex) -> Matrix:
    """Construct the degree-2 coboundary matrix d2: C2 -> C3.

    Each row corresponds to an oriented tetrahedron (u, v, w, z):
    (d2 tau)(u, v, w, z) = tau(v, w, z) - tau(u, w, z) + tau(u, v, z) - tau(u, v, w).
    """
    # Map all 6 permutations of face vertices with parity
    face_idx: dict[Face, tuple[int, int]] = {}
    for i, (u, v, w) in enumerate(complex_.faces):
        # Even permutations: +1
        face_idx[(u, v, w)] = (i, 1)
        face_idx[(v, w, u)] = (i, 1)
        face_idx[(w, u, v)] = (i, 1)
        # Odd permutations: -1
        face_idx[(u, w, v)] = (i, -1)
        face_idx[(w, v, u)] = (i, -1)
        face_idx[(v, u, w)] = (i, -1)

    n_f = len(complex_.faces)
    rows: list[tuple[Fraction, ...]] = []

    for u, v, w, z in complex_.tetrahedra:
        row = [Fraction(0, 1)] * n_f
        # + tau(v, w, z)
        i, s = face_idx[(v, w, z)]
        row[i] += Fraction(s, 1)

        # - tau(u, w, z)
        i, s = face_idx[(u, w, z)]
        row[i] -= Fraction(s, 1)

        # + tau(u, v, z)
        i, s = face_idx[(u, v, z)]
        row[i] += Fraction(s, 1)

        # - tau(u, v, w)
        i, s = face_idx[(u, v, w)]
        row[i] -= Fraction(s, 1)

        rows.append(tuple(row))

    return tuple(rows)


def d0_adjoint(complex_: FiniteComplex, cochain: Sequence[object]) -> tuple[Fraction, ...]:
    """Compute the adjoint divergence (d0* x)(v) on vertices.

    (d0* x)(v) = sum_{e=(u, v)} x(e) - sum_{e=(v, w)} x(e).
    On any finite complex, the total divergence sum_v (d0* x)(v) vanishes identically.
    """
    if len(cochain) != len(complex_.edges):
        raise ValueError(f"Cochain length {len(cochain)} does not match edge count {len(complex_.edges)}")

    x = [require_fraction(c, f"cochain[{i}]") for i, c in enumerate(cochain)]
    v_idx = {v: i for i, v in enumerate(complex_.vertices)}
    div = [Fraction(0, 1)] * len(complex_.vertices)

    for (u, v), val in zip(complex_.edges, x):
        div[v_idx[v]] += val
        div[v_idx[u]] -= val

    return tuple(div)


def d1_operator_norm_1to1(
    complex_: FiniteComplex,
    weights: Sequence[object] | None = None,
) -> Fraction:
    """Compute the induced 1-to-1 operator norm ||d1||_{1 -> 1}.

    This is the maximum over all edges e of:
    sum_{f in faces} |(d1)_{f, e}| / w_e (defaulting to w_e = 1).
    """
    mat = d1_matrix(complex_)
    if not mat:
        return Fraction(0, 1)

    n_e = len(complex_.edges)
    w = (
        [require_fraction(c, f"weight[{i}]") for i, c in enumerate(weights)]
        if weights is not None
        else [Fraction(1, 1)] * n_e
    )
    for weight in w:
        if weight <= 0:
            raise ValueError(f"Edge weights must be strictly positive: {weight}")

    max_norm = Fraction(0, 1)
    for j in range(n_e):
        col_sum = sum(abs(mat[i][j]) for i in range(len(mat)))
        col_norm = col_sum / w[j]
        if col_norm > max_norm:
            max_norm = col_norm

    return max_norm


def check_nilpotence_d1_d0(complex_: FiniteComplex) -> bool:
    """Verify simplicial nilpotence d1 o d0 = 0."""
    d0 = d0_matrix(complex_)
    d1 = d1_matrix(complex_)
    if not d1 or not d0:
        return True

    n_faces = len(d1)
    n_vertices = len(d0[0])
    n_edges = len(d0)

    for i in range(n_faces):
        for k in range(n_vertices):
            entry = sum(d1[i][j] * d0[j][k] for j in range(n_edges))
            if entry != 0:
                return False
    return True


def check_nilpotence_d2_d1(complex_: FiniteComplex) -> bool:
    """Verify simplicial nilpotence d2 o d1 = 0 on 3-simplices."""
    d1 = d1_matrix(complex_)
    d2 = d2_matrix(complex_)
    if not d2 or not d1:
        return True

    n_t = len(d2)
    n_edges = len(d1[0])
    n_faces = len(d1)

    for i in range(n_t):
        for k in range(n_edges):
            entry = sum(d2[i][j] * d1[j][k] for j in range(n_faces))
            if entry != 0:
                return False
    return True


def complete_graph_edges(n: int) -> int:
    """Calculate the number of edges in complete graph K_n: n(n - 1) / 2."""
    n_val = require_int(n, "complete_graph_edges.n")
    if n_val < 0:
        raise ValueError(f"Vertex count cannot be negative: {n_val}")
    return n_val * (n_val - 1) // 2


def complete_graph_cycle_rank(n: int) -> int:
    """Calculate the cycle rank dim(Z1) of complete graph K_n: (n - 1)(n - 2) / 2."""
    n_val = require_int(n, "complete_graph_cycle_rank.n")
    if n_val < 2:
        return 0
    return (n_val - 1) * (n_val - 2) // 2
