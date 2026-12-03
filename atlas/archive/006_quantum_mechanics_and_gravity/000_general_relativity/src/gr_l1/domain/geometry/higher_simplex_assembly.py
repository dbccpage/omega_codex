"""Higher-Simplex Assembly & Orientation-Consistent Boundary Engine.

Provides degree-generic simplex complex construction, skeleton-filtered higher cell detection,
orientation-consistent boundary matrix assembly d_k: C^k -> C^{k-1}, and
d_k o d_{k+1} = 0 nilpotency verification.

AuthorityEffect: None.
"""

from __future__ import annotations

import itertools
from dataclasses import dataclass, field
from typing import Any, Dict, List, Set, Tuple

import numpy as np


@dataclass
class SimplexComplex:
    """Finite simplicial complex indexed by dimension k."""

    vertices: List[Any]
    cells: Dict[int, List[Tuple[Any, ...]]] = field(default_factory=dict)
    max_dim: int = 0

    def __eq__(self, other: object) -> bool:
        if type(self) is not type(other) or not isinstance(other, SimplexComplex):
            return False
        return (self.vertices, self.cells, self.max_dim) == (
            other.vertices,
            other.cells,
            other.max_dim,
        )


def combinatorial_simplices(vertices: List[Any], dim: int) -> List[Tuple[Any, ...]]:
    """Generate all (dim + 1)-element combinations from vertices with canonical ordering."""
    sorted_verts = sorted(vertices)
    return [tuple(c) for c in itertools.combinations(sorted_verts, dim + 1)]


def filter_simplices_by_skeleton(
    candidates: List[Tuple[Any, ...]],
    existing_lower_cells: Set[Tuple[Any, ...]],
) -> List[Tuple[Any, ...]]:
    """Keep only candidate k-simplices whose every (k-1)-face is in existing_lower_cells."""
    valid_cells = []
    for cell in candidates:
        all_faces_present = True
        for i in range(len(cell)):
            face = cell[:i] + cell[i + 1 :]
            if face not in existing_lower_cells:
                all_faces_present = False
                break
        if all_faces_present:
            valid_cells.append(cell)
    return valid_cells


def detect_simplices(
    vertices: List[Any],
    existing_lower_cells: Set[Tuple[Any, ...]],
    dim: int,
) -> List[Tuple[Any, ...]]:
    """Discover all valid dim-simplices whose boundary skeleton exists."""
    candidates = combinatorial_simplices(vertices, dim)
    return filter_simplices_by_skeleton(candidates, existing_lower_cells)


def boundary_sum(
    cell: Tuple[Any, ...], lower_cochain_values: Dict[Tuple[Any, ...], float]
) -> float:
    """Evaluate coboundary alternating face sum: sum_{i=0}^k (-1)^i val(face_i)."""
    total = 0.0
    for i in range(len(cell)):
        face = cell[:i] + cell[i + 1 :]
        sign = (-1) ** i
        val = lower_cochain_values.get(face)
        if val is None:
            sorted_face = tuple(sorted(face))
            if sorted_face in lower_cochain_values:
                inv = sum(
                    1
                    for a in range(len(face))
                    for b in range(a + 1, len(face))
                    if face[a] > face[b]
                )
                perm_sign = -1 if (inv % 2 != 0) else 1
                val = lower_cochain_values[sorted_face] * perm_sign
            else:
                val = 0.0
        total += sign * val
    return total


def boundary_matrix(
    simplices_k: List[Tuple[Any, ...]],
    simplices_km1: List[Tuple[Any, ...]],
) -> np.ndarray:
    """Assemble orientation-consistent boundary matrix d_k of shape (|km1|, |k|)."""
    num_km1 = len(simplices_km1)
    num_k = len(simplices_k)
    if num_km1 == 0 or num_k == 0:
        return np.zeros((num_km1, num_k), dtype=float)

    face_index_map = {f: idx for idx, f in enumerate(simplices_km1)}
    mat = np.zeros((num_km1, num_k), dtype=float)

    for col_j, cell in enumerate(simplices_k):
        for i in range(len(cell)):
            face = cell[:i] + cell[i + 1 :]
            sign = (-1) ** i
            if face in face_index_map:
                row_i = face_index_map[face]
                mat[row_i, col_j] += sign

    return mat


def verify_nilpotency(d_km1: np.ndarray, d_k: np.ndarray, atol: float = 1e-12) -> bool:
    """Check that d_{k-1} o d_k = 0 holds numerically within tolerance."""
    if d_km1.size == 0 or d_k.size == 0:
        return True
    if d_km1.shape[1] != d_k.shape[0]:
        return False
    prod = d_km1 @ d_k
    return bool(np.all(np.abs(prod) <= atol))


def _populate_higher_dim(
    complex_obj: SimplexComplex, nodes: List[Any], k: int
) -> bool:
    lower_set = set(complex_obj.cells.get(k - 1, []))
    if not lower_set:
        return False
    higher_cells = detect_simplices(nodes, lower_set, dim=k)
    if not higher_cells:
        return False
    complex_obj.cells[k] = higher_cells
    return True


def assemble_from_network(network: Any, max_dim: int = 4) -> SimplexComplex:
    """Build a SimplexComplex from a Network and discover higher cells up to max_dim."""
    if isinstance(network, SimplexComplex):
        return network

    nodes = sorted(list(network.nodes))
    complex_obj = SimplexComplex(vertices=nodes, max_dim=max_dim)
    complex_obj.cells[0] = [(v,) for v in nodes]

    edges = {(min(u, v), max(u, v)) for u, v in network.edges}
    complex_obj.cells[1] = sorted(list(edges))
    if max_dim < 2:
        return complex_obj

    declared_faces = getattr(network, "faces", None)
    faces = (
        {tuple(sorted(f)) for f in declared_faces}
        if declared_faces is not None
        else set(detect_simplices(nodes, edges, dim=2))
    )
    complex_obj.cells[2] = sorted(list(faces))
    if max_dim < 3:
        return complex_obj

    declared_tets = getattr(network, "tetrahedra", None)
    if declared_tets is not None:
        complex_obj.cells[3] = sorted([tuple(sorted(t)) for t in declared_tets])
    else:
        _populate_higher_dim(complex_obj, nodes, 3)

    for k in range(4, max_dim + 1):
        if not _populate_higher_dim(complex_obj, nodes, k):
            break

    return complex_obj


def boundary_operators(complex_obj: SimplexComplex) -> Dict[int, np.ndarray]:
    """Generate all boundary matrices d_k for k = 1..max_dim."""
    operators: Dict[int, np.ndarray] = {}
    for k in range(1, complex_obj.max_dim + 1):
        cells_k = complex_obj.cells.get(k, [])
        cells_km1 = complex_obj.cells.get(k - 1, [])
        operators[k] = boundary_matrix(cells_k, cells_km1)
    return operators


def rational_boundary_matrix(
    simplices_k: List[Tuple[Any, ...]],
    simplices_km1: List[Tuple[Any, ...]],
) -> Any:
    """Assemble exact rational SymPy boundary matrix d_k of shape (|km1|, |k|)."""
    from sympy import Matrix

    num_km1 = len(simplices_km1)
    num_k = len(simplices_k)
    if num_km1 == 0 or num_k == 0:
        return Matrix.zeros(num_km1, num_k)

    face_index_map = {f: idx for idx, f in enumerate(simplices_km1)}
    mat = Matrix.zeros(num_km1, num_k)

    for col_j, cell in enumerate(simplices_k):
        for i in range(len(cell)):
            face = cell[:i] + cell[i + 1 :]
            sign = (-1) ** i
            if face in face_index_map:
                row_i = face_index_map[face]
                mat[row_i, col_j] += sign

    return mat


def exact_quotient_l1_distance(
    complex_obj: SimplexComplex,
    dim: int,
    cochain_raw: Any,
) -> Any:
    """Bridge simplicial boundary matrix with LinearRepairProblem to compute Phi_k."""
    from sympy import Matrix

    from gr_l1.domain.cochain.presentation import LinearRepairProblem

    cells_k = complex_obj.cells.get(dim, [])
    cells_km1 = complex_obj.cells.get(dim - 1, [])

    d_k_mat = rational_boundary_matrix(cells_k, cells_km1)
    coboundary_mat = d_k_mat.T

    problem = LinearRepairProblem(coboundary_mat)
    cochain_mat = Matrix(cochain_raw)
    return problem.quotient_l1_distance(cochain_mat)


def nilpotency_report(complex_obj: SimplexComplex) -> Dict[str, Any]:
    """Generate a certificate-style report checking d_k o d_{k+1} = 0."""
    ops = boundary_operators(complex_obj)
    results = {}
    all_nilpotent = True

    for k in sorted(ops.keys()):
        if k + 1 in ops:
            d_k = ops[k]
            d_kp1 = ops[k + 1]
            is_nil = verify_nilpotency(d_k, d_kp1)
            results[f"d_{k}_circ_d_{k+1}"] = {
                "is_nilpotent": is_nil,
                "d_k_shape": d_k.shape,
                "d_kp1_shape": d_kp1.shape,
            }
            if not is_nil:
                all_nilpotent = False

    return {
        "all_nilpotent": all_nilpotent,
        "max_dim_assembled": max(complex_obj.cells.keys()) if complex_obj.cells else 0,
        "cell_counts": {dim: len(c) for dim, c in complex_obj.cells.items()},
        "pairs_verified": results,
        "authority_effect": "None",
    }


def discover_higher_cells_for_lift(
    network: Any, from_degree: int
) -> Tuple[List[Tuple[Any, ...]], str]:
    """Return (cells, lift_kind) for a degree transition C^k -> C^{k+1}."""
    target_dim = from_degree + 1
    complex_obj = assemble_from_network(network, max_dim=target_dim + 1)
    cells = complex_obj.cells.get(target_dim, [])

    if cells:
        lift_kind = "tetrahedra" if target_dim == 3 else f"simplices_dim_{target_dim}"
        return cells, lift_kind
    return [], "unsupported"


__all__ = [
    "SimplexComplex",
    "assemble_from_network",
    "boundary_matrix",
    "boundary_operators",
    "boundary_sum",
    "combinatorial_simplices",
    "detect_simplices",
    "discover_higher_cells_for_lift",
    "exact_quotient_l1_distance",
    "filter_simplices_by_skeleton",
    "nilpotency_report",
    "rational_boundary_matrix",
    "verify_nilpotency",
]
