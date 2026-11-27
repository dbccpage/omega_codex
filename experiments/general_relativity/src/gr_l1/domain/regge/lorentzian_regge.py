"""4D Lorentzian Regge Simplicial Complex under Adaptive Subdivision.

AuthorityEffect: None.
"""

from __future__ import annotations

from dataclasses import dataclass, field
from typing import Any, Dict, List, Set, Tuple

import numpy as np


@dataclass
class Lorentzian4Complex:
    """Finite 4D Lorentzian simplicial complex with Minkowski vertex coordinates."""

    vertices: Dict[int, np.ndarray] = field(default_factory=dict)
    four_simplices: List[Tuple[int, ...]] = field(default_factory=list)
    tol: float = 1e-10

    cells: Dict[int, List[Tuple[int, ...]]] = field(default_factory=dict, init=False)
    _boundary_cache: Dict[int, np.ndarray] = field(default_factory=dict, init=False)

    def __post_init__(self) -> None:
        self.rebuild_topology()

    def __eq__(self, other: object) -> bool:
        if type(self) is not type(other) or not isinstance(other, Lorentzian4Complex):
            return False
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

    def edge_squared_interval(self, edge: Tuple[int, int]) -> float:
        """Compute Lorentzian invariant interval s_e^2 = -(Delta t)^2 + |Delta x|^2."""
        dx = self.edge_vector(edge)
        dt2 = float(dx[0] ** 2)
        dr2 = float(np.sum(dx[1:] ** 2))
        return dr2 - dt2

    def is_spacelike(self, edge: Tuple[int, int]) -> bool:
        """True if edge interval is spacelike: s_e^2 > tol."""
        return self.edge_squared_interval(edge) > self.tol

    def is_timelike(self, edge: Tuple[int, int]) -> bool:
        """True if edge interval is timelike: s_e^2 < -tol."""
        return self.edge_squared_interval(edge) < -self.tol

    def is_null(self, edge: Tuple[int, int]) -> bool:
        """True if edge interval is null/lightlike: |s_e^2| <= tol."""
        return abs(self.edge_squared_interval(edge)) <= self.tol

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

    def boundary_matrix(self, k: int) -> np.ndarray:
        """Assemble boundary operator matrix partial_k: C_k -> C_{k-1}."""
        if k in self._boundary_cache:
            return self._boundary_cache[k]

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
        return self.boundary_matrix(k + 1).T

    def verify_nilpotency(self, k: int) -> bool:
        """Verify partial_{k-1} o partial_k == 0 and d_k o d_{k-1} == 0."""
        b_k = self.boundary_matrix(k)
        b_km1 = self.boundary_matrix(k - 1)
        if b_km1.shape[0] == 0 or b_k.shape[1] == 0:
            return True
        prod = b_km1 @ b_k
        return bool(np.allclose(prod, 0.0, atol=1e-12))

    def boundary_tetrahedra(self) -> Set[Tuple[int, ...]]:
        """Identify boundary 3-simplices that belong to exactly one 4-simplex."""
        tetra_counts: Dict[Tuple[int, ...], int] = {}
        for s in self.cells.get(4, []):
            for i in range(5):
                t = tuple(sorted(s[:i] + s[i + 1 :]))
                tetra_counts[t] = tetra_counts.get(t, 0) + 1
        return {t for t, count in tetra_counts.items() if count == 1}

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
        """Verify d_2 omega_R == 0 and return residual norms."""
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
    "Lorentzian4Complex",
    "build_canonical_lorentzian_4simplex",
    "build_two_adjacent_lorentzian_4simplices",
]
