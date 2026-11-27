"""Pure discrete network topology and oriented coboundary/boundary operators.

contract_id: urn:omega:math:incidence_matrix:v1.0.0
contract_id: urn:omega:math:boundary_map:v1.0.0
AuthorityEffect: None.
"""

from __future__ import annotations

import itertools
from dataclasses import dataclass
from typing import Any, Optional

import numpy as np


@dataclass(frozen=True, slots=True)
class Network:
    """Directed network topology with optional 2-cell faces and 3-cell tetrahedra."""

    nodes: tuple[Any, ...]
    edges: tuple[tuple[Any, Any], ...]
    faces: Optional[tuple[tuple[Any, Any, Any], ...]] = None
    tetrahedra: Optional[tuple[tuple[Any, Any, Any, Any], ...]] = None

    def __post_init__(self) -> None:
        object.__setattr__(self, "nodes", tuple(self.nodes))
        object.__setattr__(self, "edges", tuple(tuple(e) for e in self.edges))
        if self.faces is not None:
            object.__setattr__(self, "faces", tuple(tuple(f) for f in self.faces))
        if self.tetrahedra is not None:
            object.__setattr__(self, "tetrahedra", tuple(tuple(t) for t in self.tetrahedra))
        node_set = set(self.nodes)
        for u, v in self.edges:
            if u not in node_set or v not in node_set:
                raise ValueError(f"Edge ({u}, {v}) references node(s) not in node set")

    def __eq__(self, other: object) -> bool:
        if type(self) is not type(other) or not isinstance(other, Network):
            return False
        return (self.nodes, self.edges, self.faces, self.tetrahedra) == (
            other.nodes,
            other.edges,
            other.faces,
            other.tetrahedra,
        )


def build_incidence(network: Network) -> tuple[np.ndarray, dict[Any, int]]:
    """Build boundary operator matrix d0 mapping 0-potentials to 1-chain edge differences."""
    node_idx = {n: i for i, n in enumerate(network.nodes)}
    n_e, n_v = len(network.edges), len(network.nodes)
    d0 = np.zeros((n_e, n_v))
    for e_i, (u, v) in enumerate(network.edges):
        d0[e_i, node_idx[u]] = -1.0
        d0[e_i, node_idx[v]] = 1.0
    return d0, node_idx


def build_face_boundary(network: Network) -> np.ndarray:
    """Build boundary operator matrix d1 mapping 2-cell face coefficients to 1-chain edge values."""
    faces = network.faces or ()
    n_e, n_f = len(network.edges), len(faces)
    d1 = np.zeros((n_e, n_f))
    edge_idx = {e: i for i, e in enumerate(network.edges)}

    for j, (u, v, w) in enumerate(faces):
        for x, y in [(u, v), (v, w), (w, u)]:
            if (x, y) in edge_idx:
                d1[edge_idx[(x, y)], j] += 1.0
            elif (y, x) in edge_idx:
                d1[edge_idx[(y, x)], j] -= 1.0
    return d1


def _face_in_faces(u: Any, v: Any, w: Any, face_set: set[tuple[Any, Any, Any]]) -> bool:
    for f in [(u, v, w), (v, w, u), (w, u, v), (u, w, v), (w, v, u), (v, u, w)]:
        if f in face_set:
            return True
    return False


def detect_tetrahedra(network: Network) -> list[tuple[Any, Any, Any, Any]]:
    """Detect or construct 3-cell tetrahedra (u,v,w,x) from network topology."""
    if network.tetrahedra is not None:
        return list(network.tetrahedra)
    if not network.faces or len(network.nodes) < 4:
        return []

    face_set = set(network.faces)
    nodes_sorted = sorted(network.nodes, key=str)
    tetrahedra: list[tuple[Any, Any, Any, Any]] = []
    for u, v, w, x in itertools.combinations(nodes_sorted, 4):
        if (
            _face_in_faces(v, w, x, face_set)
            and _face_in_faces(u, w, x, face_set)
            and _face_in_faces(u, v, x, face_set)
            and _face_in_faces(u, v, w, face_set)
        ):
            tetrahedra.append((u, v, w, x))
    return tetrahedra


def _find_face_entry(
    face_idx: dict[tuple[Any, Any, Any], int],
    fu: Any,
    fv: Any,
    fw: Any,
) -> tuple[int, float]:
    for f in [(fu, fv, fw), (fv, fw, fu), (fw, fu, fv)]:
        if f in face_idx:
            return face_idx[f], 1.0
    for f in [(fu, fw, fv), (fw, fv, fu), (fv, fu, fw)]:
        if f in face_idx:
            return face_idx[f], -1.0
    return -1, 0.0


def build_tetrahedron_boundary(
    network: Network,
) -> tuple[np.ndarray, list[tuple[Any, Any, Any, Any]]]:
    """Build boundary operator matrix d2 mapping 3-cell tetrahedra to 2-cell faces."""
    tetrahedra = detect_tetrahedra(network)
    faces = network.faces or ()
    n_f, n_t = len(faces), len(tetrahedra)
    d2 = np.zeros((n_f, n_t))
    if n_f == 0 or n_t == 0:
        return d2, tetrahedra

    face_idx = {f: i for i, f in enumerate(faces)}
    for k, (u, v, w, x) in enumerate(tetrahedra):
        face_specs = [(1.0, v, w, x), (-1.0, u, w, x), (1.0, u, v, x), (-1.0, u, v, w)]
        for coef, fu, fv, fw in face_specs:
            idx, s = _find_face_entry(face_idx, fu, fv, fw)
            if idx >= 0:
                d2[idx, k] += coef * s
    return d2, tetrahedra


def gradient(network: Network, potentials: dict[Any, float]) -> dict[tuple[Any, Any], float]:
    """Compute exact potential differences along directed edges."""
    return {(u, v): potentials.get(v, 0.0) - potentials.get(u, 0.0) for u, v in network.edges}


def _oriented_lookup(edge_values: dict[tuple[Any, Any], float], u: Any, v: Any) -> float:
    if (u, v) in edge_values:
        return edge_values[(u, v)]
    if (v, u) in edge_values:
        return -edge_values[(v, u)]
    return 0.0


def curl(
    network: Network, edge_values: dict[tuple[Any, Any], float]
) -> dict[tuple[Any, Any, Any], float]:
    """Compute 2-cell boundary sums around faces (d1 applied to 1-cochains)."""
    faces = network.faces or ()
    result: dict[tuple[Any, Any, Any], float] = {}
    for u, v, w in faces:
        result[(u, v, w)] = (
            _oriented_lookup(edge_values, u, v)
            + _oriented_lookup(edge_values, v, w)
            + _oriented_lookup(edge_values, w, u)
        )
    return result


def _oriented_face_lookup(
    face_values: dict[tuple[Any, Any, Any], float], u: Any, v: Any, w: Any
) -> float:
    for f in [(u, v, w), (v, w, u), (w, u, v)]:
        if f in face_values:
            return face_values[f]
    for f in [(u, w, v), (w, v, u), (v, u, w)]:
        if f in face_values:
            return -face_values[f]
    return 0.0


def tetrahedral_boundary_sum(
    tetrahedra: list[tuple[Any, Any, Any, Any]],
    face_values: dict[tuple[Any, Any, Any], float],
) -> dict[tuple[Any, Any, Any, Any], float]:
    """Compute 3-cell boundary sums over tetrahedra (d2 applied to 2-cochains)."""
    result: dict[tuple[Any, Any, Any, Any], float] = {}
    for u, v, w, x in tetrahedra:
        result[(u, v, w, x)] = (
            _oriented_face_lookup(face_values, v, w, x)
            - _oriented_face_lookup(face_values, u, w, x)
            + _oriented_face_lookup(face_values, u, v, x)
            - _oriented_face_lookup(face_values, u, v, w)
        )
    return result


def _oriented_perm_lookup(values: dict[Any, float], base: tuple[Any, ...]) -> float:
    k = len(base)
    for p in itertools.permutations(base):
        if p in values:
            inversions = sum(1 for i in range(k) for j in range(i + 1, k) if p[i] > p[j])
            sign = 1.0 if inversions % 2 == 0 else -1.0
            return sign * values[p]
    return 0.0


def four_simplex_boundary_sum(
    four_simplices: list[tuple[Any, Any, Any, Any, Any]],
    tet_values: dict[tuple[Any, Any, Any, Any], float],
) -> dict[tuple[Any, Any, Any, Any, Any], float]:
    """Compute 4-cell boundary sums over 4-simplices (d3 applied to 3-cochains)."""
    result: dict[tuple[Any, Any, Any, Any, Any], float] = {}
    for u, v, w, x, y in four_simplices:
        result[(u, v, w, x, y)] = (
            _oriented_perm_lookup(tet_values, (v, w, x, y))
            - _oriented_perm_lookup(tet_values, (u, w, x, y))
            + _oriented_perm_lookup(tet_values, (u, v, x, y))
            - _oriented_perm_lookup(tet_values, (u, v, w, y))
            + _oriented_perm_lookup(tet_values, (u, v, w, x))
        )
    return result


def five_simplex_boundary_sum(
    five_simplices: list[tuple[Any, Any, Any, Any, Any, Any]],
    four_simp_values: dict[tuple[Any, Any, Any, Any, Any], float],
) -> dict[tuple[Any, Any, Any, Any, Any, Any], float]:
    """Compute 5-cell boundary sums over 5-simplices (d4 applied to 4-cochains)."""
    result: dict[tuple[Any, Any, Any, Any, Any, Any], float] = {}
    for u, v, w, x, y, z in five_simplices:
        result[(u, v, w, x, y, z)] = (
            _oriented_perm_lookup(four_simp_values, (v, w, x, y, z))
            - _oriented_perm_lookup(four_simp_values, (u, w, x, y, z))
            + _oriented_perm_lookup(four_simp_values, (u, v, x, y, z))
            - _oriented_perm_lookup(four_simp_values, (u, v, w, y, z))
            + _oriented_perm_lookup(four_simp_values, (u, v, w, x, z))
            - _oriented_perm_lookup(four_simp_values, (u, v, w, x, y))
        )
    return result


def six_simplex_boundary_sum(
    six_simplices: list[tuple[Any, Any, Any, Any, Any, Any, Any]],
    five_simp_values: dict[tuple[Any, Any, Any, Any, Any, Any], float],
) -> dict[tuple[Any, Any, Any, Any, Any, Any, Any], float]:
    """Compute 6-cell boundary sums over 6-simplices (d5 applied to 5-cochains)."""
    result: dict[tuple[Any, Any, Any, Any, Any, Any, Any], float] = {}
    for verts in six_simplices:
        s = 0.0
        for j in range(7):
            sub_verts = verts[:j] + verts[j + 1 :]
            val = _oriented_perm_lookup(five_simp_values, sub_verts)
            s += (1.0 if j % 2 == 0 else -1.0) * val
        result[verts] = s
    return result


__all__ = [
    "Network",
    "build_face_boundary",
    "build_incidence",
    "build_tetrahedron_boundary",
    "curl",
    "detect_tetrahedra",
    "five_simplex_boundary_sum",
    "four_simplex_boundary_sum",
    "gradient",
    "six_simplex_boundary_sum",
    "tetrahedral_boundary_sum",
]
