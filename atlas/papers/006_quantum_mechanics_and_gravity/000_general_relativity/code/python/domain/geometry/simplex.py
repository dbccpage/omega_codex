"""Simplex geometric primitives and Cayley-Menger calculations for Regge calculus.

AuthorityEffect: None.
"""

from __future__ import annotations

import math
from dataclasses import dataclass
from typing import Any, Dict, List, Optional, Sequence, Tuple

import numpy as np


@dataclass(frozen=True)
class Simplex:
    """A k-simplex represented by an ordered tuple of vertex identifiers."""

    dimension: int
    vertices: Tuple[Any, ...]

    def __post_init__(self) -> None:
        if len(self.vertices) != self.dimension + 1:
            raise ValueError(
                f"Simplex of dimension {self.dimension} must have {self.dimension + 1} vertices, "
                f"got {len(self.vertices)}"
            )

    def __eq__(self, other: object) -> bool:
        if type(self) is not type(other) or not isinstance(other, Simplex):
            return False
        return (self.dimension, self.vertices) == (other.dimension, other.vertices)

    @property
    def faces(self) -> List[Simplex]:
        """Return all (k-1)-faces with alternating orientation."""
        if self.dimension == 0:
            return []
        sub_faces = []
        for i in range(len(self.vertices)):
            face_verts = self.vertices[:i] + self.vertices[i + 1 :]
            sub_faces.append(Simplex(dimension=self.dimension - 1, vertices=face_verts))
        return sub_faces


def cayley_menger_volume_sq(squared_distances: np.ndarray) -> float:
    """Compute squared volume of a d-simplex via the Cayley-Menger determinant."""
    raw_arr = np.asarray(squared_distances)
    if np.issubdtype(raw_arr.dtype, np.bool_) or (
        raw_arr.dtype == object and any(isinstance(v, (bool, np.bool_)) for v in raw_arr.flat)
    ):
        raise ValueError("squared_distances must have numeric dtype, not bool")
    sq_arr = np.asarray(raw_arr, dtype=float)
    if sq_arr.ndim != 2 or sq_arr.shape[0] != sq_arr.shape[1] or sq_arr.shape[0] < 1:
        raise ValueError(
            f"squared_distances must be a non-empty 2D square matrix, got shape {sq_arr.shape}"
        )
    if not np.all(np.isfinite(sq_arr)):
        raise ValueError("squared_distances must contain finite entries")
    n = sq_arr.shape[0]
    dim = n - 1
    if dim < 1:
        return 0.0

    cm = np.zeros((n + 1, n + 1), dtype=float)
    cm[0, 1:] = 1.0
    cm[1:, 0] = 1.0
    cm[1:, 1:] = sq_arr

    det = np.linalg.det(cm)
    coeff = ((-1) ** (dim + 1)) / ((2.0 ** dim) * (math.factorial(dim) ** 2))
    val = float(coeff * det)
    if not math.isfinite(val):
        raise ValueError("Cayley-Menger determinant produced non-finite value")
    if val < -1e-12:
        raise ValueError(
            f"Invalid simplex geometry: Cayley-Menger squared volume is negative "
            f"({val:.6e}), violating metric embedding constraints."
        )
    return max(0.0, val)


def simplex_volume(squared_distances: np.ndarray) -> float:
    """Compute volume of a d-simplex from edge squared lengths."""
    return math.sqrt(cayley_menger_volume_sq(squared_distances))


def regular_simplex_dihedral_angle(dimension: int) -> float:
    """Dihedral angle arccos(1 / d) of a regular d-simplex at a codimension-2 hinge."""
    if dimension < 1:
        raise ValueError("Dimension must be >= 1")
    return math.acos(1.0 / float(dimension))


def _sq_len(s: Dict[Tuple[int, int], float], i: int, j: int) -> float:
    key = (min(i, j), max(i, j))
    if key not in s:
        raise KeyError(f"Missing edge {key} in squared length dictionary")
    return s[key]


def _face_area_sq(s: Dict[Tuple[int, int], float], a: int, b: int, c: int) -> float:
    d_mat = np.array(
        [
            [0.0, _sq_len(s, a, b), _sq_len(s, a, c)],
            [_sq_len(s, a, b), 0.0, _sq_len(s, b, c)],
            [_sq_len(s, a, c), _sq_len(s, b, c), 0.0],
        ]
    )
    return cayley_menger_volume_sq(d_mat)


def _tetrahedron_squared_matrix(s: Dict[Tuple[int, int], float]) -> np.ndarray:
    full_mat = np.zeros((4, 4), dtype=float)
    for i in range(4):
        for j in range(4):
            if i != j:
                full_mat[i, j] = _sq_len(s, i, j)
    cayley_menger_volume_sq(full_mat)
    return full_mat


def _dihedral_from_coords(
    coords: np.ndarray, u: int, v: int, w1: int, w2: int
) -> float:
    p0, p1 = coords[u], coords[v]
    edge = p1 - p0
    edge_len = np.linalg.norm(edge)
    if edge_len < 1e-12:
        return 0.0
    e_hat = edge / edge_len
    n1 = np.cross(edge, coords[w1] - p0)
    n1_proj = n1 - np.dot(n1, e_hat) * e_hat
    n2 = np.cross(edge, coords[w2] - p0)
    n2_proj = n2 - np.dot(n2, e_hat) * e_hat
    n1_norm = np.linalg.norm(n1_proj)
    n2_norm = np.linalg.norm(n2_proj)
    if n1_norm < 1e-12 or n2_norm < 1e-12:
        return 0.0
    cos_theta = np.clip(np.dot(n1_proj, n2_proj) / (n1_norm * n2_norm), -1.0, 1.0)
    return float(math.acos(cos_theta))


def _normalize_tetrahedron_sq_lengths(
    s: Dict[Tuple[int, int], float],
) -> tuple[float, Dict[Tuple[int, int], float]]:
    if not s:
        raise ValueError("Squared edge lengths must be non-empty, finite, and non-negative")
    vals: list[float] = []
    for val in s.values():
        if isinstance(val, (bool, np.bool_)) or (
            isinstance(val, np.ndarray) and np.issubdtype(val.dtype, np.bool_)
        ):
            raise ValueError("Squared edge lengths must be finite real numbers, not bool")
        vals.append(float(val))
    if any(not math.isfinite(val) or val < 0.0 for val in vals):
        raise ValueError("Squared edge lengths must be non-empty, finite, and non-negative")
    max_s = max(vals)
    if max_s <= 0.0:
        return 0.0, {}
    return max_s, {k: float(val) / max_s for k, val in s.items()}


def tetrahedron_dihedral_angle(
    s: Dict[Tuple[int, int], float],
    hinge_edge: Tuple[int, int],
) -> float:
    """Compute dihedral angle along hinge_edge in a tetrahedron using squared edge lengths."""
    u, v = hinge_edge
    remaining = [i for i in range(4) if i not in (u, v)]
    if len(remaining) != 2:
        raise ValueError(
            f"Hinge edge {hinge_edge} must leave exactly 2 vertices in tetrahedron"
        )
    max_s, s_norm = _normalize_tetrahedron_sq_lengths(s)
    if max_s == 0.0:
        return 0.0
    w1, w2 = remaining

    try:
        a1_sq = _face_area_sq(s_norm, u, v, w1)
        a2_sq = _face_area_sq(s_norm, u, v, w2)
    except ValueError as err:
        raise ValueError(
            "Cannot compute tetrahedron dihedral angle: geometry is degenerate, "
            f"unrealizable in R^3, or violates metric embedding constraints ({err})."
        ) from err

    if a1_sq <= 1e-15 or a2_sq <= 1e-15:
        return 0.0

    try:
        full_mat = _tetrahedron_squared_matrix(s_norm)
    except ValueError as err:
        raise ValueError(
            "Cannot compute tetrahedron dihedral angle: geometry is degenerate, "
            f"unrealizable in R^3, or violates metric embedding constraints ({err})."
        ) from err

    coords = reconstruct_simplex_coordinates(full_mat, dim=3)
    if coords is not None:
        return _dihedral_from_coords(coords, u, v, w1, w2)

    edge_vals = list(s_norm.values())
    if (
        len(edge_vals) == 6
        and np.allclose(edge_vals, edge_vals[0], atol=1e-12)
        and edge_vals[0] > 0
    ):
        return regular_simplex_dihedral_angle(3)

    raise ValueError(
        "Cannot compute tetrahedron dihedral angle: geometry is degenerate, "
        "unrealizable in R^3, or violates metric embedding constraints."
    )


def _assemble_normalized_gram(
    vertices: Sequence[int],
    edge_lengths: Dict[Tuple[int, int], float],
    dim: int,
    max_len: float,
) -> np.ndarray:
    v0 = vertices[0]
    other_verts = list(vertices[1:])
    gram = np.zeros((dim, dim), dtype=float)
    for i in range(dim):
        vi = other_verts[i]
        e0i = (min(v0, vi), max(v0, vi))
        if e0i not in edge_lengths:
            raise KeyError(f"Missing edge lengths for vertex {v0}")
        s0i = (float(edge_lengths[e0i]) / max_len) ** 2
        for j in range(dim):
            vj = other_verts[j]
            e0j = (min(v0, vj), max(v0, vj))
            eij = (min(vi, vj), max(vi, vj))
            if e0j not in edge_lengths:
                raise KeyError(f"Missing edge lengths for vertex {v0}")
            if vi != vj and eij not in edge_lengths:
                raise KeyError(f"Missing edge length for ({vi}, {vj})")
            s0j = (float(edge_lengths[e0j]) / max_len) ** 2
            sij = 0.0 if vi == vj else (float(edge_lengths[eij]) / max_len) ** 2
            gram[i, j] = 0.5 * (s0i + s0j - sij)
    return gram


def compute_simplex_dihedral_angles(
    vertices: Sequence[int],
    edge_lengths: Dict[Tuple[int, int], float],
    dim: int,
) -> Dict[Tuple[int, ...], float]:
    """Compute all dihedral angles at codimension-2 hinges via Gram matrix inversion."""
    n = dim + 1
    if len(vertices) != n:
        raise ValueError(
            f"Simplex of dimension {dim} must have {n} vertices, got {len(vertices)}"
        )

    for k, length in edge_lengths.items():
        if (
            isinstance(length, bool)
            or not isinstance(length, (int, float))
            or not math.isfinite(length)
            or length <= 0
        ):
            raise ValueError(
                f"Edge length for {k} must be positive and finite, got {length}"
            )

    max_len = max(float(length_val) for length_val in edge_lengths.values())
    if max_len <= 0 or not math.isfinite(max_len):
        raise ValueError("Simplex must have positive finite maximum edge length")

    gram = _assemble_normalized_gram(vertices, edge_lengths, dim, max_len)
    eigvals_g = np.linalg.eigvalsh(gram)
    if np.any(eigvals_g <= 1e-12):
        raise ValueError(
            "Simplex Gram matrix is singular or non-positive definite "
            f"(min eigenvalue {float(np.min(eigvals_g))}). Geometry is degenerate."
        )

    g_inv = np.linalg.inv(gram)
    normals_cov = np.zeros((n, n), dtype=float)
    normals_cov[1:, 1:] = g_inv
    for i in range(1, n):
        val = -float(np.sum(g_inv[i - 1, :]))
        normals_cov[0, i] = val
        normals_cov[i, 0] = val
    normals_cov[0, 0] = float(np.sum(g_inv))

    dihedrals: Dict[Tuple[int, ...], float] = {}
    for i in range(n):
        for j in range(i + 1, n):
            hinge = tuple(sorted([vertices[k] for k in range(n) if k != i and k != j]))
            denom = math.sqrt(normals_cov[i, i] * normals_cov[j, j])
            if denom < 1e-14:
                raise ValueError(
                    f"Degenerate simplex face normal for hinge {hinge} (denom {denom:.2e})."
                )
            cos_n = np.clip(normals_cov[i, j] / denom, -1.0, 1.0)
            dihedrals[hinge] = float(math.acos(-cos_n))

    return dihedrals


def four_simplex_dihedral_angle(
    regular: bool = True,
    vertices: Optional[Sequence[int]] = None,
    edge_lengths: Optional[Dict[Tuple[int, int], float]] = None,
    hinge: Optional[Tuple[int, int, int]] = None,
) -> float:
    """Dihedral angle at a triangular hinge in a 4-simplex."""
    if regular:
        return regular_simplex_dihedral_angle(4)
    if edge_lengths is None:
        raise NotImplementedError(
            "General irregular 4-simplex dihedral requires edge_lengths for Gram matrix inversion"
        )

    if vertices is None:
        vertices = tuple(range(5))
    dihedrals = compute_simplex_dihedral_angles(vertices, edge_lengths, dim=4)
    if hinge is not None:
        can_hinge = tuple(sorted(hinge))
        return dihedrals[can_hinge]
    return next(iter(dihedrals.values()))


def compute_hinge_deficit_angle(
    dihedral_angles: Sequence[float],
    hinge_is_boundary: bool = False,
) -> float:
    """Compute Regge curvature deficit angle at a codimension-2 hinge."""
    total_angle = sum(dihedral_angles)
    expected_full = math.pi if hinge_is_boundary else 2.0 * math.pi
    return float(expected_full - total_angle)


def reconstruct_simplex_coordinates(
    squared_distances: np.ndarray,
    dim: int,
) -> Optional[np.ndarray]:
    """Reconstruct vertex coordinates in R^dim from squared distances via MDS."""
    n = squared_distances.shape[0]
    if n != dim + 1:
        return None
    if not np.all(np.isfinite(squared_distances)):
        return None

    max_s = float(np.max(squared_distances))
    if max_s <= 1e-15:
        return np.zeros((n, dim), dtype=float)

    s_norm = squared_distances / max_s
    centering = np.eye(n) - np.ones((n, n)) / n
    gram = -0.5 * centering @ s_norm @ centering

    eigvals, eigvecs = np.linalg.eigh(gram)
    idx = np.argsort(eigvals)[::-1]
    eigvals = eigvals[idx]
    eigvecs = eigvecs[:, idx]

    if np.any(eigvals < -1e-10):
        return None

    pos_eigs = np.maximum(0.0, eigvals[:dim])
    coords = eigvecs[:, :dim] * np.sqrt(pos_eigs * max_s)

    diffs = coords[:, np.newaxis, :] - coords[np.newaxis, :, :]
    recon_sq_dist = np.sum(diffs ** 2, axis=-1)
    max_rel_err = float(np.max(np.abs(recon_sq_dist - squared_distances))) / max_s
    if max_rel_err > 1e-5:
        return None

    return np.asarray(coords, dtype=float)


__all__ = [
    "Simplex",
    "cayley_menger_volume_sq",
    "compute_hinge_deficit_angle",
    "compute_simplex_dihedral_angles",
    "four_simplex_dihedral_angle",
    "reconstruct_simplex_coordinates",
    "regular_simplex_dihedral_angle",
    "simplex_volume",
    "tetrahedron_dihedral_angle",
]
