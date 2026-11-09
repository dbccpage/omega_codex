"""Degree-generic combinatorial simplicial complexes, boundary operators, and Laplacians.

AuthorityEffect: None; not PROVED; exact rational mechanization.
"""

from __future__ import annotations

from dataclasses import dataclass
from fractions import Fraction
from typing import Dict, List, Sequence, Tuple

from po.core import RationalMatrix, require_int


Simplex = Tuple[int, ...]


@dataclass(frozen=True)
class SimplicialComplex:
    """Finite abstract simplicial complex with exact rational boundary operators."""

    simplices: Tuple[Simplex, ...]

    def __post_init__(self) -> None:
        # Validate that all simplices are sorted and non-empty
        for s in self.simplices:
            if len(s) == 0:
                raise ValueError("Empty simplex is invalid")
            for v in s:
                require_int(v, "vertex_id")
            if sorted(s) != list(s) or len(set(s)) != len(s):
                raise ValueError(f"Simplex {s} must be strictly sorted without duplicate vertices")

        # Validate downward closure: every face of a simplex must belong to the complex
        s_set = set(self.simplices)
        for s in self.simplices:
            if len(s) > 1:
                for i in range(len(s)):
                    face = s[:i] + s[i + 1 :]
                    if face not in s_set:
                        raise ValueError(f"Face {face} of simplex {s} missing from complex (downward closure violation)")

    @property
    def max_dim(self) -> int:
        if not self.simplices:
            return -1
        return max(len(s) - 1 for s in self.simplices)

    def simplices_of_dim(self, k: int) -> Tuple[Simplex, ...]:
        require_int(k, "dimension")
        return tuple(s for s in self.simplices if len(s) == k + 1)

    def boundary_matrix(self, k: int) -> RationalMatrix:
        """Construct exact boundary matrix ∂_k : C_k -> C_{k-1}."""
        require_int(k, "dimension")
        if k <= 0:
            return RationalMatrix.zeros(0, len(self.simplices_of_dim(0)))

        c_k = self.simplices_of_dim(k)
        c_k_minus_1 = self.simplices_of_dim(k - 1)
        if not c_k or not c_k_minus_1:
            return RationalMatrix.zeros(len(c_k_minus_1), len(c_k))

        idx_map = {s: i for i, s in enumerate(c_k_minus_1)}
        grid = [[Fraction(0) for _ in range(len(c_k))] for _ in range(len(c_k_minus_1))]

        for j, s in enumerate(c_k):
            for i in range(len(s)):
                face = s[:i] + s[i + 1 :]
                sign = Fraction(-1 if i % 2 == 1 else 1)
                row_idx = idx_map[face]
                grid[row_idx][j] = sign

        return RationalMatrix.from_rows(grid)

    def coboundary_matrix(self, k: int) -> RationalMatrix:
        """Construct exact coboundary matrix d_k : C^k -> C^{k+1} as (∂_{k+1})^T."""
        require_int(k, "dimension")
        return self.boundary_matrix(k + 1).transpose()

    def check_nilpotence(self, k: int) -> bool:
        """Verify ∂_{k-1} ∘ ∂_k == 0 and d_k ∘ d_{k-1} == 0."""
        require_int(k, "dimension")
        if k <= 1:
            return True
        b_k = self.boundary_matrix(k)
        b_k_prev = self.boundary_matrix(k - 1)
        prod = b_k_prev.matmul(b_k)
        return all(prod[r, c] == 0 for r in range(prod.rows) for c in range(prod.cols))

    def laplacian(self, k: int) -> RationalMatrix:
        """Construct exact combinatorial k-Laplacian Δ_k = ∂_k^T ∂_k + ∂_{k+1} ∂_{k+1}^T."""
        require_int(k, "dimension")
        c_k_dim = len(self.simplices_of_dim(k))
        if c_k_dim == 0:
            return RationalMatrix.zeros(0, 0)

        # Term 1: ∂_k^T ∂_k
        if k > 0:
            b_k = self.boundary_matrix(k)
            term1 = b_k.transpose().matmul(b_k)
        else:
            term1 = RationalMatrix.zeros(c_k_dim, c_k_dim)

        # Term 2: ∂_{k+1} ∂_{k+1}^T
        b_next = self.boundary_matrix(k + 1)
        if b_next.cols > 0:
            term2 = b_next.matmul(b_next.transpose())
        else:
            term2 = RationalMatrix.zeros(c_k_dim, c_k_dim)

        res = [
            [term1[r, c] + term2[r, c] for c in range(c_k_dim)]
            for r in range(c_k_dim)
        ]
        return RationalMatrix.from_rows(res)

    @classmethod
    def triangle(cls) -> SimplicialComplex:
        """Oriented 2-simplex (triangle) with all faces: 3 vertices, 3 edges, 1 face."""
        return cls(
            simplices=(
                (0,),
                (1,),
                (2,),
                (0, 1),
                (0, 2),
                (1, 2),
                (0, 1, 2),
            )
        )

    @classmethod
    def unfilled_triangle(cls) -> SimplicialComplex:
        """Boundary of 2-simplex: 3 vertices, 3 edges, 0 faces."""
        return cls(
            simplices=(
                (0,),
                (1,),
                (2,),
                (0, 1),
                (0, 2),
                (1, 2),
            )
        )

    @classmethod
    def cycle(cls, n: int) -> SimplicialComplex:
        """Cycle C_n with n vertices and n edges."""
        require_int(n, "cycle_size")
        if n < 3:
            raise ValueError("Cycle must have at least 3 vertices")
        verts = [(i,) for i in range(n)]
        edges = [tuple(sorted((i, (i + 1) % n))) for i in range(n)]
        return cls(simplices=tuple(sorted(verts + edges)))

    @classmethod
    def tetrahedron(cls) -> SimplicialComplex:
        """3-simplex with 4 vertices, 6 edges, 4 faces, 1 3-cell."""
        simplices: list[Simplex] = []
        for i in range(4):
            simplices.append((i,))
        for i in range(4):
            for j in range(i + 1, 4):
                simplices.append((i, j))
        for i in range(4):
            for j in range(i + 1, 4):
                for k in range(j + 1, 4):
                    simplices.append((i, j, k))
        simplices.append((0, 1, 2, 3))
        return cls(simplices=tuple(sorted(simplices)))
