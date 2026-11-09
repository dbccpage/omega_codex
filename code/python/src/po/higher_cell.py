"""Higher-cell cochain projection and retraction dynamics.

AuthorityEffect: None; not PROVED; exact rational mechanization.
"""

from __future__ import annotations

from dataclasses import dataclass
from fractions import Fraction
from typing import Dict, Optional, Sequence, Tuple

from po.core import RationalMatrix, require_int, require_vector


@dataclass(frozen=True)
class HigherCellOperatorSpace:
    """Discrete finite operator space on a k-simplex with 1-local marginals and 2-local couplings."""

    k: int
    site_dims: Tuple[int, ...]  # dimension d_j of each site j < k
    pair_dims: Optional[Dict[Tuple[int, int], int]] = None  # optional custom coupling dims d_{j, l}

    def __post_init__(self) -> None:
        require_int(self.k, "simplex_size")
        if self.k < 1:
            raise ValueError("Simplex must have at least 1 site")
        if len(self.site_dims) != self.k:
            raise ValueError(f"Site dimensions count {len(self.site_dims)} != k ({self.k})")
        for d in self.site_dims:
            require_int(d, "site_dimension")
            if d < 1:
                raise ValueError("Site dimension must be >= 1")

        # Validate pair dimensions if provided
        if self.pair_dims is not None:
            for (i, j), d in self.pair_dims.items():
                require_int(i, "site_i")
                require_int(j, "site_j")
                if not (0 <= i < j < self.k):
                    raise ValueError(f"Invalid pair indices ({i}, {j}) for k={self.k}")
                require_int(d, "pair_dimension")
                if d < 1:
                    raise ValueError("Pair dimension must be >= 1")

    @property
    def tangent_dim(self) -> int:
        """Dimension of 1-local tangent perturbation space sum_j d_j."""
        return sum(self.site_dims)

    @property
    def normal_dim(self) -> int:
        """Dimension of 2-local correlation coupling normal space sum_{j < l} d_{j, l}."""
        if self.k < 2:
            return 0
        if self.pair_dims is not None:
            return sum(self.pair_dims.values())
        return sum(
            self.site_dims[i] * self.site_dims[j]
            for i in range(self.k)
            for j in range(i + 1, self.k)
        )

    @property
    def total_dim(self) -> int:
        """Total ambient operator space dimension: tangent_dim + normal_dim."""
        return self.tangent_dim + self.normal_dim

    def site_offset(self, site: int) -> int:
        """Start index of site j in the 1-local tangent block."""
        require_int(site, "site_index")
        if site < 0 or site >= self.k:
            raise ValueError(f"Site {site} out of bounds [0, {self.k})")
        return sum(self.site_dims[:site])

    def pair_offset(self, site_i: int, site_j: int) -> int:
        """Start index of pair (site_i, site_j) in the 2-local normal block."""
        require_int(site_i, "site_i")
        require_int(site_j, "site_j")
        if not (0 <= site_i < site_j < self.k):
            raise ValueError(f"Pair ({site_i}, {site_j}) out of bounds [0, {self.k})")

        offset = 0
        for i in range(self.k):
            for j in range(i + 1, self.k):
                if (i, j) == (site_i, site_j):
                    return offset
                if self.pair_dims is not None:
                    offset += self.pair_dims.get((i, j), 0)
                else:
                    offset += self.site_dims[i] * self.site_dims[j]
        raise ValueError(f"Pair ({site_i}, {site_j}) not found")

    def pair_dim(self, site_i: int, site_j: int) -> int:
        """Dimension of pair (site_i, site_j) coupling sector."""
        if not (0 <= site_i < site_j < self.k):
            raise ValueError(f"Pair ({site_i}, {site_j}) out of bounds [0, {self.k})")
        if self.pair_dims is not None:
            return self.pair_dims.get((site_i, site_j), 0)
        return self.site_dims[site_i] * self.site_dims[site_j]

    def tangent_projector(self) -> RationalMatrix:
        """Construct exact rational tangent projector P_sigma = I_{tangent} + 0_{normal}."""
        tot = self.total_dim
        t_dim = self.tangent_dim
        grid = [
            [
                Fraction(1) if r == c and r < t_dim else Fraction(0)
                for c in range(tot)
            ]
            for r in range(tot)
        ]
        return RationalMatrix.from_rows(grid)

    def normal_projector(self) -> RationalMatrix:
        """Construct exact rational complementary normal projector Q_sigma = 0_{tangent} + I_{normal}."""
        tot = self.total_dim
        t_dim = self.tangent_dim
        grid = [
            [
                Fraction(1) if r == c and r >= t_dim else Fraction(0)
                for c in range(tot)
            ]
            for r in range(tot)
        ]
        return RationalMatrix.from_rows(grid)

    def project_tangent(self, vec: Sequence[object]) -> tuple[Fraction, ...]:
        """Apply tangent projection P_sigma(vec)."""
        qvec = require_vector(vec)
        if len(qvec) != self.total_dim:
            raise ValueError(f"Vector length {len(qvec)} != total space dimension {self.total_dim}")
        t_dim = self.tangent_dim
        return tuple(qvec[i] if i < t_dim else Fraction(0) for i in range(self.total_dim))

    def project_normal(self, vec: Sequence[object]) -> tuple[Fraction, ...]:
        """Apply normal projection Q_sigma(vec) = vec - P_sigma(vec)."""
        qvec = require_vector(vec)
        if len(qvec) != self.total_dim:
            raise ValueError(f"Vector length {len(qvec)} != total space dimension {self.total_dim}")
        t_dim = self.tangent_dim
        return tuple(Fraction(0) if i < t_dim else qvec[i] for i in range(self.total_dim))

    def embed_1_local(self, site: int, site_vec: Sequence[object]) -> tuple[Fraction, ...]:
        """Embed single-site variation u in E_j into ambient space iota_j(u) in E."""
        svec = require_vector(site_vec)
        if len(svec) != self.site_dims[site]:
            raise ValueError(f"Site vector length {len(svec)} != site {site} dimension {self.site_dims[site]}")
        start = self.site_offset(site)
        end = start + self.site_dims[site]
        res = [Fraction(0)] * self.total_dim
        res[start:end] = svec
        return tuple(res)

    def embed_2_local(self, site_i: int, site_j: int, pair_vec: Sequence[object]) -> tuple[Fraction, ...]:
        """Embed 2-local correlation variation w in E_{i, j} into ambient space iota_{i, j}(w) in E."""
        pvec = require_vector(pair_vec)
        p_dim = self.pair_dim(site_i, site_j)
        if len(pvec) != p_dim:
            raise ValueError(f"Pair vector length {len(pvec)} != pair ({site_i}, {site_j}) dimension {p_dim}")
        start = self.tangent_dim + self.pair_offset(site_i, site_j)
        end = start + p_dim
        res = [Fraction(0)] * self.total_dim
        res[start:end] = pvec
        return tuple(res)

    def partial_trace(self, site: int, vec: Sequence[object]) -> tuple[Fraction, ...]:
        """Evaluate single-site marginal trace tau_j(Z) in E_j."""
        qvec = require_vector(vec)
        if len(qvec) != self.total_dim:
            raise ValueError(f"Vector length {len(qvec)} != total space dimension {self.total_dim}")
        start = self.site_offset(site)
        end = start + self.site_dims[site]
        return tuple(qvec[start:end])

    def is_1_local_annihilated(self, site: int, site_vec: Sequence[object]) -> bool:
        """Verify that any 1-local variation at site j < k is strictly annihilated by Q_sigma."""
        ambient_v = self.embed_1_local(site, site_vec)
        normal_v = self.project_normal(ambient_v)
        return all(x == 0 for x in normal_v)

    def is_2_local_detected(self, site_i: int, site_j: int, pair_vec: Sequence[object]) -> bool:
        """Verify that a 2-local correlation coupling between site_i and site_j is detected by Q_sigma."""
        ambient_v = self.embed_2_local(site_i, site_j, pair_vec)
        normal_v = self.project_normal(ambient_v)
        return any(x != 0 for x in normal_v) and normal_v == ambient_v
