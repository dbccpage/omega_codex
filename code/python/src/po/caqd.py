"""Certified Adaptive Quantum Dynamics (CAQD), cluster merging, and defect bounds.

AuthorityEffect: None; not PROVED; exact rational mechanization.
"""

from __future__ import annotations

from dataclasses import dataclass
from fractions import Fraction
from typing import Dict, List, Sequence, Set, Tuple

from po.core import Accepted, Outcome, RefusalCode, Refused, require_fraction, require_int, require_vector


@dataclass(frozen=True)
class QuantumCluster:
    """Coherent cluster of lattice sites represented by sorted site indices."""

    sites: Tuple[int, ...]
    dim: int

    def __post_init__(self) -> None:
        for s in self.sites:
            require_int(s, "site_index")
        if len(set(self.sites)) != len(self.sites) or list(self.sites) != sorted(self.sites):
            raise ValueError(f"Cluster sites {self.sites} must be strictly sorted and unique")
        require_int(self.dim, "cluster_dim")
        if self.dim < 1:
            raise ValueError("Cluster dimension must be >= 1")


def trapezoidal_defect_bound(
    edge_rates: Sequence[Sequence[object]],  # edge_rates[step][edge] = ν_e(t_step)
    time_steps: Sequence[object],
    op_norm: object,
) -> Fraction:
    """Compute exact rational observable error bound B_O = 2 * ||O||_∞ * ∫ sum_e ν_e(t) dt."""
    norm = require_fraction(op_norm, "op_norm")
    if norm < 0:
        raise ValueError("Observable operator norm cannot be negative")

    times = [require_fraction(t, "time") for t in time_steps]
    if len(times) != len(edge_rates):
        raise ValueError("time_steps length must match edge_rates length")
    if len(times) < 2:
        return Fraction(0)

    for i in range(len(times) - 1):
        if times[i + 1] <= times[i]:
            raise ValueError(f"Non-monotone time steps: {times[i]} followed by {times[i+1]}")

    integral = Fraction(0)
    for i in range(len(times) - 1):
        dt = times[i + 1] - times[i]
        sum_e_curr = sum(require_vector(edge_rates[i], f"rate[{i}]"))
        sum_e_next = sum(require_vector(edge_rates[i + 1], f"rate[{i+1}]"))
        # Trapezoidal rule: (f(t_i) + f(t_{i+1})) / 2 * dt
        integral += (sum_e_curr + sum_e_next) * dt / Fraction(2)

    return Fraction(2) * norm * integral


def adapt_cluster_partition(
    current_clusters: Sequence[QuantumCluster],
    edge_defects: Dict[Tuple[int, int], object],
    threshold: object,
) -> Tuple[QuantumCluster, ...]:
    """Merge clusters across edges whose defect rate exceeds the target threshold."""
    thresh = require_fraction(threshold, "threshold")
    edges_to_merge: list[tuple[int, int]] = []
    for (u, v), defect in edge_defects.items():
        qdef = require_fraction(defect, f"defect({u},{v})")
        if qdef > thresh:
            edges_to_merge.append((min(u, v), max(u, v)))

    # Connected components over merged clusters
    site_to_cluster: dict[int, int] = {}
    for c_idx, cluster in enumerate(current_clusters):
        for s in cluster.sites:
            site_to_cluster[s] = c_idx

    parent = list(range(len(current_clusters)))

    def find(i: int) -> int:
        if parent[i] == i:
            return i
        parent[i] = find(parent[i])
        return parent[i]

    def union(i: int, j: int) -> None:
        root_i = find(i)
        root_j = find(j)
        if root_i != root_j:
            parent[root_j] = root_i

    for u, v in edges_to_merge:
        if u in site_to_cluster and v in site_to_cluster:
            union(site_to_cluster[u], site_to_cluster[v])

    groups: dict[int, list[int]] = {}
    for c_idx in range(len(current_clusters)):
        root = find(c_idx)
        groups.setdefault(root, []).append(c_idx)

    merged: list[QuantumCluster] = []
    for root, cluster_indices in sorted(groups.items()):
        all_sites: list[int] = []
        tot_dim = 1
        for idx in sorted(cluster_indices):
            all_sites.extend(current_clusters[idx].sites)
            tot_dim *= current_clusters[idx].dim
        merged.append(QuantumCluster(sites=tuple(sorted(set(all_sites))), dim=tot_dim))

    return tuple(merged)
