"""
--- yaml
title: twisted_cohomology
file_name: twisted_cohomology.py
file_location: anomalon_kernel/application/engines/hardened_lambdas/category/
status: Experimental
invariance_level: Tier 8 (Meta-8)
logic_system: Twisted Cohomology (Z2 Local Systems)
substrate: Python
references:
  - "The Fermion Sign Problem as a Cohomological Obstruction"
  - "Z2-Graded Sheaf Cohomology"
  - "Troyer & Wiese 2005 (NP-hardness)"
---

TWISTED COHOMOLOGY: THE SIGN PROBLEM AS TOPOLOGICAL OBSTRUCTION
================================================================

The fermion sign problem arises because the partition function
Z = sum_C sign(C) |w(C)| involves near-cancellation of + and - terms.

This module reformulates the sign problem as a cohomological obstruction:
- The sign function defines a Z2 local system on configuration space
- The sign problem is TRIVIAL iff H^1(config_space, Z2_sign) = 0
- Non-trivial H^1 = topological obstruction to sign-free reformulation

This extends the existing ObstructionClass from cohomology.py to handle
the specific case of fermionic sign obstructions.
"""

from __future__ import annotations

import math
from dataclasses import dataclass, field
from enum import Enum
from typing import Sequence

from anomalon_kernel.application.engines.hardened_lambdas.category.cohomology import ObstructionClass

__all__ = [
    "Parity",
    "Z2LocalSystem",
    "TwistedCoboundary",
    "SignObstruction",
    "TractabilityClass",
    "classify_sign_problem",
]


# ---------------------------------------------------------------------------
# 1. Z2 Parity (Python mirror of Rust Parity)
# ---------------------------------------------------------------------------

class Parity(Enum):
    """Z2 grading: Even (bosonic) or Odd (fermionic)."""
    EVEN = 0
    ODD = 1

    def __mul__(self, other: Parity) -> Parity:
        """Z2 addition (XOR): Even*Even=Even, Odd*Odd=Even, mixed=Odd."""
        return Parity((self.value + other.value) % 2)

    def sign(self) -> int:
        """(-1)^p: Even -> +1, Odd -> -1."""
        return 1 if self == Parity.EVEN else -1


# ---------------------------------------------------------------------------
# 2. Z2 Local System on Configuration Space
# ---------------------------------------------------------------------------

@dataclass(frozen=True, slots=True)
class Z2LocalSystem:
    """
    A Z2 local system on a simplicial complex (configuration space).

    Encodes the sign function as a 1-cochain:
    - vertices = configurations
    - edges = elementary transitions (single fermion hop)
    - sign_on_edge[i] = sign change from transition i
    """
    num_vertices: int
    edges: tuple[tuple[int, int], ...]
    edge_signs: tuple[Parity, ...]

    def __post_init__(self) -> None:
        if len(self.edges) != len(self.edge_signs):
            raise ValueError(
                f"edges ({len(self.edges)}) and edge_signs ({len(self.edge_signs)}) "
                f"must have equal length"
            )

    @property
    def num_edges(self) -> int:
        return len(self.edges)

    def holonomy_around_loop(self, loop: Sequence[int]) -> Parity:
        """
        Compute the holonomy (accumulated sign) around a closed loop.

        A loop is a sequence of vertex indices [v0, v1, ..., vn, v0].
        The holonomy is the product of signs along each edge.

        Non-trivial holonomy (Odd) = topological obstruction to
        trivializing the local system = sign problem is hard.
        """
        accumulated = Parity.EVEN
        edge_map = {e: s for e, s in zip(self.edges, self.edge_signs)}

        for i in range(len(loop) - 1):
            edge = (loop[i], loop[i + 1])
            reverse_edge = (loop[i + 1], loop[i])

            if edge in edge_map:
                accumulated = accumulated * edge_map[edge]
            elif reverse_edge in edge_map:
                # Reversing an edge preserves the sign (Z2 is abelian)
                accumulated = accumulated * edge_map[reverse_edge]

        return accumulated


# ---------------------------------------------------------------------------
# 3. Twisted Coboundary Operator
# ---------------------------------------------------------------------------

@dataclass(frozen=True, slots=True)
class TwistedCoboundary:
    """
    The twisted coboundary operator delta_rho for a Z2 local system rho.

    For a 0-cochain f: C_0 -> Z2,
    (delta_rho f)(e) = f(target(e)) - f(source(e)) + rho(e)

    f is a twisted 0-cocycle iff delta_rho f = 0,
    i.e., the sign function can be absorbed into a gauge transformation.

    H^1(X, Z2_rho) = ker(delta_1) / im(delta_0_rho)
    """
    local_system: Z2LocalSystem

    def apply_to_0cochain(self, cochain: Sequence[Parity]) -> list[Parity]:
        """
        Apply twisted coboundary to a 0-cochain.

        Returns a 1-cochain (one value per edge).
        """
        ls = self.local_system
        result: list[Parity] = []

        for (src, tgt), sign in zip(ls.edges, ls.edge_signs):
            # delta_rho(f)(e) = f(tgt) * f(src) * rho(e)
            # In Z2 additive notation: XOR of all three
            val = cochain[tgt] * cochain[src] * sign
            result.append(val)

        return result

    def is_trivializable(self) -> bool:
        """
        Check if the local system is trivializable.

        The sign problem is trivializable iff there exists a 0-cochain f
        such that delta_rho(f) = 0, i.e., H^1 = 0.

        For small systems, we check all 2^n possible 0-cochains.
        For large systems, this reduces to checking if the holonomy
        around every independent cycle is trivial.
        """
        n = self.local_system.num_vertices

        # For small systems, brute force
        if n <= 20:
            return self._brute_force_trivialization(n)

        # For large systems, check cycle holonomies
        return self._check_cycle_holonomies()

    def _brute_force_trivialization(self, n: int) -> bool:
        """Try all 2^n gauge transformations."""
        for bits in range(1 << n):
            cochain = [
                Parity.ODD if (bits >> i) & 1 else Parity.EVEN
                for i in range(n)
            ]
            coboundary = self.apply_to_0cochain(cochain)
            if all(p == Parity.EVEN for p in coboundary):
                return True
        return False

    def _check_cycle_holonomies(self) -> bool:
        """
        Check holonomies around fundamental cycles.

        Uses BFS spanning tree to find independent cycles,
        then checks holonomy around each.
        """
        ls = self.local_system
        n = ls.num_vertices

        # Build adjacency with edge indices
        adj: dict[int, list[tuple[int, int]]] = {i: [] for i in range(n)}
        for idx, (u, v) in enumerate(ls.edges):
            adj[u].append((v, idx))
            adj[v].append((u, idx))

        # BFS spanning tree
        visited = [False] * n
        tree_edges: set[int] = set()
        queue = [0]
        visited[0] = True

        while queue:
            u = queue.pop(0)
            for v, edge_idx in adj[u]:
                if not visited[v]:
                    visited[v] = True
                    tree_edges.add(edge_idx)
                    queue.append(v)

        # Non-tree edges create fundamental cycles
        # Check holonomy for each
        for idx in range(ls.num_edges):
            if idx not in tree_edges:
                u, v = ls.edges[idx]
                # Find path from u to v in tree (BFS)
                loop = self._find_tree_path(u, v, tree_edges)
                if loop is not None:
                    loop.append(loop[0])  # close the loop
                    holonomy = ls.holonomy_around_loop(loop)
                    if holonomy == Parity.ODD:
                        return False

        return True

    def _find_tree_path(
        self, start: int, end: int, tree_edges: set[int]
    ) -> list[int] | None:
        """BFS path in spanning tree."""
        ls = self.local_system
        n = ls.num_vertices

        adj: dict[int, list[tuple[int, int]]] = {i: [] for i in range(n)}
        for idx in tree_edges:
            u, v = ls.edges[idx]
            adj[u].append((v, idx))
            adj[v].append((u, idx))

        visited = [False] * n
        parent: dict[int, int] = {}
        queue = [start]
        visited[start] = True

        while queue:
            u = queue.pop(0)
            if u == end:
                # Reconstruct path
                path = [end]
                current = end
                while current != start:
                    current = parent[current]
                    path.append(current)
                path.reverse()
                return path
            for v, _ in adj[u]:
                if not visited[v]:
                    visited[v] = True
                    parent[v] = u
                    queue.append(v)

        return None


# ---------------------------------------------------------------------------
# 4. Sign Obstruction (extends ObstructionClass)
# ---------------------------------------------------------------------------

class TractabilityClass(Enum):
    """Classification of sign problem tractability."""
    SIGN_FREE = "sign_free"
    """H^1 = 0: Sign can be gauged away. Polynomial-time."""
    MILDLY_SIGNED = "mildly_signed"
    """Small H^1: Reweighting may work. Quasi-polynomial."""
    TOPOLOGICALLY_OBSTRUCTED = "topologically_obstructed"
    """Non-trivial H^1 from cycles. Requires topological methods."""
    NP_HARD = "np_hard"
    """Dense obstructions. No known efficient algorithm."""


@dataclass(frozen=True, slots=True)
class SignObstruction:
    """
    The sign problem for a specific fermionic system,
    analyzed as a cohomological obstruction.

    Extends ObstructionClass with sign-problem-specific data.
    """
    obstruction: ObstructionClass
    tractability: TractabilityClass
    h1_dimension: int
    frustrated_cycles: tuple[tuple[int, ...], ...]
    cancellation_ratio: float

    @property
    def is_tractable(self) -> bool:
        """Can this sign problem be solved efficiently?"""
        return self.tractability in (
            TractabilityClass.SIGN_FREE,
            TractabilityClass.MILDLY_SIGNED,
        )

    @property
    def suggested_method(self) -> str:
        """Suggest computational method based on tractability class."""
        match self.tractability:
            case TractabilityClass.SIGN_FREE:
                return "Direct simulation (no sign problem)"
            case TractabilityClass.MILDLY_SIGNED:
                return "Reweighting or meron cluster decomposition"
            case TractabilityClass.TOPOLOGICALLY_OBSTRUCTED:
                return "Lefschetz thimble or complexified path integral"
            case TractabilityClass.NP_HARD:
                return "Tensor network or variational Monte Carlo"


# ---------------------------------------------------------------------------
# 5. Classification engine
# ---------------------------------------------------------------------------

def classify_sign_problem(local_system: Z2LocalSystem) -> SignObstruction:
    """
    Classify the sign problem for a given Z2 local system.

    Algorithm:
    1. Compute twisted coboundary
    2. Check trivializability (H^1 = 0?)
    3. Count frustrated cycles
    4. Estimate cancellation ratio
    5. Classify tractability
    """
    coboundary = TwistedCoboundary(local_system)
    trivializable = coboundary.is_trivializable()

    # Find frustrated cycles (non-trivial holonomies)
    frustrated: list[tuple[int, ...]] = []
    if not trivializable:
        frustrated = _find_frustrated_cycles(local_system)

    # Estimate cancellation ratio from edge signs
    odd_edges = sum(1 for s in local_system.edge_signs if s == Parity.ODD)
    total_edges = local_system.num_edges
    cancellation = odd_edges / total_edges if total_edges > 0 else 0.0

    # Classify
    if trivializable:
        tractability = TractabilityClass.SIGN_FREE
        h1_dim = 0
        obstruction_val = 0.0
    elif len(frustrated) <= 2:
        tractability = TractabilityClass.MILDLY_SIGNED
        h1_dim = len(frustrated)
        obstruction_val = cancellation * 0.3
    elif cancellation < 0.4:
        tractability = TractabilityClass.TOPOLOGICALLY_OBSTRUCTED
        h1_dim = len(frustrated)
        obstruction_val = cancellation * 0.7
    else:
        tractability = TractabilityClass.NP_HARD
        h1_dim = len(frustrated)
        obstruction_val = cancellation

    obstruction = ObstructionClass(
        n=1,
        value=obstruction_val,
        cause=f"Fermionic sign obstruction: {tractability.value}",
    )

    return SignObstruction(
        obstruction=obstruction,
        tractability=tractability,
        h1_dimension=h1_dim,
        frustrated_cycles=tuple(frustrated),
        cancellation_ratio=cancellation,
    )


def _find_frustrated_cycles(ls: Z2LocalSystem) -> list[tuple[int, ...]]:
    """Find all fundamental frustrated cycles in the configuration graph."""
    n = ls.num_vertices
    frustrated: list[tuple[int, ...]] = []

    # Build adjacency
    adj: dict[int, list[tuple[int, int]]] = {i: [] for i in range(n)}
    for idx, (u, v) in enumerate(ls.edges):
        adj[u].append((v, idx))
        adj[v].append((u, idx))

    # BFS spanning tree
    visited = [False] * n
    parent: dict[int, int] = {}
    tree_edges: set[int] = set()
    queue = [0]
    visited[0] = True

    while queue:
        u = queue.pop(0)
        for v, edge_idx in adj[u]:
            if not visited[v]:
                visited[v] = True
                parent[v] = u
                tree_edges.add(edge_idx)
                queue.append(v)

    # Check each non-tree edge for frustration
    for idx in range(ls.num_edges):
        if idx not in tree_edges:
            u, v = ls.edges[idx]
            # Reconstruct cycle via tree path
            path_u = _path_to_root(u, parent)
            path_v = _path_to_root(v, parent)

            # Find LCA
            set_u = set(path_u)
            lca = next(node for node in path_v if node in set_u)

            # Build cycle
            cycle_part_u = path_u[:path_u.index(lca) + 1]
            cycle_part_v = path_v[:path_v.index(lca) + 1]
            cycle = cycle_part_u + list(reversed(cycle_part_v[:-1]))
            cycle.append(cycle[0])

            holonomy = ls.holonomy_around_loop(cycle)
            if holonomy == Parity.ODD:
                frustrated.append(tuple(cycle))

    return frustrated


def _path_to_root(node: int, parent: dict[int, int]) -> list[int]:
    """Trace path from node to root of BFS tree."""
    path = [node]
    while node in parent:
        node = parent[node]
        path.append(node)
    return path
