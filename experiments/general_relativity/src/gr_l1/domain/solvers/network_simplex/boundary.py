"""Port of omega_solvers/src/phi1/l1_boundary_solver.rs.

AuthorityEffect: None.
"""

from __future__ import annotations

from dataclasses import dataclass, field

from gr_l1.domain.solvers.network_simplex.error import NetworkSimplexError
from gr_l1.domain.solvers.network_simplex.graph import Arc
from gr_l1.domain.solvers.network_simplex.solver import NetworkSimplex


@dataclass
class BoundaryEdge:
    tail: int
    head: int
    weight: int

    def __eq__(self, other: object) -> bool:
        if type(self) is not type(other) or not isinstance(other, BoundaryEdge):
            return False
        return (self.tail, self.head, self.weight) == (other.tail, other.head, other.weight)


@dataclass
class Boundary1:
    num_vertices: int
    edges: list[BoundaryEdge] = field(default_factory=list)

    def __eq__(self, other: object) -> bool:
        if type(self) is not type(other) or not isinstance(other, Boundary1):
            return False
        return (self.num_vertices, self.edges) == (other.num_vertices, other.edges)


@dataclass
class Phi1Solution:
    objective: int
    z: list[int]
    vertex_potential: list[int]
    reduced_costs: list[int]

    def __eq__(self, other: object) -> bool:
        if type(self) is not type(other) or not isinstance(other, Phi1Solution):
            return False
        return (self.objective, self.z, self.vertex_potential, self.reduced_costs) == (
            other.objective,
            other.z,
            other.vertex_potential,
            other.reduced_costs,
        )


def _validate_boundary(boundary: Boundary1) -> None:
    if boundary.num_vertices <= 0:
        raise NetworkSimplexError.invalid_carrier("num_vertices must be positive")
    n = boundary.num_vertices
    for i, e in enumerate(boundary.edges):
        if e.tail < 0 or e.head < 0 or e.tail >= n or e.head >= n:
            raise NetworkSimplexError.invalid_carrier(
                f"edge endpoint out of range at {i}: ({e.tail}, {e.head})"
            )
        if e.tail == e.head:
            raise NetworkSimplexError.invalid_carrier(f"self-loop at edge {i}: {e.tail}")
        if e.weight < 0:
            raise NetworkSimplexError.negative_weight(edge=i, weight=e.weight)


def solve_l1_boundary(boundary: Boundary1, x: list[int]) -> Phi1Solution:
    _validate_boundary(boundary)
    if boundary.num_vertices != len(x):
        raise NetworkSimplexError.demand_length_mismatch(
            expected=boundary.num_vertices, found=len(x)
        )

    arcs: list[Arc] = []
    for i, e in enumerate(boundary.edges):
        arcs.append(
            Arc(tail=e.tail, head=e.head, cost=e.weight, original_edge=i, orientation_sign=1)
        )
        arcs.append(
            Arc(tail=e.head, head=e.tail, cost=e.weight, original_edge=i, orientation_sign=-1)
        )

    solver = NetworkSimplex(boundary.num_vertices, arcs, list(x))
    sol = solver.solve()

    z = [0] * len(boundary.edges)
    for a_idx, arc in enumerate(solver.arcs):
        if arc.original_edge is not None:
            z[arc.original_edge] += sol.flow[a_idx] * arc.orientation_sign

    objective = sum(e.weight * abs(ze) for e, ze in zip(boundary.edges, z, strict=True))
    reduced_costs = [
        e.weight + sol.potential[e.tail] - sol.potential[e.head] for e in boundary.edges
    ]
    return Phi1Solution(
        objective=objective,
        z=z,
        vertex_potential=sol.potential,
        reduced_costs=reduced_costs,
    )


def solve_phi1(boundary: Boundary1, omega: list[int]) -> Phi1Solution:
    _validate_boundary(boundary)
    if len(boundary.edges) != len(omega):
        raise NetworkSimplexError.demand_length_mismatch(
            expected=len(boundary.edges), found=len(omega)
        )

    num_v = boundary.num_vertices
    num_e = len(boundary.edges)
    trans_nodes = num_v + num_e
    arcs: list[Arc] = []
    demand = [0] * trans_nodes

    for e_idx, e in enumerate(boundary.edges):
        u, v, w, om = e.tail, e.head, e.weight, omega[e_idx]
        c_e = om if om > 0 else 0
        y_node = num_v + e_idx
        arcs.append(
            Arc(tail=u, head=y_node, cost=-om + c_e, original_edge=e_idx, orientation_sign=1)
        )
        arcs.append(
            Arc(tail=v, head=y_node, cost=c_e, original_edge=e_idx, orientation_sign=-1)
        )
        demand[y_node] = 2 * w
        demand[u] -= w
        demand[v] -= w

    solver = NetworkSimplex(trans_nodes, arcs, demand)
    sol = solver.solve()
    alpha = [-p for p in sol.potential[:num_v]]
    z = [omega[e_idx] - (alpha[e.head] - alpha[e.tail]) for e_idx, e in enumerate(boundary.edges)]
    objective = sum(e.weight * abs(ze) for e, ze in zip(boundary.edges, z, strict=True))
    phi = [sol.flow[2 * e_idx] - boundary.edges[e_idx].weight for e_idx in range(num_e)]
    return Phi1Solution(objective=objective, z=z, vertex_potential=alpha, reduced_costs=phi)


__all__ = ["Boundary1", "BoundaryEdge", "Phi1Solution", "solve_l1_boundary", "solve_phi1"]
