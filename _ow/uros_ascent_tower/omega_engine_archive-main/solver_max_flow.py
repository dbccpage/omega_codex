"""Port of ``omega_solvers/src/graph/solver_max_flow.rs``.

Unit-capacity max-flow as a ``FixpointConverge`` (Edmonds-Karp-style BFS
augmentation), plus residual-reachability min-cut. Capacities are fixed at 1.0
per directed edge (residuals initialised ``(1.0, 0.0)``, augmentation delta is
always 1.0); this is intentionally NOT generalised.
"""

from __future__ import annotations

from collections import deque
from dataclasses import dataclass, field
from typing import List, Optional, Set, Tuple

from .fixpoint import fixpoint_bounded_recursion


@dataclass
class MaxFlowState:
    total_flow: float
    residuals: List[Tuple[float, float]]  # (forward_residual, backward_residual)
    converged: bool


@dataclass
class MinCutResult:
    max_flow: float
    source_partition: Set[int] = field(default_factory=set)


class MaxFlowSolver:
    def __init__(self, graph, source: int, sink: int):
        self.graph = graph
        self.source = source
        self.sink = sink
        self.epsilon = 1e-10

    def initial_state(self) -> MaxFlowState:
        n_e = len(self.graph.edges())
        return MaxFlowState(
            total_flow=0.0,
            residuals=[(1.0, 0.0) for _ in range(n_e)],
            converged=False,
        )

    def _find_augmenting_path(
        self, state: MaxFlowState
    ) -> Optional[List[Tuple[int, bool]]]:
        n_v = self.graph.num_nodes()
        parent: List[Optional[Tuple[int, bool, int]]] = [None] * n_v
        queue: deque[int] = deque()
        queue.append(self.source)

        while queue:
            u = queue.popleft()
            if u == self.sink:
                break
            for edge_idx, (v_start, v_end) in enumerate(self.graph.edges()):
                # forward edge
                if (
                    v_start == u
                    and parent[v_end] is None
                    and state.residuals[edge_idx][0] > self.epsilon
                ):
                    parent[v_end] = (edge_idx, True, u)
                    queue.append(v_end)
                # backward edge
                if (
                    v_end == u
                    and parent[v_start] is None
                    and state.residuals[edge_idx][1] > self.epsilon
                ):
                    parent[v_start] = (edge_idx, False, u)
                    queue.append(v_start)

        if parent[self.sink] is not None:
            path: List[Tuple[int, bool]] = []
            curr = self.sink
            while curr != self.source:
                parent_val = parent[curr]
                assert parent_val is not None
                edge_idx, is_forward, prev = parent_val
                path.append((edge_idx, is_forward))
                curr = prev
            return path
        return None

    # FixpointConverge implementation -----------------------------------------

    def step(self, state: MaxFlowState) -> MaxFlowState:
        if state.converged:
            return state

        path = self._find_augmenting_path(state)
        if path is not None:
            delta = 1.0  # unit capacity
            for edge_idx, is_forward in path:
                fwd, bwd = state.residuals[edge_idx]
                if is_forward:
                    state.residuals[edge_idx] = (fwd - delta, bwd + delta)
                else:
                    state.residuals[edge_idx] = (fwd + delta, bwd - delta)
            state.total_flow += delta
        else:
            state.converged = True
        return state

    def has_converged(self, old: MaxFlowState, new: MaxFlowState) -> bool:
        return new.converged

    def solve_min_cut(self, graph, s: int, t: int) -> MinCutResult:
        result = compute_min_cut(graph, s, t)
        return MinCutResult(
            max_flow=result.max_flow, source_partition=result.source_partition
        )


def solve_max_flow_fixpoint(graph, source: int, sink: int) -> MaxFlowState:
    solver = MaxFlowSolver(graph, source, sink)
    initial = solver.initial_state()
    max_steps = graph.num_nodes() * len(graph.edges()) + 1
    return fixpoint_bounded_recursion(solver, initial, max_steps)


def compute_min_cut(graph, source: int, sink: int) -> MinCutResult:
    final_state = solve_max_flow_fixpoint(graph, source, sink)

    source_partition: Set[int] = set()
    queue: deque[int] = deque()
    queue.append(source)
    source_partition.add(source)

    while queue:
        u = queue.popleft()
        for edge_idx, (v_start, v_end) in enumerate(graph.edges()):
            if (
                v_start == u
                and v_end not in source_partition
                and final_state.residuals[edge_idx][0] > 1e-10
            ):
                source_partition.add(v_end)
                queue.append(v_end)
            if (
                v_end == u
                and v_start not in source_partition
                and final_state.residuals[edge_idx][1] > 1e-10
            ):
                source_partition.add(v_start)
                queue.append(v_start)

    return MinCutResult(
        max_flow=final_state.total_flow, source_partition=source_partition
    )


# BEGIN GENERATED RUST SURFACE
# Rust source: omega_engine/crates/omega_solvers/src/graph/solver_max_flow.rs
# Rust sha256: 3f25b3c6b003376bf24208c325d815a1161bbf21906f60f222fe7570b2bb487b
# Structural parity only; no behavioral or authority claim.
from dataclasses import dataclass  # noqa: E402
from typing import Any  # noqa: E402


class _RustSurfaceMeta(type):
    def __getattr__(cls, name: str) -> Any:
        if name.startswith("__") and name.endswith("__"):
            raise AttributeError(name)

        def unavailable(*args: Any, **kwargs: Any) -> Any:
            raise NotImplementedError(
                f"Behavioral method {cls.__name__}.{name} is not ported"
            )

        return unavailable


class _RustSurfaceObject(metaclass=_RustSurfaceMeta):
    def __getattr__(self, name: str) -> Any:
        if name.startswith("__") and name.endswith("__"):
            raise AttributeError(name)

        def unavailable(*args: Any, **kwargs: Any) -> Any:
            raise NotImplementedError(
                f"Behavioral method {type(self).__name__}.{name} is not ported"
            )

        return unavailable


def new(*args: Any, **kwargs: Any) -> Any:
    """Structural mirror of Rust callable ``new``."""

    raise NotImplementedError(
        "Behavioral port not implemented; Rust authority: omega_engine/crates/omega_solvers/src/graph/solver_max_flow.rs::new"
    )


def initial_state(*args: Any, **kwargs: Any) -> Any:
    """Structural mirror of Rust callable ``initial_state``."""

    raise NotImplementedError(
        "Behavioral port not implemented; Rust authority: omega_engine/crates/omega_solvers/src/graph/solver_max_flow.rs::initial_state"
    )


def solve_min_cut(*args: Any, **kwargs: Any) -> Any:
    """Structural mirror of Rust callable ``solve_min_cut``."""

    raise NotImplementedError(
        "Behavioral port not implemented; Rust authority: omega_engine/crates/omega_solvers/src/graph/solver_max_flow.rs::solve_min_cut"
    )


# END GENERATED RUST SURFACE
