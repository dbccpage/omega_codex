"""Port of ``omega_solvers/src/graph/solver_gomory_hu.rs``.

Gomory-Hu tree built as a ``FixpointConverge`` functor over repeated
max-flow/min-cut separations, plus min-cut query, certified topological cut,
incremental rebuild, hierarchical clustering, k-way partition, directed cut
sampler, and the cut proposal engine.
"""

from __future__ import annotations

import math
from dataclasses import dataclass
from collections import deque
from typing import Any, List, Optional, Set, Tuple

from .fixpoint import fixpoint_bounded_recursion
from .solver_max_flow import MaxFlowSolver, MinCutResult


@dataclass
class GomoryHuTree:
    n: int
    tree: List[List[Tuple[int, float]]]

    def min_cut(self, s: int, t: int) -> float:
        if s >= self.n or t >= self.n:
            raise ValueError("Node index out of bounds")
        if s == t:
            return 0.0

        visited = [False] * self.n
        parent: List[Optional[Tuple[int, float]]] = [None] * self.n
        queue: deque[int] = deque()
        queue.append(s)
        visited[s] = True

        while queue:
            u = queue.popleft()
            broke = False
            for v, w in self.tree[u]:
                if not visited[v]:
                    visited[v] = True
                    parent[v] = (u, w)
                    queue.append(v)
                    if v == t:
                        broke = True
                        break
            if broke:
                # matches Rust: inner-loop break only; BFS continues
                pass

        if not visited[t]:
            raise ValueError("No path in Gomory-Hu tree")

        min_cut = math.inf
        cur = t
        while parent[cur] is not None:
            parent_val = parent[cur]
            assert parent_val is not None
            prev, weight = parent_val
            min_cut = min(min_cut, weight)
            cur = prev
        return min_cut

    def min_cut_partition(
        self, graph, s: int, t: int, flow_solver: MaxFlowSolver
    ) -> MinCutResult:
        return flow_solver.solve_min_cut(graph, s, t)

    def certified_topological_cut(self) -> Optional[Tuple[Set[int], Set[int], float]]:
        edges = self.edges()
        if not edges:
            return None
        # sort by weight descending (deterministic)
        edges.sort(key=lambda e: e[2], reverse=True)
        (u, v, weight) = edges[0]
        s_set: Set[int] = set()
        self._dfs_collect(u, v, s_set)
        t_set = set(x for x in range(self.n) if x not in s_set)
        return (s_set, t_set, weight)

    def _dfs_collect(self, u: int, blocked: int, visited: Set[int]) -> None:
        if u in visited:
            return
        visited.add(u)
        for v, _w in self.tree[u]:
            if v != blocked:
                self._dfs_collect(v, u, visited)

    def edges(self) -> List[Tuple[int, int, float]]:
        out: List[Tuple[int, int, float]] = []
        for u in range(self.n):
            for v, w in self.tree[u]:
                if u < v:
                    out.append((u, v, w))
        return out

    def hierarchical_clustering(self) -> "ClusterTree":
        n = self.n
        # (w, u, v) edges, sorted by Reverse(w as u64) -- truncate to int like Rust
        edges = [(w, u, v) for (u, v, w) in self.edges()]
        edges.sort(key=lambda e: int(e[0]), reverse=True)

        uf = _UnionFind(n)
        components: List[Set[int]] = [{i} for i in range(n)]
        merges: List[Tuple[int, int, float]] = []

        for w, u, v in edges:
            u_root = uf.find(u)
            v_root = uf.find(v)
            if u_root != v_root:
                drained = list(components[v_root])
                components[v_root].clear()
                components[u_root].update(drained)
                uf.union(u_root, v_root)
                merges.append((u, v, w))

        final_clusters = [c for c in components if c]
        return ClusterTree(merges=merges, final_clusters=final_clusters)

    def k_way_partition(self, k: int) -> List[Set[int]]:
        if k >= self.n:
            return self._unit_clusters()
        if k == 1:
            return [set(range(self.n))]

        edges = [(w, u, v) for (u, v, w) in self.edges()]
        edges.sort(key=lambda e: e[0], reverse=True)
        threshold = edges[k - 2][0]

        visited = [False] * self.n
        clusters: List[Set[int]] = []
        for i in range(self.n):
            if not visited[i]:
                cluster: Set[int] = set()
                self._dfs_with_max_cut(i, threshold, visited, cluster)
                clusters.append(cluster)
        return clusters

    def _dfs_with_max_cut(
        self, u: int, max_cut: float, visited: List[bool], cluster: Set[int]
    ) -> None:
        if visited[u]:
            return
        visited[u] = True
        cluster.add(u)
        for v, w in self.tree[u]:
            if w >= max_cut and not visited[v]:
                self._dfs_with_max_cut(v, max_cut, visited, cluster)

    def _unit_clusters(self) -> List[Set[int]]:
        return [{i} for i in range(self.n)]

    @staticmethod
    def build(graph, flow_solver: MaxFlowSolver) -> "GomoryHuTree":
        n = graph.num_nodes()
        if n == 0:
            raise ValueError("Empty graph")

        cap = [[0.0] * n for _ in range(n)]
        for u, v in graph.edges():
            if u < n and v < n:
                cap[u][v] += 1.0
                cap[v][u] += 1.0

        initial_state = GomoryHuState(
            n=n,
            tree=[[] for _ in range(n)],
            component=list(range(n)),
            super_nodes=[{i} for i in range(n)],
            capacities=cap,
            step=1,
            error=None,
        )

        functor = GomoryHuExpansionFunctor(graph=graph, flow_solver=flow_solver)
        final_state = fixpoint_bounded_recursion(functor, initial_state, n + 1)

        if final_state.error is not None:
            raise ValueError(f"Functor execution failed: {final_state.error}")

        return GomoryHuTree(n=final_state.n, tree=final_state.tree)


@dataclass
class GomoryHuState:
    n: int
    tree: List[List[Tuple[int, float]]]
    component: List[int]
    super_nodes: List[Set[int]]
    capacities: List[List[float]]
    step: int
    error: Optional[str]


class GomoryHuExpansionFunctor:
    """FixpointConverge functor applying one max-flow/min-cut separation per step."""

    def __init__(self, graph, flow_solver: MaxFlowSolver):
        self.graph = graph
        self.flow_solver = flow_solver

    def step(self, state: GomoryHuState) -> GomoryHuState:
        if state.step >= state.n or state.error is not None:
            return state

        k1 = 0
        while k1 < state.n and not state.super_nodes[k1]:
            k1 += 1
        k2 = k1 + 1
        while k2 < state.n and not state.super_nodes[k2]:
            k2 += 1

        if k2 >= state.n:
            state.step = state.n
            return state

        s = min(state.super_nodes[k1])  # `.iter().next()` over BTreeSet -> smallest
        t = min(state.super_nodes[k2])

        try:
            result = self.flow_solver.solve_min_cut(self.graph, s, t)
        except Exception as e:  # noqa: BLE001 - mirror Rust Err branch
            state.error = str(e)
            return state

        cut_weight = result.max_flow
        comp_s = state.component[s]
        comp_t = state.component[t]

        state.tree[comp_s].append((comp_t, cut_weight))
        state.tree[comp_t].append((comp_s, cut_weight))

        k2_nodes = set(state.super_nodes[k2])
        state.super_nodes[k1].update(k2_nodes)
        state.super_nodes[k2].clear()

        for node in state.super_nodes[k1]:
            state.component[node] = comp_s

        for j in range(state.n):
            if j != k1 and state.super_nodes[j]:
                state.capacities[k1][j] += state.capacities[k2][j]
                state.capacities[j][k1] += state.capacities[j][k2]
        for j in range(state.n):
            state.capacities[k2][j] = 0.0
            state.capacities[j][k2] = 0.0

        state.step += 1
        return state

    def has_converged(self, old: GomoryHuState, new: GomoryHuState) -> bool:
        return new.step >= new.n or new.error is not None


class _UnionFind:
    def __init__(self, n: int):
        self.parent = list(range(n))
        self.rank = [0] * n

    def find(self, i: int) -> int:
        if self.parent[i] != i:
            self.parent[i] = self.find(self.parent[i])
        return self.parent[i]

    def union(self, i: int, j: int) -> None:
        root_i = self.find(i)
        root_j = self.find(j)
        if root_i != root_j:
            if self.rank[root_i] < self.rank[root_j]:
                self.parent[root_i] = root_j
            elif self.rank[root_i] > self.rank[root_j]:
                self.parent[root_j] = root_i
            else:
                self.parent[root_j] = root_i
                self.rank[root_i] += 1


@dataclass
class ClusterTree:
    merges: List[Tuple[int, int, float]]
    final_clusters: List[Set[int]]


@dataclass
class IncrementalGomoryHu:
    base_tree: GomoryHuTree
    graph: Any
    last_cap: List[List[float]]

    @staticmethod
    def new(graph, flow_solver: MaxFlowSolver) -> "IncrementalGomoryHu":
        n = graph.num_nodes()
        cap = [[0.0] * n for _ in range(n)]
        for u, v in graph.edges():
            cap[u][v] += 1.0
            cap[v][u] += 1.0
        base_tree = GomoryHuTree.build(graph, flow_solver)
        return IncrementalGomoryHu(base_tree=base_tree, graph=graph, last_cap=cap)

    def update_graph(self, new_graph, flow_solver: MaxFlowSolver) -> None:
        n = self.graph.num_nodes()
        if new_graph.num_nodes() != n:
            replacement = IncrementalGomoryHu.new(new_graph, flow_solver)
            self.base_tree = replacement.base_tree
            self.graph = replacement.graph
            self.last_cap = replacement.last_cap
            return

        new_cap = [[0.0] * n for _ in range(n)]
        for u, v in new_graph.edges():
            new_cap[u][v] += 1.0
            new_cap[v][u] += 1.0

        changed = False
        for i in range(n):
            for j in range(n):
                if abs(new_cap[i][j] - self.last_cap[i][j]) > 1e-6:
                    changed = True
                    break
            if changed:
                break

        if changed:
            self.graph = new_graph
            self.last_cap = new_cap
            self.base_tree = GomoryHuTree.build(self.graph, flow_solver)

    def tree(self) -> GomoryHuTree:
        return self.base_tree


class DirectedCutSampler:
    def __init__(self, gh_undir: GomoryHuTree, gh_rev: Optional[GomoryHuTree] = None):
        self.gh_undir = gh_undir
        self.gh_rev = gh_rev

    @staticmethod
    def build(graph, flow_solver: MaxFlowSolver) -> "DirectedCutSampler":
        gh_undir = GomoryHuTree.build(graph, flow_solver)
        return DirectedCutSampler(gh_undir=gh_undir, gh_rev=None)

    def sample_directed_cut(
        self, graph, flow_solver: MaxFlowSolver
    ) -> Optional[Tuple[Set[int], Set[int], float]]:
        topo = self.gh_undir.certified_topological_cut()
        if topo is None:
            return None
        (s, t, weight) = topo

        forward = 0.0
        backward = 0.0
        for u, v in graph.edges():
            if u in s and v in t:
                forward += 1.0
            elif u in t and v in s:
                backward += 1.0

        directionality = abs(forward - backward)
        if directionality < 0.5:
            return None

        if forward > backward:
            return (s, t, weight)
        return (t, s, weight)


class CutProposalEngine:
    def __init__(self, incremental_gh: IncrementalGomoryHu):
        self.incremental_gh = incremental_gh

    @staticmethod
    def new(graph, flow_solver: MaxFlowSolver) -> "CutProposalEngine":
        incremental_gh = IncrementalGomoryHu.new(graph, flow_solver)
        return CutProposalEngine(incremental_gh=incremental_gh)

    def propose(
        self, graph, flow_solver: MaxFlowSolver
    ) -> Optional[Tuple[Set[int], Set[int]]]:
        try:
            self.incremental_gh.update_graph(graph, flow_solver)
        except Exception:  # noqa: BLE001 - mirror `.ok()?`
            return None
        tree = self.incremental_gh.tree()
        topo = tree.certified_topological_cut()
        if topo is None:
            return None
        (s, t, _) = topo
        return (s, t)

    def hierarchical_partition(self, k: int) -> List[Set[int]]:
        return self.incremental_gh.tree().k_way_partition(k)


# BEGIN GENERATED RUST SURFACE
# Rust source: omega_engine/crates/omega_solvers/src/graph/solver_gomory_hu.rs
# Rust sha256: 274ba64566d9f57a6525fa6cbf256af55ab89dce7068e54c9d3dd2a7a26f0b09
# Structural parity only; no behavioral or authority claim.
from dataclasses import dataclass  # noqa: E402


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


def build(*args: Any, **kwargs: Any) -> Any:
    """Structural mirror of Rust callable ``build``."""

    raise NotImplementedError(
        "Behavioral port not implemented; Rust authority: omega_engine/crates/omega_solvers/src/graph/solver_gomory_hu.rs::build"
    )


def min_cut(*args: Any, **kwargs: Any) -> Any:
    """Structural mirror of Rust callable ``min_cut``."""

    raise NotImplementedError(
        "Behavioral port not implemented; Rust authority: omega_engine/crates/omega_solvers/src/graph/solver_gomory_hu.rs::min_cut"
    )


def min_cut_partition(*args: Any, **kwargs: Any) -> Any:
    """Structural mirror of Rust callable ``min_cut_partition``."""

    raise NotImplementedError(
        "Behavioral port not implemented; Rust authority: omega_engine/crates/omega_solvers/src/graph/solver_gomory_hu.rs::min_cut_partition"
    )


def certified_topological_cut(*args: Any, **kwargs: Any) -> Any:
    """Structural mirror of Rust callable ``certified_topological_cut``."""

    raise NotImplementedError(
        "Behavioral port not implemented; Rust authority: omega_engine/crates/omega_solvers/src/graph/solver_gomory_hu.rs::certified_topological_cut"
    )


def edges(*args: Any, **kwargs: Any) -> Any:
    """Structural mirror of Rust callable ``edges``."""

    raise NotImplementedError(
        "Behavioral port not implemented; Rust authority: omega_engine/crates/omega_solvers/src/graph/solver_gomory_hu.rs::edges"
    )


def new(*args: Any, **kwargs: Any) -> Any:
    """Structural mirror of Rust callable ``new``."""

    raise NotImplementedError(
        "Behavioral port not implemented; Rust authority: omega_engine/crates/omega_solvers/src/graph/solver_gomory_hu.rs::new"
    )


def update_graph(*args: Any, **kwargs: Any) -> Any:
    """Structural mirror of Rust callable ``update_graph``."""

    raise NotImplementedError(
        "Behavioral port not implemented; Rust authority: omega_engine/crates/omega_solvers/src/graph/solver_gomory_hu.rs::update_graph"
    )


def tree(*args: Any, **kwargs: Any) -> Any:
    """Structural mirror of Rust callable ``tree``."""

    raise NotImplementedError(
        "Behavioral port not implemented; Rust authority: omega_engine/crates/omega_solvers/src/graph/solver_gomory_hu.rs::tree"
    )


def hierarchical_clustering(*args: Any, **kwargs: Any) -> Any:
    """Structural mirror of Rust callable ``hierarchical_clustering``."""

    raise NotImplementedError(
        "Behavioral port not implemented; Rust authority: omega_engine/crates/omega_solvers/src/graph/solver_gomory_hu.rs::hierarchical_clustering"
    )


def k_way_partition(*args: Any, **kwargs: Any) -> Any:
    """Structural mirror of Rust callable ``k_way_partition``."""

    raise NotImplementedError(
        "Behavioral port not implemented; Rust authority: omega_engine/crates/omega_solvers/src/graph/solver_gomory_hu.rs::k_way_partition"
    )


def sample_directed_cut(*args: Any, **kwargs: Any) -> Any:
    """Structural mirror of Rust callable ``sample_directed_cut``."""

    raise NotImplementedError(
        "Behavioral port not implemented; Rust authority: omega_engine/crates/omega_solvers/src/graph/solver_gomory_hu.rs::sample_directed_cut"
    )


def propose(*args: Any, **kwargs: Any) -> Any:
    """Structural mirror of Rust callable ``propose``."""

    raise NotImplementedError(
        "Behavioral port not implemented; Rust authority: omega_engine/crates/omega_solvers/src/graph/solver_gomory_hu.rs::propose"
    )


def hierarchical_partition(*args: Any, **kwargs: Any) -> Any:
    """Structural mirror of Rust callable ``hierarchical_partition``."""

    raise NotImplementedError(
        "Behavioral port not implemented; Rust authority: omega_engine/crates/omega_solvers/src/graph/solver_gomory_hu.rs::hierarchical_partition"
    )


# END GENERATED RUST SURFACE
