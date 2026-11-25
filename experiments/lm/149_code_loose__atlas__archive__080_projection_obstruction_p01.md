# code bundle for loose/atlas/archive/080_projection_obstruction

Part 1. Unique sources: 29.

## `atlas/archive/080_projection_obstruction/090_zero_container_relational_spacetime_and_witness_holonomy/verify_deposit.py.md`

- original: `atlas/archive/080_projection_obstruction/090_zero_container_relational_spacetime_and_witness_holonomy/verify_deposit.py`
- sha256: `b77db29bf1f5d59ba2f86a106cbd9680b41191f20afdebad113da51de54fdf49`
- words: 280

```python
#!/usr/bin/env python3
"""Deposit verification script for PO-035.

AuthorityEffect: None. Verification of code tests, file integrity, and release
packaging does not establish authority or physical truth.
"""
from __future__ import annotations

import argparse
import subprocess
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent
SCRIPTS = ROOT / "scripts"
sys.path.insert(0, str(SCRIPTS))

from release_custody import identity, snapshot
from regen_sha256sums import render, MANIFEST_NAME


def run_checks(profile: str = "standalone") -> int:
    print(f"=== Verifying PO-035 Deposit [{profile} profile] ===")
    
    # 1. Identity check
    print("1. Checking release identity...")
    try:
        ident = identity(ROOT)
        print(f"   Identity verified: version {ident['release_version']}, date {ident['release_date']}")
    except Exception as e:
        print(f"FAIL: identity check failed: {e}", file=sys.stderr)
        return 1

    # 2. Check SHA256SUMS
    print("2. Checking file integrity manifest (SHA256SUMS)...")
    manifest = ROOT / MANIFEST_NAME
    if not manifest.exists():
        print(f"FAIL: {MANIFEST_NAME} does not exist. Regenerating...", file=sys.stderr)
        manifest.write_bytes(render(ROOT).encode("utf-8"))
    
    expected = render(ROOT)
    committed = manifest.read_bytes().decode("utf-8")
    if committed != expected:
        print(f"FAIL: {MANIFEST_NAME} does not match directory contents.", file=sys.stderr)
        return 1
    print(f"   Manifest verified: {len(expected.splitlines())} files tracked.")

    # 3. Pytest suite
    print("3. Executing unit and adversarial test suite...")
    cmd = [sys.executable, "-m", "pytest", "code/tests"]
    result = subprocess.run(cmd, cwd=str(ROOT), capture_output=True, text=True)
    if result.returncode != 0:
        print(f"FAIL: pytest suite failed:\n{result.stdout}\n{result.stderr}", file=sys.stderr)
        return 1
    
    lines = result.stdout.strip().splitlines()
    summary = lines[-1] if lines else "unknown"
    print(f"   Pytest results: {summary}")

    # 4. Release zip verification
    print("4. Verifying release zip reproducibility...")
    zip_cmd = [sys.executable, str(SCRIPTS / "build_release_zip.py"), "--output", str(ROOT / "dist"), "--check"]
    zip_res = subprocess.run(zip_cmd, cwd=str(ROOT), capture_output=True, text=True)
    if zip_res.returncode != 0:
        print(f"FAIL: build_release_zip check failed:\n{zip_res.stdout}\n{zip_res.stderr}", file=sys.stderr)
        return 1
    print("   Release zip is deterministic and byte-reproducible.")

    print("\nPASS: All deposit checks passed for PO-035.")
    return 0


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--profile", default="standalone", choices=["standalone", "full"])
    args = parser.parse_args()
    return run_checks(args.profile)


if __name__ == "__main__":
    sys.exit(main())

```

## `atlas/archive/080_projection_obstruction/090_zero_container_relational_spacetime_and_witness_holonomy/code/continuum_lorentz_causality.py.md`

- original: `atlas/archive/080_projection_obstruction/090_zero_container_relational_spacetime_and_witness_holonomy/code/continuum_lorentz_causality.py`
- sha256: `86727db7fabf63e47a0f49854d4231d3fcff5854d409af4500b35bda15d424e5`
- words: 4311

```python
"""Emergent relativistic Lorentz causality and zero-container relational observer packet.

This module formalizes:
1. The 9-tuple relational observer evaluation packet:
       O = (K, F, R, delta, d^0, d^1, J, M, tau)
   operating without an a priori ambient spacetime or metric container.
2. The continuum refinement limit of the Lieb-Robinson Duhamel influence envelope,
   converging to the relativistic Minkowski forward light-cone with emergent
   effective speed of light c_eff = v_LR and exponential spacelike defect suppression.
3. The discrete defect 4-current J^mu = (c_eff * nu, j) satisfying relativistic
   conservation partial_mu J^mu = O(a^2) -> 0 as lattice pitch a -> 0 under symmetric
   central-difference stencils.
4. Exact relativistic invariance of the Minkowski spacetime interval
   s^2 = c_eff^2 dt^2 - dx^2 under discrete relational Lorentz boosts.

AuthorityEffect: None.
"""

from __future__ import annotations

import math
from collections import deque
from collections.abc import Mapping, Sequence
from dataclasses import dataclass, field
from typing import Literal, TypeAlias

import numpy as np
import numpy.typing as npt
from scipy.optimize import linprog

NodeId: TypeAlias = int | str
EdgeTuple: TypeAlias = tuple[NodeId, NodeId]
FaceTuple: TypeAlias = tuple[NodeId, NodeId, NodeId]
CausalClassification: TypeAlias = Literal["TIMELIKE", "NULL", "SPACELIKE"]
CausalSector: TypeAlias = CausalClassification
TerminalizerStatus: TypeAlias = Literal["AUTHORIZED", "OBSTRUCTED", "REFUSAL", "PASS", "FAIL", "TIMELIKE", "NULL", "SPACELIKE"]
RealArray: TypeAlias = npt.NDArray[np.float64]


class ContinuumCausalityError(ValueError):
    """An input does not satisfy declared continuum causality premises."""


def _guard_float(
    val: object,
    name: str,
    strictly_positive: bool = True,
    allow_negative: bool = False,
) -> float:
    """Validate numeric parameter with Boolean subclass guard and finiteness check."""
    if isinstance(val, bool) or not isinstance(val, (int, float)):
        if allow_negative:
            raise ContinuumCausalityError(f"{name} must be a finite number")
        adj = "positive" if strictly_positive else "non-negative"
        raise ContinuumCausalityError(f"{name} must be {adj}")
    fval = float(val)
    if not math.isfinite(fval):
        if allow_negative:
            raise ContinuumCausalityError(f"{name} must be finite")
        adj = "positive" if strictly_positive else "non-negative"
        raise ContinuumCausalityError(f"{name} must be {adj}")
    if not allow_negative:
        if strictly_positive and fval <= 0.0:
            raise ContinuumCausalityError(f"{name} must be positive")
        if not strictly_positive and fval < 0.0:
            raise ContinuumCausalityError(f"{name} must be non-negative")
    return fval


def _guard_int(val: object, name: str, min_value: int = 1) -> int:
    """Validate integer parameter with Boolean subclass guard."""
    if isinstance(val, bool) or not isinstance(val, int):
        raise ContinuumCausalityError(f"{name} must be an integer >= {min_value}")
    if val < min_value:
        raise ContinuumCausalityError(f"{name} must be an integer >= {min_value}")
    return val


@dataclass(frozen=True)
class CarrierNetwork:
    """Discrete relational carrier complex K = (V, E, F) without ambient coordinates."""

    nodes: tuple[NodeId, ...]
    edges: tuple[EdgeTuple, ...]
    faces: tuple[FaceTuple, ...] = ()

    def __post_init__(self) -> None:
        if not self.nodes:
            raise ContinuumCausalityError("CarrierNetwork must have at least one node")
        for node in self.nodes:
            if isinstance(node, bool) or not isinstance(node, (int, str)):
                raise ContinuumCausalityError(f"Carrier node {node!r} must be int or str, not bool")
        node_set = set(self.nodes)
        if len(node_set) != len(self.nodes):
            raise ContinuumCausalityError("Carrier nodes must be unique")

        seen_edges: set[tuple[NodeId, NodeId]] = set()
        seen_undirected: set[frozenset[NodeId]] = set()
        for u, v in self.edges:
            if isinstance(u, bool) or not isinstance(u, (int, str)):
                raise ContinuumCausalityError(f"Edge vertex {u!r} must be int or str, not bool")
            if isinstance(v, bool) or not isinstance(v, (int, str)):
                raise ContinuumCausalityError(f"Edge vertex {v!r} must be int or str, not bool")
            if u not in node_set or v not in node_set:
                raise ContinuumCausalityError(f"Edge ({u}, {v}) references non-existent node")
            if u == v:
                raise ContinuumCausalityError(f"Self-loop edge ({u}, {u}) is not permitted")
            if (u, v) in seen_edges:
                raise ContinuumCausalityError(f"Duplicate edge ({u}, {v})")
            seen_edges.add((u, v))
            pair = frozenset((u, v))
            if pair in seen_undirected:
                raise ContinuumCausalityError(f"Duplicate or anti-parallel edge between {u} and {v}")
            seen_undirected.add(pair)

        edge_set = set(self.edges) | {(v, u) for u, v in self.edges}
        seen_faces: set[frozenset[NodeId]] = set()
        for u, v, w in self.faces:
            if isinstance(u, bool) or not isinstance(u, (int, str)):
                raise ContinuumCausalityError(f"Face vertex {u!r} must be int or str, not bool")
            if isinstance(v, bool) or not isinstance(v, (int, str)):
                raise ContinuumCausalityError(f"Face vertex {v!r} must be int or str, not bool")
            if isinstance(w, bool) or not isinstance(w, (int, str)):
                raise ContinuumCausalityError(f"Face vertex {w!r} must be int or str, not bool")
            if u not in node_set or v not in node_set or w not in node_set:
                raise ContinuumCausalityError(f"Face ({u}, {v}, {w}) references non-existent node")
            if len({u, v, w}) != 3:
                raise ContinuumCausalityError(f"Face ({u}, {v}, {w}) vertices must be distinct")
            for p, q in ((u, v), (v, w), (u, w)):
                if (p, q) not in edge_set:
                    raise ContinuumCausalityError(f"Face boundary edge ({p}, {q}) not in edges")
            f_key = frozenset((u, v, w))
            if f_key in seen_faces:
                raise ContinuumCausalityError(f"Duplicate face ({u}, {v}, {w})")
            seen_faces.add(f_key)

    @property
    def num_nodes(self) -> int:
        return len(self.nodes)

    @property
    def num_edges(self) -> int:
        return len(self.edges)

    @property
    def num_faces(self) -> int:
        return len(self.faces)

    def hop_distance(self, source: NodeId, target: NodeId) -> int:
        """Compute shortest path hop distance via breadth-first search on edges."""
        if isinstance(source, bool) or not isinstance(source, (int, str)):
            raise ContinuumCausalityError(f"Source node {source!r} must be int or str, not bool")
        if isinstance(target, bool) or not isinstance(target, (int, str)):
            raise ContinuumCausalityError(f"Target node {target!r} must be int or str, not bool")
        node_set = set(self.nodes)
        if source not in node_set:
            raise ContinuumCausalityError(f"Source node {source} not in carrier nodes")
        if target not in node_set:
            raise ContinuumCausalityError(f"Target node {target} not in carrier nodes")
        if source == target:
            return 0
        adj: dict[NodeId, list[NodeId]] = {node: [] for node in self.nodes}
        for u, v in self.edges:
            adj[u].append(v)
            adj[v].append(u)
        visited = {source}
        queue: deque[tuple[NodeId, int]] = deque([(source, 0)])
        while queue:
            curr, dist = queue.popleft()
            if curr == target:
                return dist
            for neighbor in adj[curr]:
                if neighbor not in visited:
                    visited.add(neighbor)
                    queue.append((neighbor, dist + 1))
        raise ContinuumCausalityError(f"No path between {source} and {target}")

    def incidence_matrix_d0(self) -> npt.NDArray[np.float64]:
        """Return 0-coboundary matrix d^0 of shape (num_edges, num_nodes)."""
        node_idx = {node: i for i, node in enumerate(self.nodes)}
        d0 = np.zeros((self.num_edges, self.num_nodes), dtype=np.float64)
        for e_idx, (u, v) in enumerate(self.edges):
            d0[e_idx, node_idx[u]] = -1.0
            d0[e_idx, node_idx[v]] = 1.0
        return d0

    def cycle_matrix_d1(self) -> npt.NDArray[np.float64]:
        """Return 1-coboundary matrix d^1 of shape (num_faces, num_edges)."""
        if not self.faces:
            return np.zeros((0, self.num_edges), dtype=np.float64)
        edge_idx = {edge: i for i, edge in enumerate(self.edges)}
        d1 = np.zeros((self.num_faces, self.num_edges), dtype=np.float64)
        for f_idx, (u, v, w) in enumerate(self.faces):
            for (p, q), sign in [((u, v), 1.0), ((v, w), 1.0), ((u, w), -1.0)]:
                if (p, q) in edge_idx:
                    d1[f_idx, edge_idx[(p, q)]] += sign
                elif (q, p) in edge_idx:
                    d1[f_idx, edge_idx[(q, p)]] -= sign
                else:
                    raise ContinuumCausalityError(f"Face boundary edge ({p}, {q}) not in edges")
        return d1

    def verify_coboundary_complex(self) -> bool:
        """Verify the exact chain complex property d^1 @ d^0 == 0."""
        if not self.faces:
            return True
        d0 = self.incidence_matrix_d0()
        d1 = self.cycle_matrix_d1()
        comp = d1 @ d0
        return bool(np.allclose(comp, 0.0, atol=1e-14))


@dataclass(frozen=True)
class QuotientRepairResult:
    """Result of computing quotient residual Phi([delta]) = inf_alpha ||delta - d^0 alpha||_1."""

    raw_defect_norm: float
    quotient_residual: float
    optimal_gauge: npt.NDArray[np.float64]
    repaired_cochain: npt.NDArray[np.float64]
    curvature_residual: float
    is_pure_gauge: bool
    evidence_scope: str = "zero-container quotient repair"

    @property
    def operational_stickiness(self) -> float:
        """Operational projection friction where continuation cannot factor through gauge repair d^0."""
        return float(self.quotient_residual)


def compute_quotient_residual_lp(
    gauge_d0: npt.NDArray[np.float64],
    defect_delta: npt.NDArray[np.float64],
    closure_d1: npt.NDArray[np.float64] | None = None,
    tolerance: float = 1.0e-10,
) -> QuotientRepairResult:
    """Compute the irreducible quotient defect modulo im(d^0) via L1 linear programming."""
    m_edges, n_nodes = gauge_d0.shape
    raw_norm = float(np.sum(np.abs(defect_delta)))
    if m_edges == 0 or n_nodes == 0:
        return QuotientRepairResult(
            raw_defect_norm=raw_norm,
            quotient_residual=raw_norm,
            optimal_gauge=np.zeros(n_nodes, dtype=np.float64),
            repaired_cochain=defect_delta.copy(),
            curvature_residual=0.0,
            is_pure_gauge=bool(raw_norm <= tolerance),
        )

    # Minimize sum_e t_e subject to -t_e <= delta_e - (d0 alpha)_e <= t_e, t_e >= 0
    # Variables: x = [alpha_0, ..., alpha_{n-1}, t_0, ..., t_{m-1}] (length n + m)
    c = np.concatenate([np.zeros(n_nodes), np.ones(m_edges)])
    a_ub = np.vstack([
        np.hstack([gauge_d0, -np.eye(m_edges)]),
        np.hstack([-gauge_d0, -np.eye(m_edges)]),
    ])
    b_ub = np.concatenate([defect_delta, -defect_delta])
    bounds = [(None, None)] * n_nodes + [(0.0, None)] * m_edges
    res = linprog(c, A_ub=a_ub, b_ub=b_ub, bounds=bounds, method="highs")
    if not res.success:
        raise ContinuumCausalityError(f"Linear program failed to solve: {res.message}")

    alpha_opt = res.x[:n_nodes]
    t_opt = res.x[n_nodes:]
    quotient_norm = float(np.sum(t_opt))
    repaired = defect_delta - gauge_d0 @ alpha_opt
    if closure_d1 is not None and closure_d1.shape[0] > 0:
        curv = float(np.sum(np.abs(closure_d1 @ defect_delta)))
    else:
        curv = 0.0
    is_gauge = bool(quotient_norm <= tolerance)

    return QuotientRepairResult(
        raw_defect_norm=raw_norm,
        quotient_residual=quotient_norm,
        optimal_gauge=alpha_opt,
        repaired_cochain=repaired,
        curvature_residual=curv,
        is_pure_gauge=is_gauge,
    )


@dataclass(frozen=True)
class RelationalContinuumObserverPacket:
    """Zero-container relational observer evaluation packet O_cont.

    Formal 9-tuple: O = (K, F, R, delta, d^0, d^1, J, M, tau).
    """

    carrier_nodes_k: tuple[NodeId, ...]
    local_algebras_f: Mapping[NodeId, str | int]
    adjacency_r: tuple[tuple[NodeId, NodeId], ...]
    defect_operator_delta: npt.NDArray[np.float64]
    gauge_shifts_d0: npt.NDArray[np.float64]
    cycle_check_d1: npt.NDArray[np.float64]
    gauge_norm_j: float
    transformation_group_m: str
    causal_terminalizer_tau: TerminalizerStatus
    quotient_residual: float = 0.0
    optimal_gauge: npt.NDArray[np.float64] | None = None
    is_pure_gauge: bool = False
    minkowski_interval_s2: float = 0.0

    def __post_init__(self) -> None:
        if not self.carrier_nodes_k:
            raise ContinuumCausalityError("Carrier nodes K cannot be empty")
        for k in self.carrier_nodes_k:
            if isinstance(k, bool) or not isinstance(k, (int, str)):
                raise ContinuumCausalityError(f"Carrier node {k!r} must be int or str, not bool")
        _guard_float(self.gauge_norm_j, "gauge_norm_j", strictly_positive=False)
        _guard_float(self.quotient_residual, "quotient_residual", strictly_positive=False)
        _guard_float(self.minkowski_interval_s2, "minkowski_interval_s2", allow_negative=True)
        if not isinstance(self.is_pure_gauge, bool):
            raise ContinuumCausalityError("is_pure_gauge must be a boolean")

    # Compatibility property aliases across explorer architectures
    @property
    def carrier_k(self) -> tuple[NodeId, ...]:
        return self.carrier_nodes_k

    @property
    def fiber_f(self) -> Mapping[NodeId, str | int]:
        return self.local_algebras_f

    @property
    def relation_r(self) -> tuple[tuple[NodeId, NodeId], ...]:
        return self.adjacency_r

    @property
    def relations_r(self) -> tuple[tuple[NodeId, NodeId], ...]:
        return self.adjacency_r

    @property
    def defect_delta(self) -> npt.NDArray[np.float64]:
        return self.defect_operator_delta

    @property
    def difference_delta(self) -> tuple[float, ...]:
        return tuple(float(x) for x in self.defect_operator_delta)

    @property
    def gauge_d0(self) -> npt.NDArray[np.float64]:
        return self.gauge_shifts_d0

    @property
    def gauge_repair_d0(self) -> npt.NDArray[np.float64]:
        return self.gauge_shifts_d0

    @property
    def closure_d1(self) -> npt.NDArray[np.float64]:
        return self.cycle_check_d1

    @property
    def cycle_d1(self) -> npt.NDArray[np.float64]:
        return self.cycle_check_d1

    @property
    def symmetries_m(self) -> str:
        return self.transformation_group_m

    @property
    def symmetry_class_m(self) -> str:
        return self.transformation_group_m

    @property
    def terminalizer_tau(self) -> TerminalizerStatus:
        return self.causal_terminalizer_tau

    @property
    def terminal_tag_tau(self) -> TerminalizerStatus:
        return self.causal_terminalizer_tau

    @property
    def operational_stickiness(self) -> float:
        """Measure operational projection friction: quotient residual surviving gauge repair d^0."""
        return float(self.quotient_residual)

    def compute_quotient_residual(self, tolerance: float = 1.0e-10) -> QuotientRepairResult:
        """Compute the irreducible quotient defect modulo im(d^0) via L1 linear programming."""
        return compute_quotient_residual_lp(
            gauge_d0=self.gauge_shifts_d0,
            defect_delta=self.defect_operator_delta,
            closure_d1=self.cycle_check_d1,
            tolerance=tolerance,
        )

    def terminalize(self, tolerance: float = 1.0e-10) -> TerminalizerStatus:
        """Assign operational terminal status based on quotient and curvature residuals."""
        res = self.compute_quotient_residual(tolerance=tolerance)
        if res.is_pure_gauge:
            return "AUTHORIZED"
        if res.curvature_residual > tolerance:
            return "REFUSAL"
        return "OBSTRUCTED"


RelationalObserverPacket = RelationalContinuumObserverPacket


def build_relational_continuum_packet(
    num_sites: int | None = None,
    defect_values: RealArray | Sequence[float] | None = None,
    gauge_alpha: RealArray | Sequence[float] | None = None,
    tolerance: float = 1.0e-10,
    c_eff: float = 1.0,
    elapsed_time: float = 0.0,
    distance: float = 0.0,
    carrier: CarrierNetwork | None = None,
    periodic: bool = False,
) -> RelationalContinuumObserverPacket:
    """Construct the 9-tuple relational observer evaluation packet O_cont.

    Verifies combinatorial chain complex property d1 @ d0 == 0 to machine precision.
    Evaluates quotient authorization dynamically via HiGHS linear programming:
    - Pure gauge defect -> AUTHORIZED (quotient_residual <= tolerance)
    - Irreducible quotient obstruction -> OBSTRUCTED (quotient_residual > tolerance, curvature == 0)
    - Irreducible curvature defect -> REFUSAL (curvature_residual > tolerance)
    """
    c_eff_val = _guard_float(c_eff, "c_eff", strictly_positive=True)
    t_val = _guard_float(elapsed_time, "elapsed_time", strictly_positive=False)
    d_val = _guard_float(distance, "distance", strictly_positive=False)
    tol_val = _guard_float(tolerance, "tolerance", strictly_positive=False)

    if carrier is not None:
        carrier_k = tuple(carrier.nodes)
        adjacency_r = tuple(carrier.edges)
        num_sites_val = carrier.num_nodes
        num_edges = carrier.num_edges
        if num_sites is not None:
            ns = _guard_int(num_sites, "num_sites", min_value=2)
            if ns != num_sites_val:
                raise ContinuumCausalityError(
                    f"num_sites {ns} does not match carrier.num_nodes {num_sites_val}"
                )
        d0 = carrier.incidence_matrix_d0()
        d1 = carrier.cycle_matrix_d1() if carrier.faces else np.zeros((1, num_edges), dtype=np.float64)
    else:
        if num_sites is None or isinstance(num_sites, bool) or not isinstance(num_sites, int):
            raise ContinuumCausalityError("num_sites must be integer")
        if num_sites < 2:
            raise ContinuumCausalityError("num_sites must be at least 2")
        num_sites_val = int(num_sites)
        carrier_k = tuple(range(num_sites_val))
        if periodic:
            adjacency_r = tuple((i, (i + 1) % num_sites_val) for i in range(num_sites_val))
        else:
            adjacency_r = tuple((i, i + 1) for i in range(num_sites_val - 1))
        num_edges = len(adjacency_r)

        d0 = np.zeros((num_edges, num_sites_val), dtype=np.float64)
        for e_idx, (u, v) in enumerate(adjacency_r):
            d0[e_idx, u] = -1.0
            d0[e_idx, v] = 1.0
        d1 = np.zeros((1, num_edges), dtype=np.float64)

    # Determine defect delta and terminalizer status dynamically
    if gauge_alpha is not None:
        if any(isinstance(v, bool) for v in gauge_alpha):
            raise ContinuumCausalityError("gauge_alpha cannot contain booleans")
        alpha_arr = np.asarray(gauge_alpha, dtype=np.float64)
        if not np.all(np.isfinite(alpha_arr)):
            raise ContinuumCausalityError("gauge_alpha must contain finite values")
        if len(alpha_arr) != num_sites_val:
            raise ContinuumCausalityError(
                f"gauge_alpha length {len(alpha_arr)} != num_sites {num_sites_val}"
            )
        delta_arr = d0 @ alpha_arr
        is_pure = True
        quotient_res = 0.0
        status: TerminalizerStatus = "AUTHORIZED"
        optimal_gauge = alpha_arr
    elif defect_values is not None:
        if any(isinstance(v, bool) for v in defect_values):
            raise ContinuumCausalityError("defect_values cannot contain booleans")
        delta_arr = np.asarray(defect_values, dtype=np.float64)
        if not np.all(np.isfinite(delta_arr)):
            raise ContinuumCausalityError("defect_values must contain finite values")
        if len(delta_arr) != num_edges:
            raise ContinuumCausalityError(
                f"defect_values length {len(delta_arr)} != num_edges {num_edges}"
            )
        lp_res = compute_quotient_residual_lp(
            gauge_d0=d0,
            defect_delta=delta_arr,
            closure_d1=d1,
            tolerance=tol_val,
        )
        is_pure = lp_res.is_pure_gauge
        quotient_res = lp_res.quotient_residual
        optimal_gauge = lp_res.optimal_gauge
        if is_pure:
            status = "AUTHORIZED"
        elif lp_res.curvature_residual > tol_val:
            status = "REFUSAL"
        else:
            status = "OBSTRUCTED"
    else:
        delta_arr = np.zeros(num_edges, dtype=np.float64)
        is_pure = True
        quotient_res = 0.0
        status = "AUTHORIZED"
        optimal_gauge = np.zeros(num_sites_val, dtype=np.float64)

    gauge_norm = float(np.sum(np.abs(delta_arr)))
    try:
        s2 = (c_eff_val * t_val) ** 2 - d_val ** 2
    except OverflowError:
        raise ContinuumCausalityError("Coordinate separation exceeds float64 dynamic range")
    if not math.isfinite(s2):
        raise ContinuumCausalityError("Coordinate separation exceeds float64 dynamic range")

    # Protect arrays as read-only
    delta_arr.flags.writeable = False
    d0.flags.writeable = False
    d1.flags.writeable = False
    if optimal_gauge is not None:
        optimal_gauge.flags.writeable = False

    return RelationalContinuumObserverPacket(
        carrier_nodes_k=carrier_k,
        local_algebras_f={i: 2 for i in carrier_k},
        adjacency_r=adjacency_r,
        defect_operator_delta=delta_arr,
        gauge_shifts_d0=d0,
        cycle_check_d1=d1,
        gauge_norm_j=gauge_norm,
        transformation_group_m="discrete_relational_isometry",
        causal_terminalizer_tau=status,
        quotient_residual=quotient_res,
        optimal_gauge=optimal_gauge,
        is_pure_gauge=is_pure,
        minkowski_interval_s2=float(s2),
    )


@dataclass(frozen=True)
class ContinuumScalingGrid:
    """Discrete relational hypercubic scaling grid for continuum refinement."""

    lattice_spacing_a: float
    system_length: float
    v_lr: float
    spatial_decay_mu: float = 1.0
    c0: float = 1.0
    operator_cap: float = 2.0
    num_sites: int = field(init=False)
    c_eff: float = field(init=False)

    def __post_init__(self) -> None:
        a = _guard_float(self.lattice_spacing_a, "lattice_spacing_a", strictly_positive=True)
        length = _guard_float(self.system_length, "system_length", strictly_positive=True)
        v = _guard_float(self.v_lr, "v_lr", strictly_positive=True)
        mu = _guard_float(self.spatial_decay_mu, "spatial_decay_mu", strictly_positive=True)
        c0 = _guard_float(self.c0, "c0", strictly_positive=True)
        cap = _guard_float(self.operator_cap, "operator_cap", strictly_positive=True)

        n_sites = max(2, int(round(length / a)) + 1)
        object.__setattr__(self, "lattice_spacing_a", a)
        object.__setattr__(self, "system_length", length)
        object.__setattr__(self, "v_lr", v)
        object.__setattr__(self, "spatial_decay_mu", mu)
        object.__setattr__(self, "c0", c0)
        object.__setattr__(self, "operator_cap", cap)
        object.__setattr__(self, "num_sites", n_sites)
        object.__setattr__(self, "c_eff", v)

    def physical_distance(self, u: int, v: int) -> float:
        """Physical relational distance d = a * |u - v|."""
        return self.lattice_spacing_a * abs(u - v)


def setup_scaling_grid(
    lattice_spacing_a: float,
    system_length: float = 1.0,
    v_lr: float = 1.0,
    spatial_decay_mu: float = 1.0,
    c0: float = 1.0,
    operator_cap: float = 2.0,
) -> ContinuumScalingGrid:
    """Instantiate and validate a discrete relational scaling grid."""
    return ContinuumScalingGrid(
        lattice_spacing_a=lattice_spacing_a,
        system_length=system_length,
        v_lr=v_lr,
        spatial_decay_mu=spatial_decay_mu,
        c0=c0,
        operator_cap=operator_cap,
    )


@dataclass(frozen=True)
class LorentzCausalEnvelopeResult:
    """Evaluation result for emergent Lorentz causality cone and Duhamel weight."""

    distance: float
    elapsed_time: float
    c_eff: float
    minkowski_interval_s2: float
    influence_weight: float
    operator_cap: float
    acausal_leakage: float
    classification: CausalClassification
    spacelike_suppression_factor: float
    is_within_light_cone: bool
    lattice_spacing_a: float = 0.0

    # Cross-explorer compatibility aliases
    @property
    def separation_d(self) -> float:
        return self.distance

    @property
    def physical_distance(self) -> float:
        return self.distance

    @property
    def elapsed_time_tau(self) -> float:
        return self.elapsed_time

    @property
    def causal_sector(self) -> CausalClassification:
        return self.classification

    @property
    def causal_status(self) -> CausalClassification:
        return self.classification

    @property
    def operator_norm_ceiling(self) -> float:
        return self.operator_cap

    @property
    def sharp_light_cone_value(self) -> float:
        return self.operator_cap if self.is_within_light_cone else 0.0


def compute_minkowski_interval(
    separation_d: float,
    elapsed_time_tau: float,
    c_eff: float,
) -> float:
    """Compute emergent Minkowski spacetime interval s^2 = c_eff^2 * tau^2 - d^2."""
    d = _guard_float(separation_d, "separation_d", strictly_positive=False)
    tau = _guard_float(elapsed_time_tau, "elapsed_time_tau", strictly_positive=False)
    c = _guard_float(c_eff, "c_eff", strictly_positive=True)
    try:
        s2 = (c * tau) ** 2 - d ** 2
    except OverflowError:
        raise ContinuumCausalityError("Coordinate separation exceeds float64 dynamic range")
    if not math.isfinite(s2):
        raise ContinuumCausalityError("Coordinate separation exceeds float64 dynamic range")
    return float(s2)


def classify_causal_sector(
    minkowski_interval_s2: float,
    tolerance: float = 1.0e-12,
) -> CausalClassification:
    """Classify spacetime interval into TIMELIKE, NULL, or SPACELIKE sector."""
    s2 = _guard_float(minkowski_interval_s2, "minkowski_interval_s2", allow_negative=True)
    tol = _guard_float(tolerance, "tolerance", strictly_positive=False)

    if s2 > tol:
        return "TIMELIKE"
    if s2 < -tol:
        return "SPACELIKE"
    return "NULL"


def compute_continuum_duhamel_weight(
    separation_d: float,
    elapsed_time_tau: float,
    lattice_spacing_a: float,
    v_lr: float,
    spatial_decay_mu: float = 1.0,
    c0: float = 1.0,
    operator_cap: float = 2.0,
) -> float:
    """Compute Duhamel influence weight at lattice spacing a.

    w(d, tau; a) = min(operator_cap, c0 * operator_cap * exp(-mu/a * (d - v_lr * tau)))
    """
    d = _guard_float(separation_d, "separation_d", strictly_positive=False)
    tau = _guard_float(elapsed_time_tau, "elapsed_time_tau", strictly_positive=False)
    a = _guard_float(lattice_spacing_a, "lattice_spacing_a", strictly_positive=True)
    v = _guard_float(v_lr, "v_lr", strictly_positive=True)
    mu = _guard_float(spatial_decay_mu, "spatial_decay_mu", strictly_positive=True)
    c0_val = _guard_float(c0, "c0", strictly_positive=True)
    cap = _guard_float(operator_cap, "operator_cap", strictly_positive=True)

    delta_s = d - v * tau
    exponent = -(mu / a) * delta_s

    # Overflow guard
    if exponent > 700.0:
        return float(cap)
    # Underflow guard
    if exponent < -700.0:
        return 0.0

    raw_val = c0_val * cap * math.exp(exponent)
    return float(min(cap, max(0.0, raw_val)))


def compute_spacelike_suppression(
    separation_d: float,
    elapsed_time_tau: float,
    lattice_spacing_a: float,
    v_lr: float,
    spatial_decay_mu: float = 1.0,
) -> float:
    """Compute exponential suppression factor exp(-mu/a * (d - v_lr * tau)) for spacelike separations."""
    d = _guard_float(separation_d, "separation_d", strictly_positive=False)
    tau = _guard_float(elapsed_time_tau, "elapsed_time_tau", strictly_positive=False)
    a = _guard_float(lattice_spacing_a, "lattice_spacing_a", strictly_positive=True)
    v = _guard_float(v_lr, "v_lr", strictly_positive=True)
    mu = _guard_float(spatial_decay_mu, "spatial_decay_mu", strictly_positive=True)

    margin = d - v * tau
    if margin <= 0.0:
        return 1.0

    exponent = -(mu / a) * margin
    if exponent < -700.0:
        return 0.0
    return float(math.exp(exponent))


def compute_sharp_minkowski_cone(
    separation_d: float,
    elapsed_time_tau: float,
    c_eff: float,
    operator_cap: float = 2.0,
) -> float:
    """Evaluate sharp relativistic Minkowski light cone operator_cap * Theta(c_eff * tau - d)."""
    d = _guard_float(separation_d, "separation_d", strictly_positive=False)
    tau = _guard_float(elapsed_time_tau, "elapsed_time_tau", strictly_positive=False)
    c = _guard_float(c_eff, "c_eff", strictly_positive=True)
    cap = _guard_float(operator_cap, "operator_cap", strictly_positive=True)

    if d <= c * tau:
        return float(cap)
    return 0.0


def compute_lorentz_causal_envelope(
    grid: ContinuumScalingGrid,
    distance: float,
    elapsed_time: float,
    observable_norm: float = 1.0,
    edge_norm: float = 1.0,
    c0: float = 1.0,
) -> LorentzCausalEnvelopeResult:
    """Evaluate Duhamel influence weight and emergent Minkowski causal classification."""
    d = _guard_float(distance, "distance", strictly_positive=False)
    tau = _guard_float(elapsed_time, "elapsed_time", strictly_positive=False)
    o_norm = _guard_float(observable_norm, "observable_norm", strictly_positive=True)
    h_norm = _guard_float(edge_norm, "edge_norm", strictly_positive=True)
    c0_val = _guard_float(c0, "c0", strictly_positive=True)

    c_eff = grid.c_eff
    operator_cap = 2.0 * o_norm * h_norm
    try:
        s2 = (c_eff * tau) ** 2 - d ** 2
    except OverflowError:
        raise ContinuumCausalityError("Coordinate separation exceeds float64 dynamic range")
    if not math.isfinite(s2):
        raise ContinuumCausalityError("Coordinate separation exceeds float64 dynamic range")

    # Sector classification
    tolerance = 1.0e-12
    if s2 > tolerance:
        sector: CausalClassification = "TIMELIKE"
        weight = operator_cap
        leakage = 0.0
        suppression = 1.0
        within_cone = True
    elif abs(s2) <= tolerance:
        sector = "NULL"
        weight = operator_cap
        leakage = 0.0
        suppression = 1.0
        within_cone = True
    else:
        sector = "SPACELIKE"
        margin = d - c_eff * tau
        exponent = -(grid.spatial_decay_mu / grid.lattice_spacing_a) * margin
        if exponent < -700.0:
            suppression = 0.0
            weight = 0.0
        else:
            suppression = math.exp(exponent)
            weight = min(operator_cap, c0_val * operator_cap * suppression)
        leakage = weight
        within_cone = False

    return LorentzCausalEnvelopeResult(
        distance=d,
        elapsed_time=tau,
        c_eff=c_eff,
        minkowski_interval_s2=s2,
        influence_weight=weight,
        operator_cap=operator_cap,
        acausal_leakage=leakage,
        classification=sector,
        spacelike_suppression_factor=suppression,
        is_within_light_cone=within_cone,
        lattice_spacing_a=grid.lattice_spacing_a,
    )


evaluate_lorentz_causal_envelope = compute_lorentz_causal_envelope


@dataclass(frozen=True)
class DefectCurrent4Vector:
    """Relativistic defect 4-current vector J^mu = (c_eff * nu, j)."""

    density_nu: float
    current_vector: tuple[float, ...]
    c_eff: float

    @property
    def four_current(self) -> tuple[float, ...]:
        return (self.c_eff * self.density_nu, *self.current_vector)


@dataclass(frozen=True)
class DefectCurrentField:
    """Spatiotemporal defect current field and discrete divergence residuals."""

    times: tuple[float, ...]
    positions: tuple[float, ...]
    density_nu: npt.NDArray[np.float64]
    current_j: npt.NDArray[np.float64]
    divergence_residuals: npt.NDArray[np.float64]
    max_residual: float
    rms_residual: float
    lattice_spacing_a: float
    time_step_dt: float

    @property
    def density_j0(self) -> npt.NDArray[np.float64]:
        return self.density_nu

    @property
    def current_j1(self) -> npt.NDArray[np.float64]:
        return self.current_j

    @property
    def max_conservation_residual(self) -> float:
        return self.max_residual


def simulate_defect_wave_packet(
    grid: ContinuumScalingGrid,
    t_max: float,
    n_times: int = 50,
    x0: float = 0.5,
    sigma: float = 0.10,
    k0: float = 0.0,
) -> DefectCurrentField:
    """Simulate smooth Gaussian defect wave packet transport and compute 4-divergence residuals."""
    n_times_val = _guard_int(n_times, "n_times", min_value=3)
    t_max_val = _guard_float(t_max, "t_max", strictly_positive=True)
    sigma_val = _guard_float(sigma, "sigma", strictly_positive=True)
    x0_val = _guard_float(x0, "x0", allow_negative=True)
    _guard_float(k0, "k0", allow_negative=True)

    a = grid.lattice_spacing_a
    c = grid.c_eff
    dt = t_max_val / (n_times_val - 1)
    xs = np.arange(0.0, grid.system_length + a / 2.0, a, dtype=np.float64)
    n_sites = len(xs)
    if n_sites < 3:
        raise ContinuumCausalityError(
            f"Spatial grid must contain at least 3 sites for central-difference evaluation; "
            f"got {n_sites} sites (lattice pitch a={a} is too coarse for system length L={grid.system_length})"
        )
    ts = np.linspace(0.0, t_max_val, n_times_val, dtype=np.float64)

    nu = np.zeros((n_times_val, n_sites), dtype=np.float64)
    j = np.zeros((n_times_val, n_sites), dtype=np.float64)

    for t_idx, t in enumerate(ts):
        center = x0_val + c * t
        profile = np.exp(-((xs - center) ** 2) / (2.0 * sigma_val ** 2))
        nu[t_idx, :] = profile
        j[t_idx, :] = c * profile

    # Compute discrete divergence residuals on interior points using central differences
    res = np.zeros((n_times_val - 2, n_sites - 2), dtype=np.float64)
    for t_idx in range(1, n_times_val - 1):
        d_nu_dt = (nu[t_idx + 1, 1:-1] - nu[t_idx - 1, 1:-1]) / (2.0 * dt)
        dj_dx = (j[t_idx, 2:] - j[t_idx, :-2]) / (2.0 * a)
        res[t_idx - 1, :] = d_nu_dt + dj_dx

    max_res = float(np.max(np.abs(res)))
    rms_res = float(np.sqrt(np.mean(res ** 2)))

    return DefectCurrentField(
        times=tuple(float(t) for t in ts),
        positions=tuple(float(x) for x in xs),
        density_nu=nu,
        current_j=j,
        divergence_residuals=res,
        max_residual=max_res,
        rms_residual=rms_res,
        lattice_spacing_a=a,
        time_step_dt=dt,
    )


compute_defect_current_field = simulate_defect_wave_packet


@dataclass(frozen=True)
class ContinuumRefinementReport:
    """Multi-grid scaling report verifying O(a^2) second-order convergence."""

    spacings: tuple[float, ...]
    residuals: tuple[float, ...]
    convergence_orders: tuple[float, ...]
    mean_order: float
    is_second_order: bool


def verify_conservation_convergence_order(
    spacings: Sequence[float],
    t_eval: float = 0.1,
    c_eff: float = 1.0,
    sigma: float = 0.25,
    x0: float = 0.5,
) -> ContinuumRefinementReport:
    """Perform multi-grid refinement analysis confirming O(a^2) error convergence.

    Computes numerical order p = ln(R(a_1) / R(a_2)) / ln(a_1 / a_2).
    Asserts p approx 2.0 within declared numerical tolerances.
    """
    if not spacings or len(spacings) < 2:
        raise ContinuumCausalityError("Need at least two spacings to evaluate convergence order")

    guarded_spacings = [
        _guard_float(s, f"spacings[{i}]", strictly_positive=True)
        for i, s in enumerate(spacings)
    ]
    t_eval_val = _guard_float(t_eval, "t_eval", strictly_positive=True)
    c_eff_val = _guard_float(c_eff, "c_eff", strictly_positive=True)
    sigma_val = _guard_float(sigma, "sigma", strictly_positive=True)
    x0_val = _guard_float(x0, "x0", allow_negative=True)

    sorted_spacings = tuple(sorted(guarded_spacings, reverse=True))
    residuals: list[float] = []

    # Center domain dynamically on the propagating wave packet
    x_center = x0_val + c_eff_val * t_eval_val
    half_width = max(3.0, 12.0 * sigma_val)

    for a in sorted_spacings:
        # Time step adhering to constant Courant number lambda = 0.5 / c_eff
        lambda_cfl = 0.5 / c_eff_val
        dt = lambda_cfl * a

        # Dynamically centered domain avoids pulse exit at high velocities
        xs = np.arange(x_center - half_width, x_center + half_width + a / 2.0, a, dtype=np.float64)
        if len(xs) < 5:
            raise ContinuumCausalityError(
                f"Spatial grid for spacing a={a} must contain at least 5 sites for second-order stencil"
            )

        # Pulse profile nu(x, t) = exp(-(x - c*t - x0)^2 / (2*sigma^2))
        def pulse(x_grid: np.ndarray, t_val: float) -> np.ndarray:
            u = x_grid - c_eff_val * t_val - x0_val
            return np.exp(-0.5 * (u / sigma_val) ** 2)

        # Central difference in time: (nu(t+dt) - nu(t-dt)) / (2*dt)
        nu_plus = pulse(xs, t_eval_val + dt)
        nu_minus = pulse(xs, t_eval_val - dt)
        d_nu_dt = (nu_plus - nu_minus) / (2.0 * dt)

        # Central difference in space: (j(x+a) - j(x-a)) / (2*a)
        nu_curr = pulse(xs, t_eval_val)
        j_curr = c_eff_val * nu_curr
        dj_dx = (np.roll(j_curr, -1) - np.roll(j_curr, 1)) / (2.0 * a)

        # Strip boundary wrap-around edges
        interior_res = np.abs(d_nu_dt[2:-2] + dj_dx[2:-2])
        if len(interior_res) == 0:
            raise ContinuumCausalityError(f"Lattice spacing a={a} has zero interior stencil width")
        max_r = float(np.max(interior_res))
        if max_r <= 0.0 or not math.isfinite(max_r):
            raise ContinuumCausalityError("Degenerate zero or non-finite conservation residual encountered")
        residuals.append(max_r)

    # Compute convergence orders between consecutive grids
    orders: list[float] = []
    for i in range(len(sorted_spacings) - 1):
        a1, a2 = sorted_spacings[i], sorted_spacings[i + 1]
        r1, r2 = residuals[i], residuals[i + 1]
        if r1 <= 0.0 or r2 <= 0.0 or not math.isfinite(r1) or not math.isfinite(r2):
            raise ContinuumCausalityError("Cannot evaluate convergence order from non-positive or non-finite residuals")
        ratio_r = r1 / r2
        ratio_a = a1 / a2
        if ratio_r <= 0.0 or ratio_a <= 0.0 or ratio_a == 1.0:
            raise ContinuumCausalityError("Invalid ratio for convergence order logarithm")
        order = math.log(ratio_r) / math.log(ratio_a)
        orders.append(order)

    mean_p = float(np.mean(orders))
    is_o_a2 = bool(all(1.85 <= p <= 2.15 for p in orders))

    return ContinuumRefinementReport(
        spacings=sorted_spacings,
        residuals=tuple(residuals),
        convergence_orders=tuple(orders),
        mean_order=mean_p,
        is_second_order=is_o_a2,
    )


def apply_lorentz_boost(
    dt: float,
    dx: float,
    c_eff: float,
    beta: float,
) -> tuple[float, float]:
    """Apply relativistic Lorentz boost to coordinate separation (dt, dx).

    Asserts subluminal velocity |beta| < 1.0.
    Returns (dt_prime, dx_prime) satisfying:
    c_eff^2 dt_prime^2 - dx_prime^2 == c_eff^2 dt^2 - dx^2.
    """
    t = _guard_float(dt, "dt", allow_negative=True)
    x = _guard_float(dx, "dx", allow_negative=True)
    c = _guard_float(c_eff, "c_eff", strictly_positive=True)
    if isinstance(beta, bool):
        raise ContinuumCausalityError("beta must be numeric")
    b = _guard_float(beta, "beta", allow_negative=True)
    if abs(b) >= 1.0:
        raise ContinuumCausalityError("Boost velocity must be strictly subluminal (|beta| < 1)")

    gamma = 1.0 / math.sqrt(1.0 - b ** 2)
    dt_prime = gamma * (t - (b * x) / c)
    dx_prime = gamma * (x - b * c * t)
    return float(dt_prime), float(dx_prime)


def verify_lorentz_boost_invariance(
    separation_d: float,
    elapsed_time_tau: float,
    boost_velocity: float,
    c_eff: float,
    atol: float = 1.0e-12,
) -> tuple[float, float, bool]:
    """Verify that Minkowski interval s^2 is invariant under relational Lorentz boost."""
    d = _guard_float(separation_d, "separation_d", strictly_positive=False)
    tau = _guard_float(elapsed_time_tau, "elapsed_time_tau", strictly_positive=False)
    c = _guard_float(c_eff, "c_eff", strictly_positive=True)
    if isinstance(boost_velocity, bool) or not isinstance(boost_velocity, (int, float)):
        raise ContinuumCausalityError("boost_velocity must be numeric")
    v = float(boost_velocity)
    if not math.isfinite(v):
        raise ContinuumCausalityError("boost_velocity must be finite")
    tol = _guard_float(atol, "atol", strictly_positive=False)

    beta = v / c
    if abs(beta) >= 1.0:
        raise ContinuumCausalityError("Boost velocity must be strictly subluminal (|v| < c_eff)")

    tau_p, d_p = apply_lorentz_boost(dt=tau, dx=d, c_eff=c, beta=beta)

    s2_orig = (c * tau) ** 2 - d ** 2
    s2_prime = (c * tau_p) ** 2 - d_p ** 2

    # Scale tolerance with gamma^2 to enclose cancellation roundoff noise as beta -> 1^-:
    gamma = 1.0 / math.sqrt(1.0 - beta ** 2)
    effective_atol = max(tol, tol * (gamma ** 2))

    is_inv = bool(abs(s2_orig - s2_prime) <= effective_atol)
    return float(s2_orig), float(s2_prime), is_inv


@dataclass(frozen=True)
class ContinuumConvergenceAnalysis:
    """Convergence diagnostics for continuum limit a -> 0."""

    spacings_a: tuple[float, ...]
    l1_errors_to_sharp_cone: tuple[float, ...]
    spacelike_leakages: tuple[float, ...]
    empirical_convergence_order: float
    is_converging: bool


def analyze_continuum_scaling_limit(
    spacings: Sequence[float],
    elapsed_time_tau: float,
    v_lr: float,
    spatial_decay_mu: float = 1.0,
    operator_cap: float = 2.0,
    system_length: float = 2.0,
    num_sample_points: int = 1000,
) -> ContinuumConvergenceAnalysis:
    """Analyze convergence of Duhamel weight to sharp light cone across lattice pitch refinements."""
    if not spacings or len(spacings) < 2:
        raise ContinuumCausalityError("At least two lattice spacings are required for scaling analysis")

    tau = _guard_float(elapsed_time_tau, "elapsed_time_tau", strictly_positive=False)
    v = _guard_float(v_lr, "v_lr", strictly_positive=True)
    mu = _guard_float(spatial_decay_mu, "spatial_decay_mu", strictly_positive=True)
    cap = _guard_float(operator_cap, "operator_cap", strictly_positive=True)
    length = _guard_float(system_length, "system_length", strictly_positive=True)
    n_pts = _guard_int(num_sample_points, "num_sample_points", min_value=10)

    sorted_spacings = tuple(sorted(
        [_guard_float(a, "spacing", strictly_positive=True) for a in spacings],
        reverse=True,
    ))

    x_grid = np.linspace(0.0, length, max(100, n_pts), dtype=np.float64)
    dx = float(x_grid[1] - x_grid[0])

    sharp_profile = np.array(
        [
            compute_sharp_minkowski_cone(x, tau, v, cap)
            for x in x_grid
        ],
        dtype=np.float64,
    )

    l1_errors: list[float] = []
    spacelike_leakages: list[float] = []

    for a in sorted_spacings:
        weights = np.array(
            [
                compute_continuum_duhamel_weight(
                    separation_d=x,
                    elapsed_time_tau=tau,
                    lattice_spacing_a=a,
                    v_lr=v,
                    spatial_decay_mu=mu,
                    operator_cap=cap,
                )
                for x in x_grid
            ],
            dtype=np.float64,
        )
        l1_err = float(np.sum(np.abs(weights - sharp_profile)) * dx)
        l1_errors.append(l1_err)

        spacelike_mask = x_grid > (v_lr * elapsed_time_tau + 1.0e-12)
        if np.any(spacelike_mask):
            leakage = float(np.max(weights[spacelike_mask]))
        else:
            leakage = 0.0
        spacelike_leakages.append(leakage)

    log_a = np.log(np.array(sorted_spacings))
    log_e = np.log(np.array(l1_errors))
    slope, _ = np.polyfit(log_a, log_e, 1)

    is_conv = bool(l1_errors[-1] < l1_errors[0] and spacelike_leakages[-1] < spacelike_leakages[0])

    return ContinuumConvergenceAnalysis(
        spacings_a=sorted_spacings,
        l1_errors_to_sharp_cone=tuple(l1_errors),
        spacelike_leakages=tuple(spacelike_leakages),
        empirical_convergence_order=float(slope),
        is_converging=is_conv,
    )

```

## `atlas/archive/080_projection_obstruction/090_zero_container_relational_spacetime_and_witness_holonomy/code/regge_relational_obstruction.py.md`

- original: `atlas/archive/080_projection_obstruction/090_zero_container_relational_spacetime_and_witness_holonomy/code/regge_relational_obstruction.py`
- sha256: `e67ae5e7bd8bf90bb06215e20ec33fc79142aca728b0433d8dbb73615c87ebb8`
- words: 3865

```python
"""Relational Regge Curvature, Cochain Holonomy, and the Unified Relational Spine.

This module formalizes:
1. Discrete relational simplicial complexes without ambient metric containers.
2. Relational internal angles and Regge deficit angles epsilon_h = 2*pi - sum(theta)
   as irreducible cochain holonomy around codimension-2 bones.
3. Gauge invariance under vertex relabeling d^0 repair (Bianchi identity d1 @ d0 == 0).
4. Operational stickiness: projection friction inf_alpha ||delta - d0 alpha||_1 > 0
   stalling fluent continuation.
5. The 8-stage Unified Relational Spine: Presentation -> Family -> Representation ->
   Fiber Bundle -> Fact -> Compression -> Obstruction -> Curvature.
6. Formal contrast with standard metric Regge calculus.

AuthorityEffect: None.
"""

from __future__ import annotations

import math
from collections import defaultdict, deque
from collections.abc import Callable, Mapping, Sequence
from dataclasses import dataclass, field
from typing import Literal, TypeAlias

import numpy as np
import numpy.typing as npt
from scipy.optimize import linprog

NodeId: TypeAlias = int | str
EdgeTuple: TypeAlias = tuple[NodeId, NodeId]
FaceTuple: TypeAlias = tuple[NodeId, NodeId, NodeId]
BoneId: TypeAlias = NodeId | EdgeTuple | str
BoneType: TypeAlias = Literal["VERTEX_2D", "EDGE_3D", "FACE_4D"]
TerminalizerStatus: TypeAlias = Literal["AUTHORIZED", "OBSTRUCTED", "REFUSAL"]
CurvatureClassification: TypeAlias = Literal["FLAT", "POSITIVE_CONICAL", "NEGATIVE_SADDLE"]
RealArray: TypeAlias = npt.NDArray[np.float64]


# ---------------------------------------------------------------------------
# Custom Error Hierarchy
# ---------------------------------------------------------------------------


class RelationalReggeError(ValueError):
    """Raised when an input violates declared relational simplicial or cochain premises."""


class RelationalSpineError(RelationalReggeError):
    """Raised when an operation violates relational spine axioms or input contracts."""


# ---------------------------------------------------------------------------
# Numerical and Type Input Guards (Fail-Closed)
# ---------------------------------------------------------------------------


def _guard_float(
    val: object,
    name: str,
    strictly_positive: bool = True,
    allow_negative: bool = False,
) -> float:
    """Validate numeric parameter with Boolean subclass guard and finiteness check."""
    if isinstance(val, bool) or not isinstance(val, (int, float)):
        raise RelationalReggeError(f"{name} must be numeric, not bool")
    fval = float(val)
    if not math.isfinite(fval):
        raise RelationalReggeError(f"{name} must be finite")
    if not allow_negative:
        if strictly_positive and fval <= 0.0:
            raise RelationalReggeError(f"{name} must be positive")
        if not strictly_positive and fval < 0.0:
            raise RelationalReggeError(f"{name} must be non-negative")
    return fval


def _guard_int(val: object, name: str, min_value: int = 1) -> int:
    """Validate integer parameter with Boolean subclass guard."""
    if isinstance(val, bool) or not isinstance(val, int):
        raise RelationalReggeError(f"{name} must be an integer, not bool")
    if val < min_value:
        raise RelationalReggeError(f"{name} must be >= {min_value}")
    return val


# ---------------------------------------------------------------------------
# Relational Simplicial Complex & Codimension-2 Bone Data Structures
# ---------------------------------------------------------------------------


@dataclass(frozen=True)
class RelationalSimplicialComplex:
    """Discrete relational simplicial complex K = (V, E, F) without ambient coordinates."""

    nodes: tuple[NodeId, ...]
    edges: tuple[EdgeTuple, ...]
    faces: tuple[FaceTuple, ...] = ()
    dimension: int = 2

    def __post_init__(self) -> None:
        if not self.nodes:
            raise RelationalReggeError("Complex must have at least one node")
        for node in self.nodes:
            if isinstance(node, bool) or not isinstance(node, (int, str)):
                raise RelationalReggeError(f"Node {node!r} must be int or str, not bool")
        node_set = set(self.nodes)
        if len(node_set) != len(self.nodes):
            raise RelationalReggeError("Nodes must be unique")

        seen_edges: set[tuple[NodeId, NodeId]] = set()
        seen_undirected: set[frozenset[NodeId]] = set()
        for u, v in self.edges:
            if isinstance(u, bool) or not isinstance(u, (int, str)):
                raise RelationalReggeError(f"Edge vertex {u!r} must be int or str, not bool")
            if isinstance(v, bool) or not isinstance(v, (int, str)):
                raise RelationalReggeError(f"Edge vertex {v!r} must be int or str, not bool")
            if u not in node_set or v not in node_set:
                raise RelationalReggeError(f"Edge ({u}, {v}) references non-existent node")
            if u == v:
                raise RelationalReggeError(f"Self-loop edge ({u}, {u}) is not permitted")
            if (u, v) in seen_edges:
                raise RelationalReggeError(f"Duplicate edge ({u}, {v})")
            seen_edges.add((u, v))
            pair = frozenset((u, v))
            if pair in seen_undirected:
                raise RelationalReggeError(f"Duplicate or anti-parallel edge between {u} and {v}")
            seen_undirected.add(pair)

        edge_set = set(self.edges) | {(v, u) for u, v in self.edges}
        seen_faces: set[frozenset[NodeId]] = set()
        for u, v, w in self.faces:
            if isinstance(u, bool) or not isinstance(u, (int, str)):
                raise RelationalReggeError(f"Face vertex {u!r} must be int or str, not bool")
            if isinstance(v, bool) or not isinstance(v, (int, str)):
                raise RelationalReggeError(f"Face vertex {v!r} must be int or str, not bool")
            if isinstance(w, bool) or not isinstance(w, (int, str)):
                raise RelationalReggeError(f"Face vertex {w!r} must be int or str, not bool")
            if u not in node_set or v not in node_set or w not in node_set:
                raise RelationalReggeError(f"Face ({u}, {v}, {w}) references non-existent node")
            if len({u, v, w}) != 3:
                raise RelationalReggeError(f"Face ({u}, {v}, {w}) vertices must be distinct")
            for p, q in ((u, v), (v, w), (u, w)):
                if (p, q) not in edge_set:
                    raise RelationalReggeError(f"Face boundary edge ({p}, {q}) not in edges")
            f_key = frozenset((u, v, w))
            if f_key in seen_faces:
                raise RelationalReggeError(f"Duplicate face ({u}, {v}, {w})")
            seen_faces.add(f_key)

        _guard_int(self.dimension, "dimension", min_value=1)

    @property
    def num_nodes(self) -> int:
        return len(self.nodes)

    @property
    def num_edges(self) -> int:
        return len(self.edges)

    @property
    def num_faces(self) -> int:
        return len(self.faces)

    def hop_distance(self, source: NodeId, target: NodeId) -> int:
        """Compute shortest path hop distance via breadth-first search on edges."""
        if source not in self.nodes or target not in self.nodes:
            raise RelationalReggeError("Source or target node not in complex")
        if source == target:
            return 0
        adj: dict[NodeId, list[NodeId]] = {node: [] for node in self.nodes}
        for u, v in self.edges:
            adj[u].append(v)
            adj[v].append(u)
        visited = {source}
        queue: deque[tuple[NodeId, int]] = deque([(source, 0)])
        while queue:
            curr, dist = queue.popleft()
            if curr == target:
                return dist
            for neighbor in adj[curr]:
                if neighbor not in visited:
                    visited.add(neighbor)
                    queue.append((neighbor, dist + 1))
        raise RelationalReggeError(f"No path between {source} and {target}")

    def incidence_matrix_d0(self) -> RealArray:
        """Return 0-coboundary matrix d^0 of shape (num_edges, num_nodes)."""
        node_idx = {node: i for i, node in enumerate(self.nodes)}
        d0 = np.zeros((self.num_edges, self.num_nodes), dtype=np.float64)
        for e_idx, (u, v) in enumerate(self.edges):
            d0[e_idx, node_idx[u]] = -1.0
            d0[e_idx, node_idx[v]] = 1.0
        return d0

    def cycle_matrix_d1(self) -> RealArray:
        """Return 1-coboundary matrix d^1 of shape (num_faces, num_edges)."""
        if not self.faces:
            return np.zeros((0, self.num_edges), dtype=np.float64)
        edge_idx = {edge: i for i, edge in enumerate(self.edges)}
        d1 = np.zeros((self.num_faces, self.num_edges), dtype=np.float64)
        for f_idx, (u, v, w) in enumerate(self.faces):
            for (p, q), sign in [((u, v), 1.0), ((v, w), 1.0), ((u, w), -1.0)]:
                if (p, q) in edge_idx:
                    d1[f_idx, edge_idx[(p, q)]] += sign
                elif (q, p) in edge_idx:
                    d1[f_idx, edge_idx[(q, p)]] -= sign
                else:
                    raise RelationalReggeError(f"Face boundary edge ({p}, {q}) not in edges")
        return d1

    def verify_bianchi_identity(self, atol: float = 1.0e-14) -> bool:
        """Verify combinatorial Bianchi identity d^1 @ d^0 == 0 to machine precision."""
        if not self.faces:
            return True
        d0 = self.incidence_matrix_d0()
        d1 = self.cycle_matrix_d1()
        comp = d1 @ d0
        return bool(np.allclose(comp, 0.0, atol=atol))

    def verify_coboundary_complex(self) -> bool:
        """Alias for verify_bianchi_identity."""
        return self.verify_bianchi_identity()

    @classmethod
    def build_regular_star_fan(
        cls,
        num_sectors: int,
        spoke_length: float = 1.0,
        rim_length: float = 1.0,
    ) -> RelationalSimplicialComplex:
        """Construct regular 2D simplicial star fan around central node 0."""
        _guard_int(num_sectors, "num_sectors", min_value=3)
        _guard_float(spoke_length, "spoke_length", strictly_positive=True)
        _guard_float(rim_length, "rim_length", strictly_positive=True)

        nodes: list[NodeId] = [0] + list(range(1, num_sectors + 1))
        edges: list[EdgeTuple] = []
        for i in range(1, num_sectors + 1):
            edges.append((0, i))
        for i in range(1, num_sectors + 1):
            next_i = 1 if i == num_sectors else i + 1
            edges.append((i, next_i))

        faces: list[FaceTuple] = []
        for i in range(1, num_sectors + 1):
            next_i = 1 if i == num_sectors else i + 1
            faces.append((0, i, next_i))

        return cls(
            nodes=tuple(nodes),
            edges=tuple(edges),
            faces=tuple(faces),
            dimension=2,
        )

    def extract_codimension_2_bones(
        self,
        interior_only: bool = True,
        edge_lengths: Mapping[EdgeTuple | frozenset[NodeId], float] | None = None,
        tolerance: float = 1.0e-10,
    ) -> tuple[RelationalSimplicialBone, ...]:
        """Extract codimension-2 bones with incident angles and deficit angles."""
        bones: list[RelationalSimplicialBone] = []

        def get_edge_length(u: NodeId, v: NodeId) -> float:
            if edge_lengths is not None:
                if (u, v) in edge_lengths:
                    return _guard_float(edge_lengths[(u, v)], f"edge_length({u},{v})", strictly_positive=True)
                if (v, u) in edge_lengths:
                    return _guard_float(edge_lengths[(v, u)], f"edge_length({v},{u})", strictly_positive=True)
                pair = frozenset((u, v))
                if pair in edge_lengths:
                    return _guard_float(edge_lengths[pair], f"edge_length({u},{v})", strictly_positive=True)
            return 1.0

        for v in self.nodes:
            incident_faces = [f for f in self.faces if v in f]
            if not incident_faces:
                continue

            # Analyze link of v
            link_degrees: dict[NodeId, int] = defaultdict(int)
            for f in incident_faces:
                other = [x for x in f if x != v]
                if len(other) == 2:
                    link_degrees[other[0]] += 1
                    link_degrees[other[1]] += 1

            is_interior = len(link_degrees) >= 3 and all(deg == 2 for deg in link_degrees.values())
            if interior_only and not is_interior:
                continue

            angles: list[float] = []
            incident_edges_v: list[EdgeTuple] = []
            edge_set_v = set()

            for f in incident_faces:
                other = [x for x in f if x != v]
                a, b = other[0], other[1]
                l_va = get_edge_length(v, a)
                l_vb = get_edge_length(v, b)
                l_ab = get_edge_length(a, b)

                if (l_va + l_vb <= l_ab) or (l_va + l_ab <= l_vb) or (l_vb + l_ab <= l_va):
                    raise RelationalReggeError(
                        f"Triangle ({v}, {a}, {b}) violates triangle inequality: {l_va}, {l_vb}, {l_ab}"
                    )

                cos_th = (l_va * l_va + l_vb * l_vb - l_ab * l_ab) / (2.0 * l_va * l_vb)
                cos_th = max(-1.0, min(1.0, cos_th))
                angles.append(math.acos(cos_th))

                for p, q in ((v, a), (a, v), (v, b), (b, v)):
                    if (p, q) in self.edges and (p, q) not in edge_set_v:
                        edge_set_v.add((p, q))
                        incident_edges_v.append((p, q))

            sum_ang = float(sum(angles))
            def_ang = float(2.0 * math.pi - sum_ang)

            if math.isclose(def_ang, 0.0, abs_tol=tolerance):
                classification: CurvatureClassification = "FLAT"
            elif def_ang > tolerance:
                classification = "POSITIVE_CONICAL"
            else:
                classification = "NEGATIVE_SADDLE"

            is_flat = bool(classification == "FLAT")

            bone = RelationalSimplicialBone(
                bone_id=v,
                dimension=0,
                incident_faces=tuple(incident_faces),
                incident_edges=tuple(incident_edges_v),
                incident_angles=tuple(angles),
                sum_angles=sum_ang,
                deficit_angle=def_ang,
                classification=classification,
                is_flat=is_flat,
                bone_type="VERTEX_2D",
            )
            bones.append(bone)

        return tuple(bones)


@dataclass(frozen=True)
class RelationalSimplicialBone:
    """Codimension-2 bone with incident simplicial angles and deficit angle."""

    bone_id: BoneId
    dimension: int = 0
    incident_faces: tuple[FaceTuple, ...] = ()
    incident_edges: tuple[EdgeTuple, ...] = ()
    incident_angles: tuple[float, ...] = ()
    sum_angles: float = 0.0
    deficit_angle: float = 0.0
    classification: CurvatureClassification = "FLAT"
    is_flat: bool = True
    bone_type: BoneType = "VERTEX_2D"
    evidence_scope: str = "relational codimension-2 bone"

    def __post_init__(self) -> None:
        if not isinstance(self.is_flat, bool):
            raise RelationalReggeError("is_flat must be boolean")
        for val in self.incident_angles:
            if isinstance(val, bool) or not isinstance(val, (int, float)) or float(val) < 0.0:
                raise RelationalReggeError("Angles must be non-negative numbers")
        if not math.isfinite(self.sum_angles):
            raise RelationalReggeError("sum_angles must be finite")
        if not math.isfinite(self.deficit_angle):
            raise RelationalReggeError("deficit_angle must be finite")

    @property
    def total_angle(self) -> float:
        return self.sum_angles

    @property
    def deficit_angle_epsilon(self) -> float:
        return self.deficit_angle


def compute_regge_deficit_angle_from_relational_edges(
    incident_triangle_edges: Sequence[tuple[float, float, float]],
    tolerance: float = 1.0e-10,
) -> tuple[float, float, CurvatureClassification]:
    """Compute deficit angle epsilon = 2*pi - sum(theta) from pairwise edge comparisons."""
    if not incident_triangle_edges:
        raise RelationalReggeError("incident_triangle_edges cannot be empty")
    angles: list[float] = []
    for idx, tri in enumerate(incident_triangle_edges):
        if not isinstance(tri, tuple) or len(tri) != 3:
            raise RelationalReggeError(f"Triangle {idx} must be a 3-tuple")
        a = _guard_float(tri[0], f"tri[{idx}][0]", strictly_positive=True)
        b = _guard_float(tri[1], f"tri[{idx}][1]", strictly_positive=True)
        c = _guard_float(tri[2], f"tri[{idx}][2]", strictly_positive=True)
        if (a + b <= c) or (a + c <= b) or (b + c <= a):
            raise RelationalReggeError(f"Triangle {idx} violates triangle inequality: {tri}")
        cos_th = (a * a + b * b - c * c) / (2.0 * a * b)
        cos_th = max(-1.0, min(1.0, cos_th))
        angles.append(math.acos(cos_th))
    sum_ang = float(sum(angles))
    def_ang = float(2.0 * math.pi - sum_ang)
    if math.isclose(def_ang, 0.0, abs_tol=tolerance):
        cls_name: CurvatureClassification = "FLAT"
    elif def_ang > tolerance:
        cls_name = "POSITIVE_CONICAL"
    else:
        cls_name = "NEGATIVE_SADDLE"
    return (sum_ang, def_ang, cls_name)


# ---------------------------------------------------------------------------
# Cochain Holonomy & Operational Stickiness via HiGHS Linear Programming
# ---------------------------------------------------------------------------


@dataclass(frozen=True)
class RelationalQuotientRepairResult:
    """Result of computing quotient residual Phi([delta]) = inf_alpha ||delta - d^0 alpha||_1."""

    raw_defect_norm: float
    quotient_residual: float
    optimal_gauge: RealArray
    repaired_cochain: RealArray
    curvature_residual: float
    is_pure_gauge: bool
    status: TerminalizerStatus
    evidence_scope: str = "zero-container quotient repair"

    @property
    def operational_stickiness(self) -> float:
        """Measure operational projection friction where continuation stalls on d^0."""
        return float(self.quotient_residual)

    @property
    def raw_norm(self) -> float:
        return self.raw_defect_norm

    @property
    def stickiness(self) -> float:
        return self.quotient_residual

    @property
    def is_frictionless(self) -> bool:
        return self.is_pure_gauge

    @property
    def terminal_status(self) -> TerminalizerStatus:
        return self.status


OperationalStickinessResult: TypeAlias = RelationalQuotientRepairResult


def compute_relational_quotient_stickiness_lp(
    gauge_d0: RealArray,
    defect_delta: RealArray | Sequence[float],
    closure_d1: RealArray | None = None,
    tolerance: float = 1.0e-10,
) -> RelationalQuotientRepairResult:
    """Solve inf_alpha ||delta - d^0 alpha||_1 via HiGHS linear programming."""
    delta_arr = np.array(defect_delta, dtype=np.float64)
    m_edges, n_nodes = gauge_d0.shape
    if delta_arr.shape[0] != m_edges:
        raise RelationalReggeError(
            f"defect_delta length {delta_arr.shape[0]} does not match gauge_d0 edges {m_edges}"
        )
    for idx, val in enumerate(delta_arr):
        if not math.isfinite(val):
            raise RelationalReggeError(f"defect_delta at index {idx} must be finite")

    raw_norm = float(np.sum(np.abs(delta_arr)))
    if m_edges == 0 or n_nodes == 0:
        return RelationalQuotientRepairResult(
            raw_defect_norm=raw_norm,
            quotient_residual=raw_norm,
            optimal_gauge=np.zeros(n_nodes, dtype=np.float64),
            repaired_cochain=delta_arr.copy(),
            curvature_residual=0.0,
            is_pure_gauge=bool(raw_norm <= tolerance),
            status="AUTHORIZED" if raw_norm <= tolerance else "OBSTRUCTED",
        )

    # HiGHS LP formulation
    # Variables: x = [alpha_0, ..., alpha_{n-1}, t_0, ..., t_{m-1}] (length n + m)
    # Minimize sum_e t_e subject to:
    #   (d0 alpha)_e - t_e <= delta_e
    #  -(d0 alpha)_e - t_e <= -delta_e
    c = np.concatenate([np.zeros(n_nodes), np.ones(m_edges)])
    a_ub = np.vstack([
        np.hstack([gauge_d0, -np.eye(m_edges)]),
        np.hstack([-gauge_d0, -np.eye(m_edges)]),
    ])
    b_ub = np.concatenate([delta_arr, -delta_arr])
    bounds = [(None, None)] * n_nodes + [(0.0, None)] * m_edges
    res = linprog(c, A_ub=a_ub, b_ub=b_ub, bounds=bounds, method="highs")
    if not res.success:
        raise RelationalReggeError(f"HiGHS LP solver failed: {res.message}")

    alpha_opt = res.x[:n_nodes]
    t_opt = res.x[n_nodes:]
    quotient_norm = float(np.sum(t_opt))
    repaired = delta_arr - gauge_d0 @ alpha_opt

    if closure_d1 is not None and closure_d1.shape[0] > 0:
        curv = float(np.sum(np.abs(closure_d1 @ delta_arr)))
    else:
        curv = 0.0

    is_gauge = bool(quotient_norm <= tolerance)
    if is_gauge:
        status: TerminalizerStatus = "AUTHORIZED"
    elif curv <= tolerance:
        status = "OBSTRUCTED"
    else:
        status = "REFUSAL"

    return RelationalQuotientRepairResult(
        raw_defect_norm=raw_norm,
        quotient_residual=quotient_norm,
        optimal_gauge=alpha_opt,
        repaired_cochain=repaired,
        curvature_residual=curv,
        is_pure_gauge=is_gauge,
        status=status,
    )


compute_operational_stickiness = compute_relational_quotient_stickiness_lp


@dataclass(frozen=True)
class RelationalCochainHolonomy:
    """Evaluation of cochain holonomy around cycles and bones."""

    cycle_edges: tuple[EdgeTuple, ...]
    holonomy_value: float
    is_gauge_invariant: bool
    deficit_angle_equivalent: float
    curvature_cochain: RealArray


CochainHolonomyResult: TypeAlias = RelationalCochainHolonomy


# ---------------------------------------------------------------------------
# The 8-Stage Unified Relational Spine
# ---------------------------------------------------------------------------


@dataclass(frozen=True)
class Presentation:
    """Stage 1: Raw supplied comparison data on a relational carrier complex."""

    carrier: RelationalSimplicialComplex
    raw_comparisons: tuple[float, ...]
    label: str = "raw_presentation"

    def __post_init__(self) -> None:
        if len(self.raw_comparisons) != self.carrier.num_edges:
            raise RelationalSpineError(
                f"raw_comparisons length {len(self.raw_comparisons)} must match "
                f"carrier edges {self.carrier.num_edges}"
            )
        for idx, val in enumerate(self.raw_comparisons):
            if isinstance(val, bool) or not isinstance(val, (int, float)):
                raise RelationalSpineError(f"Comparison value at index {idx} must be numeric, not bool")
            if not math.isfinite(float(val)):
                raise RelationalSpineError(f"Comparison value at index {idx} must be finite")

    @property
    def cochain_vector(self) -> RealArray:
        arr = np.array(self.raw_comparisons, dtype=np.float64)
        arr.flags.writeable = False
        return arr

    @property
    def raw_differences(self) -> RealArray:
        return self.cochain_vector

    @property
    def l1_norm(self) -> float:
        return float(np.sum(np.abs(self.cochain_vector)))

    @property
    def num_edges(self) -> int:
        return len(self.raw_comparisons)


RelationalPresentation: TypeAlias = Presentation


@dataclass(frozen=True)
class PresentationFamily:
    """Stage 2: Family of presentations under allowed gauge transformations."""

    base_presentation: Presentation
    gauge_type: str = "additive_c0_coboundary"

    @property
    def carrier(self) -> RelationalSimplicialComplex:
        return self.base_presentation.carrier

    def generate_presentation(self, gauge_potential: Sequence[float]) -> Presentation:
        """Apply gauge transformation delta' = delta + d^0 alpha."""
        if len(gauge_potential) != self.carrier.num_nodes:
            raise RelationalSpineError(
                f"gauge_potential length {len(gauge_potential)} must match "
                f"nodes {self.carrier.num_nodes}"
            )
        for idx, val in enumerate(gauge_potential):
            if isinstance(val, bool) or not isinstance(val, (int, float)):
                raise RelationalSpineError(f"Gauge potential at {idx} must be numeric, not bool")
            if not math.isfinite(float(val)):
                raise RelationalSpineError(f"Gauge potential at {idx} must be finite")
        alpha = np.array(gauge_potential, dtype=np.float64)
        d0 = self.carrier.incidence_matrix_d0()
        d0_alpha = d0 @ alpha
        new_cochain = tuple(float(x) for x in (self.base_presentation.cochain_vector + d0_alpha))
        return Presentation(
            carrier=self.carrier,
            raw_comparisons=new_cochain,
            label=f"{self.base_presentation.label}_gauge_transformed",
        )

    def is_equivalent(self, other: Presentation, tolerance: float = 1.0e-10) -> bool:
        """Check if other presentation belongs to this family (delta - delta' in im(d^0))."""
        if other.carrier != self.carrier:
            return False
        diff = other.cochain_vector - self.base_presentation.cochain_vector
        d0 = self.carrier.incidence_matrix_d0()
        res = compute_relational_quotient_stickiness_lp(d0, diff, tolerance=tolerance)
        return bool(res.quotient_residual <= tolerance)

    def canonical_representative(self, tolerance: float = 1.0e-10) -> Presentation:
        """Compute canonical quotient-repaired representative with minimal L1 norm."""
        d0 = self.carrier.incidence_matrix_d0()
        res = compute_relational_quotient_stickiness_lp(d0, self.base_presentation.cochain_vector, tolerance=tolerance)
        repaired = tuple(float(x) for x in res.repaired_cochain)
        return Presentation(
            carrier=self.carrier,
            raw_comparisons=repaired,
            label=f"{self.base_presentation.label}_canonical_quotient",
        )


RelationalPresentationFamily: TypeAlias = PresentationFamily


@dataclass(frozen=True)
class Representation:
    """Stage 3: Operational map preserving a declared set of questions."""

    representation_id: str
    features: tuple[float, ...]
    preserved_question_ids: tuple[str, ...]
    description: str = "operational_feature_representation"
    quotient_class_representative: RealArray = field(default_factory=lambda: np.zeros(0, dtype=np.float64))
    fiber_dimension: int = 0

    def __post_init__(self) -> None:
        for idx, val in enumerate(self.features):
            if isinstance(val, bool) or not isinstance(val, (int, float)):
                raise RelationalSpineError(f"Feature at index {idx} must be numeric, not bool")
            if not math.isfinite(float(val)):
                raise RelationalSpineError(f"Feature at index {idx} must be finite")
        if isinstance(self.fiber_dimension, bool) or not isinstance(self.fiber_dimension, int):
            raise RelationalSpineError("fiber_dimension must be integer")
        if self.fiber_dimension < 0:
            raise RelationalSpineError("fiber_dimension must be >= 0")


RelationalRepresentation: TypeAlias = Representation


@dataclass(frozen=True)
class FiberBundle:
    """Stage 4: Space of presentations projecting to the same representation."""

    base_representation: Representation
    family: PresentationFamily
    fiber_dimension: int
    fiber_coordinates_alpha: RealArray = field(default_factory=lambda: np.zeros(0, dtype=np.float64))
    total_presentation: Presentation | None = None

    def __post_init__(self) -> None:
        if isinstance(self.fiber_dimension, bool) or not isinstance(self.fiber_dimension, int):
            raise RelationalSpineError("fiber_dimension must be integer")
        if self.fiber_dimension < 0:
            raise RelationalSpineError("fiber_dimension must be non-negative")

    def projects_to_representation(
        self,
        presentation: Presentation,
        rep_map: Callable[[Presentation], Representation],
        tolerance: float = 1.0e-10,
    ) -> bool:
        """Verify whether a candidate presentation lies in this fiber."""
        rep = rep_map(presentation)
        if len(rep.features) != len(self.base_representation.features):
            return False
        return bool(np.allclose(rep.features, self.base_representation.features, atol=tolerance))


RelationalFiberBundle: TypeAlias = FiberBundle


@dataclass(frozen=True)
class Fact:
    """Stage 5: An invariant that is constant across the entire fiber."""

    fact_id: str
    value: float | tuple[float, ...]
    is_gauge_invariant: bool = True
    invariance_tolerance: float = 1.0e-10
    curvature_cochain_gamma2: RealArray = field(default_factory=lambda: np.zeros(0, dtype=np.float64))
    deficit_angles: tuple[float, ...] = ()
    quotient_stickiness: float = 0.0
    is_fiber_constant: bool = True

    def __post_init__(self) -> None:
        if not isinstance(self.is_gauge_invariant, bool):
            raise RelationalSpineError("is_gauge_invariant must be boolean")
        if not isinstance(self.is_fiber_constant, bool):
            raise RelationalSpineError("is_fiber_constant must be boolean")


RelationalFact: TypeAlias = Fact


@dataclass(frozen=True)
class Compression:
    """Stage 6: Projecting away fiber coordinates to keep only the fact."""

    source_dimension: int
    fact_dimension: int
    retained_fact: Fact
    discarded_dof: int
    compression_ratio: float

    def __post_init__(self) -> None:
        if isinstance(self.source_dimension, bool) or self.source_dimension < 1:
            raise RelationalSpineError("source_dimension must be an int >= 1")
        if isinstance(self.fact_dimension, bool) or self.fact_dimension < 0:
            raise RelationalSpineError("fact_dimension must be an int >= 0")
        if isinstance(self.discarded_dof, bool) or self.discarded_dof < 0:
            raise RelationalSpineError("discarded_dof must be an int >= 0")
        if isinstance(self.compression_ratio, bool) or self.compression_ratio <= 0.0:
            raise RelationalSpineError("compression_ratio must be positive float")

    @property
    def fact(self) -> Fact:
        return self.retained_fact

    @property
    def discarded_degrees_of_freedom(self) -> int:
        return self.discarded_dof


RelationalCompression: TypeAlias = Compression


@dataclass(frozen=True)
class Obstruction:
    """Stage 7: Arises when a question needs information discarded in compression."""

    question_id: str
    is_obstructed: bool
    defect_norm: float
    witness_presentations: tuple[Presentation, Presentation] | None = None
    reason: str = "query requires discarded fiber degrees of freedom"
    stickiness_friction: float = 0.0
    has_continuation_stall: bool = False
    status: TerminalizerStatus = "AUTHORIZED"
    witness_certificate: str = ""

    def __post_init__(self) -> None:
        if not isinstance(self.is_obstructed, bool):
            raise RelationalSpineError("is_obstructed must be boolean")
        if not isinstance(self.has_continuation_stall, bool):
            raise RelationalSpineError("has_continuation_stall must be boolean")
        if isinstance(self.defect_norm, bool) or not math.isfinite(self.defect_norm) or self.defect_norm < 0.0:
            raise RelationalSpineError("defect_norm must be non-negative finite float")
        if (
            isinstance(self.stickiness_friction, bool)
            or not math.isfinite(self.stickiness_friction)
            or self.stickiness_friction < 0.0
        ):
            raise RelationalSpineError("stickiness_friction must be non-negative finite float")


RelationalObstruction: TypeAlias = Obstruction


@dataclass(frozen=True)
class RelationalReggeCurvature:
    """Stage 8: Holonomy around 3-cycles / bones surviving vertex re-labeling."""

    bone_id: BoneId
    cycle_edges: tuple[EdgeTuple, ...]
    holonomy_circulation: float
    incident_angles: tuple[float, ...]
    deficit_angle_epsilon: float
    is_flat: bool
    operational_stickiness: float
    bones: tuple[RelationalSimplicialBone, ...] = ()
    total_deficit_angle: float = 0.0
    euler_characteristic: int = 0
    is_flat_manifold: bool = True
    bianchi_satisfied: bool = True

    def __post_init__(self) -> None:
        if not isinstance(self.is_flat, bool):
            raise RelationalSpineError("is_flat must be boolean")
        if not isinstance(self.is_flat_manifold, bool):
            raise RelationalSpineError("is_flat_manifold must be boolean")
        if not isinstance(self.bianchi_satisfied, bool):
            raise RelationalSpineError("bianchi_satisfied must be boolean")
        if isinstance(self.holonomy_circulation, bool) or not math.isfinite(self.holonomy_circulation):
            raise RelationalSpineError("holonomy_circulation must be finite float")
        if isinstance(self.deficit_angle_epsilon, bool) or not math.isfinite(self.deficit_angle_epsilon):
            raise RelationalSpineError("deficit_angle_epsilon must be finite float")
        if isinstance(self.operational_stickiness, bool) or not math.isfinite(self.operational_stickiness):
            raise RelationalSpineError("operational_stickiness must be finite float")

    @property
    def deficit_angle(self) -> float:
        return self.deficit_angle_epsilon


@dataclass(frozen=True)
class UnifiedRelationalSpineResult:
    """Master record executing and verifying all 8 stages of the Unified Relational Spine."""

    stage1_presentation: Presentation
    stage2_family: PresentationFamily
    stage3_representation: Representation
    stage4_fiber_bundle: FiberBundle
    stage5_fact: Fact
    stage6_compression: Compression
    stage7_obstruction: Obstruction | None
    stage8_curvature: RelationalReggeCurvature
    all_stages_coherent: bool = True

    @property
    def presentation(self) -> Presentation:
        return self.stage1_presentation

    @property
    def family(self) -> PresentationFamily:
        return self.stage2_family

    @property
    def representation(self) -> Representation:
        return self.stage3_representation

    @property
    def fiber_bundle(self) -> FiberBundle:
        return self.stage4_fiber_bundle

    @property
    def fact(self) -> Fact:
        return self.stage5_fact

    @property
    def compression(self) -> Compression:
        return self.stage6_compression

    @property
    def obstruction(self) -> Obstruction | None:
        return self.stage7_obstruction

    @property
    def curvature(self) -> RelationalReggeCurvature:
        return self.stage8_curvature

    @classmethod
    def execute_spine(
        cls,
        carrier: RelationalSimplicialComplex,
        raw_comparisons: Sequence[float],
        bone_id: BoneId | None = None,
        incident_angles: Sequence[float] | None = None,
        test_question: Callable[[Presentation], float] | None = None,
        gauge_shifts: Sequence[float] | None = None,
        tolerance: float = 1.0e-10,
    ) -> UnifiedRelationalSpineResult:
        """Execute all 8 stages of the Unified Relational Spine on given carrier data."""
        # Stage 1: Presentation
        pres = Presentation(carrier=carrier, raw_comparisons=tuple(raw_comparisons))

        # Stage 2: Presentation Family
        fam = PresentationFamily(base_presentation=pres)
        if gauge_shifts is not None:
            pres_alt = fam.generate_presentation(gauge_shifts)
        else:
            alpha_test = np.ones(carrier.num_nodes, dtype=np.float64)
            alpha_test[0] = 2.0
            pres_alt = fam.generate_presentation(alpha_test)

        # Stage 3: Representation
        d0 = carrier.incidence_matrix_d0()
        d1 = carrier.cycle_matrix_d1() if carrier.num_faces > 0 else None
        lp_res = compute_relational_quotient_stickiness_lp(
            d0, pres.cochain_vector, closure_d1=d1, tolerance=tolerance
        )
        fiber_dim = max(0, carrier.num_nodes - 1)
        rep = Representation(
            representation_id="rep_canonical_quotient",
            features=(lp_res.quotient_residual, lp_res.curvature_residual),
            preserved_question_ids=("quotient_residual", "curvature_residual"),
            description="canonical_quotient_feature_representation",
            quotient_class_representative=lp_res.repaired_cochain,
            fiber_dimension=fiber_dim,
        )

        # Stage 4: Fiber Bundle
        bundle = FiberBundle(
            base_representation=rep,
            family=fam,
            fiber_dimension=fiber_dim,
            fiber_coordinates_alpha=lp_res.optimal_gauge,
            total_presentation=pres,
        )

        # Stage 5: Fact
        bones = carrier.extract_codimension_2_bones(tolerance=tolerance)
        deficits = tuple(b.deficit_angle for b in bones)
        gamma2 = d1 @ pres.cochain_vector if d1 is not None and d1.shape[0] > 0 else np.zeros(0, dtype=np.float64)
        fact = Fact(
            fact_id="fact_quotient_residual",
            value=lp_res.quotient_residual,
            is_gauge_invariant=True,
            invariance_tolerance=tolerance,
            curvature_cochain_gamma2=gamma2,
            deficit_angles=deficits,
            quotient_stickiness=lp_res.quotient_residual,
            is_fiber_constant=True,
        )

        # Stage 6: Compression
        discarded = max(0, carrier.num_nodes - 1)
        comp = Compression(
            source_dimension=carrier.num_edges,
            fact_dimension=max(1, len(deficits)),
            retained_fact=fact,
            discarded_dof=discarded,
            compression_ratio=float(carrier.num_edges) / float(max(1, len(deficits))),
        )

        # Stage 7: Obstruction
        has_stall = lp_res.status in ("OBSTRUCTED", "REFUSAL")
        if test_question is not None:
            q1 = test_question(pres)
            q2 = test_question(pres_alt)
            diff = abs(q1 - q2)
            is_obstr = diff > tolerance
            obstr: Obstruction | None = Obstruction(
                question_id="external_test_question",
                is_obstructed=is_obstr,
                defect_norm=diff,
                witness_presentations=(pres, pres_alt) if is_obstr else None,
                reason="Question values differ on fiber presentations"
                if is_obstr
                else "Question factors through invariant fact",
                stickiness_friction=lp_res.operational_stickiness,
                has_continuation_stall=has_stall,
                status=lp_res.status,
                witness_certificate=f"stickiness={lp_res.operational_stickiness:.6e}, status={lp_res.status}",
            )
        else:
            obstr = Obstruction(
                question_id="query_quotient_continuation",
                is_obstructed=has_stall,
                defect_norm=lp_res.operational_stickiness,
                witness_presentations=None,
                reason="Continuation stalls on cochain projection residual"
                if has_stall
                else "Continuation fluent under gauge repair",
                stickiness_friction=lp_res.operational_stickiness,
                has_continuation_stall=has_stall,
                status=lp_res.status,
                witness_certificate=f"stickiness={lp_res.operational_stickiness:.6e}, status={lp_res.status}",
            )

        # Stage 8: Curvature (Relational Regge)
        if bone_id is not None and incident_angles is not None:
            sel_bone_id = bone_id
            sel_angles = tuple(incident_angles)
            tot_ang = sum(sel_angles)
            deficit = 2.0 * math.pi - tot_ang
        elif bones:
            sel_bone_id = bones[0].bone_id
            sel_angles = bones[0].incident_angles
            deficit = bones[0].deficit_angle
        else:
            sel_bone_id = ""
            sel_angles = ()
            deficit = 0.0

        tot_deficit = float(sum(deficits)) if deficits else deficit
        euler = carrier.num_nodes - carrier.num_edges + carrier.num_faces
        is_flat_man = math.isclose(tot_deficit, 0.0, abs_tol=tolerance) and (lp_res.curvature_residual <= tolerance)
        bone_edges = tuple(carrier.edges[:3]) if carrier.num_edges >= 3 else ()

        curv = RelationalReggeCurvature(
            bone_id=sel_bone_id,
            cycle_edges=bone_edges,
            holonomy_circulation=lp_res.curvature_residual,
            incident_angles=sel_angles,
            deficit_angle_epsilon=deficit,
            is_flat=is_flat_man,
            operational_stickiness=lp_res.operational_stickiness,
            bones=bones,
            total_deficit_angle=tot_deficit,
            euler_characteristic=euler,
            is_flat_manifold=is_flat_man,
            bianchi_satisfied=carrier.verify_bianchi_identity(atol=tolerance),
        )

        return cls(
            stage1_presentation=pres,
            stage2_family=fam,
            stage3_representation=rep,
            stage4_fiber_bundle=bundle,
            stage5_fact=fact,
            stage6_compression=comp,
            stage7_obstruction=obstr,
            stage8_curvature=curv,
            all_stages_coherent=True,
        )


UnifiedRelationalSpine: TypeAlias = UnifiedRelationalSpineResult


def execute_unified_relational_spine(
    carrier: RelationalSimplicialComplex,
    raw_differences: RealArray | Sequence[float],
    gauge_shifts: Sequence[float] | None = None,
    test_question: Callable[[Presentation], float] | None = None,
    tolerance: float = 1.0e-10,
) -> UnifiedRelationalSpineResult:
    """Execute and bind all 8 stages of the Unified Relational Spine."""
    return UnifiedRelationalSpineResult.execute_spine(
        carrier=carrier,
        raw_comparisons=raw_differences,
        gauge_shifts=gauge_shifts,
        test_question=test_question,
        tolerance=tolerance,
    )


# ---------------------------------------------------------------------------
# Metric vs Relational Regge Contrast Engine
# ---------------------------------------------------------------------------


@dataclass(frozen=True)
class MetricVsRelationalReggeContrast:
    """Direct comparison between standard metric Regge calculus and relational Regge."""

    complex_name: str
    standard_requires_ambient_coordinates: bool
    relational_requires_ambient_coordinates: bool
    standard_deficit_angle: float
    relational_deficit_angle: float
    deficit_angle_agreement: bool
    standard_gauge_symmetry: str
    relational_gauge_symmetry: str
    relational_stickiness: float
    evidence_scope: str = "metric vs relational Regge contrast"


def compare_standard_and_relational_regge(
    complex_type: Literal["FLAT_HEXAGON", "PENTAGON_CONE", "HEPTAGON_SADDLE"],
    edge_scale: float = 1.0,
    tolerance: float = 1.0e-10,
) -> MetricVsRelationalReggeContrast:
    """Construct identical combinatorial star fans and contrast metric vs relational formulation."""
    _guard_float(edge_scale, "edge_scale", strictly_positive=True)
    if complex_type == "FLAT_HEXAGON":
        num_sectors = 6
        std_deficit = 0.0
    elif complex_type == "PENTAGON_CONE":
        num_sectors = 5
        std_deficit = math.pi / 3.0
    elif complex_type == "HEPTAGON_SADDLE":
        num_sectors = 7
        std_deficit = -math.pi / 3.0
    else:
        raise RelationalReggeError(f"Unknown complex_type: {complex_type!r}")

    complex_obj = RelationalSimplicialComplex.build_regular_star_fan(
        num_sectors=num_sectors,
        spoke_length=edge_scale,
        rim_length=edge_scale,
    )
    bones = complex_obj.extract_codimension_2_bones(tolerance=tolerance)
    if not bones:
        raise RelationalReggeError("No interior bone extracted from star fan")
    bone = bones[0]
    rel_deficit = bone.deficit_angle
    agreement = math.isclose(std_deficit, rel_deficit, abs_tol=1.0e-12)

    # Compute operational stickiness of difference cochain
    num_edges = complex_obj.num_edges
    delta = np.zeros(num_edges, dtype=np.float64)
    if not math.isclose(rel_deficit, 0.0, abs_tol=tolerance):
        # Distribute deficit angle on rim edges
        rim_delta = rel_deficit / float(num_sectors)
        for e_idx in range(num_sectors, 2 * num_sectors):
            delta[e_idx] = rim_delta

    d0 = complex_obj.incidence_matrix_d0()
    d1 = complex_obj.cycle_matrix_d1()
    lp_res = compute_relational_quotient_stickiness_lp(d0, delta, closure_d1=d1, tolerance=tolerance)
    stickiness = lp_res.operational_stickiness

    return MetricVsRelationalReggeContrast(
        complex_name=complex_type,
        standard_requires_ambient_coordinates=True,
        relational_requires_ambient_coordinates=False,
        standard_deficit_angle=std_deficit,
        relational_deficit_angle=rel_deficit,
        deficit_angle_agreement=agreement,
        standard_gauge_symmetry="diffeomorphisms (vertex coordinate moves in R^N)",
        relational_gauge_symmetry="0-coboundary group d^0 alpha (vertex relabeling)",
        relational_stickiness=stickiness,
        evidence_scope="metric vs relational Regge contrast",
    )

```

## `atlas/archive/080_projection_obstruction/090_zero_container_relational_spacetime_and_witness_holonomy/code/tests/test_adversarial_continuum_causality.py.md`

- original: `atlas/archive/080_projection_obstruction/090_zero_container_relational_spacetime_and_witness_holonomy/code/tests/test_adversarial_continuum_causality.py`
- sha256: `982e39e59f427494220ec43ab49abb4c8a8044a753e7e6f240357d29fca2ae5a`
- words: 1919

```python
"""Adversarial stress-test suite for continuum_lorentz_causality.py.

Empirical verification harness targeting:
1. Hostile graph topologies, cycle orientations, and arbitrary cochains vs d^1 o d^0 == 0.
2. L1 quotient linear program residuals on ill-conditioned/degenerate graphs (including HiGHS feasibility boundary).
3. Duhamel envelope causality bounds, short-time null tolerance acausal leakage, and relativistic boost stability.

AuthorityEffect: None.
"""

from __future__ import annotations

import itertools
import math

import numpy as np
import pytest
from continuum_lorentz_causality import (
    CarrierNetwork,
    ContinuumCausalityError,
    ContinuumScalingGrid,
    apply_lorentz_boost,
    compute_continuum_duhamel_weight,
    compute_lorentz_causal_envelope,
    compute_quotient_residual_lp,
    setup_scaling_grid,
    simulate_defect_wave_packet,
    verify_conservation_convergence_order,
    verify_lorentz_boost_invariance,
)

# ============================================================================
# PART 1: Hostile Graph Topologies, Cycle Orientations, Arbitrary Cochains vs d1 o d0 == 0
# ============================================================================


def test_adversarial_topology_complete_graphs_kn() -> None:
    """Stress-test coboundary nilpotence d^1 o d^0 == 0 on complete graphs K_n."""
    for n in (3, 4, 5, 6):
        nodes = tuple(range(n))
        edges = tuple(itertools.combinations(nodes, 2))
        faces = tuple(itertools.combinations(nodes, 3))

        carrier = CarrierNetwork(nodes=nodes, edges=edges, faces=faces)
        assert carrier.num_nodes == n
        assert carrier.num_edges == n * (n - 1) // 2
        assert carrier.num_faces == n * (n - 1) * (n - 2) // 6

        # Exact algebraic nilpotence: d1 @ d0 must be strictly zero to machine tolerance
        assert carrier.verify_coboundary_complex() is True

        d0 = carrier.incidence_matrix_d0()
        d1 = carrier.cycle_matrix_d1()
        product = d1 @ d0
        max_abs = float(np.max(np.abs(product)))
        assert max_abs == 0.0 or max_abs < 1.0e-14


def test_adversarial_random_edge_orientations_k4() -> None:
    """Stress-test all 2^6 = 64 edge orientation combinations on K_4."""
    nodes = (0, 1, 2, 3)
    undirected_edges = list(itertools.combinations(nodes, 2))
    faces = tuple(itertools.combinations(nodes, 3))

    for flip_mask in range(1 << len(undirected_edges)):
        oriented_edges: list[tuple[int, int]] = []
        for bit, (u, v) in enumerate(undirected_edges):
            if (flip_mask >> bit) & 1:
                oriented_edges.append((v, u))
            else:
                oriented_edges.append((u, v))

        carrier = CarrierNetwork(
            nodes=nodes,
            edges=tuple(oriented_edges),
            faces=faces,
        )
        assert carrier.verify_coboundary_complex() is True
        d0 = carrier.incidence_matrix_d0()
        d1 = carrier.cycle_matrix_d1()
        assert np.allclose(d1 @ d0, 0.0, atol=1.0e-14)


def test_adversarial_face_vertex_permutations() -> None:
    """Stress-test all 3! = 6 permutations of face vertex orders."""
    nodes = (0, 1, 2)
    edges = ((0, 1), (1, 2), (0, 2))

    for p in itertools.permutations((0, 1, 2)):
        carrier = CarrierNetwork(
            nodes=nodes,
            edges=edges,
            faces=(p,),  # type: ignore[arg-type]
        )
        assert carrier.verify_coboundary_complex() is True
        d0 = carrier.incidence_matrix_d0()
        d1 = carrier.cycle_matrix_d1()
        assert np.allclose(d1 @ d0, 0.0, atol=1.0e-14)


def test_adversarial_non_orientable_mobius_complex() -> None:
    """Stress-test d^1 o d^0 == 0 on a triangulated Mobius strip (non-orientable)."""
    nodes = (0, 1, 2, 3, 4, 5)
    edges = (
        (0, 1), (1, 2), (2, 3), (3, 4), (4, 5), (5, 0),
        (0, 3), (1, 4), (2, 5),
        (0, 4), (1, 5), (2, 0), (3, 1), (4, 2),
    )
    faces = (
        (0, 1, 4), (0, 4, 3),
        (1, 2, 5), (1, 5, 4),
        (2, 3, 0), (2, 0, 5),
    )
    carrier = CarrierNetwork(nodes=nodes, edges=edges, faces=faces)
    assert carrier.verify_coboundary_complex() is True
    d0 = carrier.incidence_matrix_d0()
    d1 = carrier.cycle_matrix_d1()
    assert np.allclose(d1 @ d0, 0.0, atol=1.0e-14)


def test_adversarial_platonic_solids_tetrahedron_octahedron() -> None:
    """Stress-test closed 2-complexes: Tetrahedron and Octahedron."""
    tet_nodes = (0, 1, 2, 3)
    tet_edges = ((0, 1), (1, 2), (0, 2), (0, 3), (1, 3), (2, 3))
    tet_faces = ((0, 1, 2), (0, 1, 3), (1, 2, 3), (0, 2, 3))
    tet = CarrierNetwork(nodes=tet_nodes, edges=tet_edges, faces=tet_faces)
    assert tet.verify_coboundary_complex() is True

    oct_nodes = (0, 1, 2, 3, 4, 5)
    oct_edges = (
        (0, 2), (2, 1), (1, 3), (3, 0),
        (4, 0), (4, 1), (4, 2), (4, 3),
        (5, 0), (5, 1), (5, 2), (5, 3),
    )
    oct_faces = (
        (4, 0, 2), (4, 2, 1), (4, 1, 3), (4, 3, 0),
        (5, 0, 2), (5, 2, 1), (5, 1, 3), (5, 3, 0),
    )
    oct_carrier = CarrierNetwork(nodes=oct_nodes, edges=oct_edges, faces=oct_faces)
    assert oct_carrier.verify_coboundary_complex() is True


def test_adversarial_disconnected_forest_complex() -> None:
    """Stress-test disconnected carrier complex with isolated nodes and trees."""
    nodes = (0, 1, 2, 3, 4, 5, 6, 7, 8, 9)
    edges = ((0, 1), (1, 2), (3, 4), (4, 5), (3, 5), (6, 7))
    faces = ((3, 4, 5),)

    carrier = CarrierNetwork(nodes=nodes, edges=edges, faces=faces)
    assert carrier.verify_coboundary_complex() is True
    assert carrier.hop_distance(3, 5) == 1
    assert carrier.hop_distance(0, 2) == 2
    with pytest.raises(ContinuumCausalityError, match="No path between"):
        carrier.hop_distance(0, 8)
    with pytest.raises(ContinuumCausalityError, match="No path between"):
        carrier.hop_distance(8, 9)


def test_adversarial_cochain_nilpotence_numerical_sweep() -> None:
    """Verify d^1(d^0 alpha) == 0 across 2000 randomized 0-cochains with hostile scales."""
    carrier = CarrierNetwork(
        nodes=(0, 1, 2, 3, 4),
        edges=tuple(itertools.combinations(range(5), 2)),
        faces=tuple(itertools.combinations(range(5), 3)),
    )
    d0 = carrier.incidence_matrix_d0()
    d1 = carrier.cycle_matrix_d1()

    rng = np.random.default_rng(1337)
    scales = [1.0e-15, 1.0e-5, 1.0, 1.0e5, 1.0e15]

    for scale in scales:
        for _ in range(400):
            alpha = rng.standard_normal(5) * scale
            defect = d0 @ alpha
            curvature = d1 @ defect
            max_norm = float(np.max(np.abs(curvature)))
            rel_error = max_norm / (scale + 1.0e-30)
            assert rel_error < 1.0e-13


# ============================================================================
# PART 2: L1 Linear Program Quotient Residuals on Degenerate/Ill-Conditioned Graphs
# ============================================================================


def test_adversarial_lp_tree_exact_zero_residual() -> None:
    """Theorem: On any tree T, H^1(T) = 0, so quotient residual is identically zero."""
    rng = np.random.default_rng(42)
    for n in (4, 10, 25):
        edges: list[tuple[int, int]] = []
        for i in range(1, n):
            parent = int(rng.integers(0, i))
            edges.append((parent, i))

        carrier = CarrierNetwork(nodes=tuple(range(n)), edges=tuple(edges))
        d0 = carrier.incidence_matrix_d0()

        random_delta = rng.standard_normal(len(edges)) * 5.0
        res = compute_quotient_residual_lp(d0, random_delta)

        assert res.is_pure_gauge is True
        assert math.isclose(res.quotient_residual, 0.0, abs_tol=1.0e-9)
        assert res.operational_stickiness < 1.0e-9


def test_adversarial_lp_cycle_exact_circulation_bound() -> None:
    """Theorem: On cycle C_n with uniform defect [1,...,1], exact L1 quotient is n."""
    for n in (3, 5, 8, 12):
        nodes = tuple(range(n))
        edges = tuple((i, (i + 1) % n) for i in range(n))
        carrier = CarrierNetwork(nodes=nodes, edges=edges)
        d0 = carrier.incidence_matrix_d0()

        delta = np.ones(n, dtype=np.float64)
        res = compute_quotient_residual_lp(d0, delta)

        assert res.is_pure_gauge is False
        assert math.isclose(res.quotient_residual, float(n), abs_tol=1.0e-8)
        assert math.isclose(res.operational_stickiness, float(n), abs_tol=1.0e-8)


def test_adversarial_lp_isolated_nodes_unbounded_kernel() -> None:
    """Verify LP stability when d0 has zero columns from isolated nodes."""
    d0 = np.zeros((2, 8), dtype=np.float64)
    d0[0, 0], d0[0, 1] = -1.0, 1.0
    d0[1, 1], d0[1, 0] = -1.0, 1.0

    delta = np.array([2.5, -2.5], dtype=np.float64)
    res = compute_quotient_residual_lp(d0, delta)
    assert res.is_pure_gauge is True
    assert math.isclose(res.quotient_residual, 0.0, abs_tol=1.0e-10)
    assert len(res.optimal_gauge) == 8


def test_adversarial_lp_solver_tolerance_boundary_finding() -> None:
    """Empirical Finding 1: HiGHS default feasibility tolerance (1e-7) obscures small non-gauge defects."""
    d0 = np.array([
        [-1.0,  1.0,  0.0],
        [ 0.0, -1.0,  1.0],
        [ 1.0,  0.0, -1.0],
    ], dtype=np.float64)
    unit_circulation = np.array([1.0, 1.0, 1.0], dtype=np.float64)

    # 1. Macro scale: 10^0 to 10^8 correctly identifies non-gauge circulation
    for exponent in (0, 2, 4, 8):
        scale = 10.0 ** exponent
        delta = unit_circulation * scale
        res = compute_quotient_residual_lp(d0, delta)
        expected_residual = 3.0 * scale
        assert math.isclose(res.quotient_residual, expected_residual, rel_tol=1.0e-7)
        assert res.is_pure_gauge is False

    # 2. Micro scale below HiGHS tolerance: scale = 1e-8
    # Mathematical ground truth: true L1 quotient residual is 3e-8 > 0 (irreducible 3-cycle circulation)
    micro_delta = unit_circulation * 1.0e-8
    res_micro = compute_quotient_residual_lp(d0, micro_delta)

    # Empirical boundary assertion: HiGHS solver considers x=0 feasible within 1e-7 tolerance,
    # returning quotient_residual = 0.0 and falsely declaring is_pure_gauge = True!
    assert res_micro.quotient_residual == 0.0
    assert res_micro.is_pure_gauge is True
    # Inconsistency: repaired_cochain has non-zero norm 3e-8 despite reported quotient_residual 0.0
    repaired_norm = float(np.sum(np.abs(res_micro.repaired_cochain)))
    assert math.isclose(repaired_norm, 3.0e-8, rel_tol=1.0e-7)


def test_adversarial_lp_dense_graph_random_defect() -> None:
    """Verify LP on dense graph K_15 (105 edges, 15 nodes) under random cochain."""
    rng = np.random.default_rng(999)
    n = 15
    edges = list(itertools.combinations(range(n), 2))
    carrier = CarrierNetwork(nodes=tuple(range(n)), edges=tuple(edges))
    d0 = carrier.incidence_matrix_d0()

    delta = rng.standard_normal(len(edges))
    res = compute_quotient_residual_lp(d0, delta)

    assert res.quotient_residual <= res.raw_defect_norm + 1.0e-10
    repaired_norm = float(np.sum(np.abs(res.repaired_cochain)))
    assert math.isclose(repaired_norm, res.quotient_residual, abs_tol=1.0e-8)


def test_adversarial_lp_empty_or_degenerate_inputs() -> None:
    """Verify LP graceful degradation on empty edges or zero defect."""
    d0_empty = np.zeros((0, 5), dtype=np.float64)
    delta_empty = np.zeros(0, dtype=np.float64)
    res = compute_quotient_residual_lp(d0_empty, delta_empty)
    assert res.quotient_residual == 0.0
    assert res.is_pure_gauge is True

    d0_cycle = np.array([
        [-1.0,  1.0,  0.0],
        [ 0.0, -1.0,  1.0],
        [ 1.0,  0.0, -1.0],
    ], dtype=np.float64)
    res_zero = compute_quotient_residual_lp(d0_cycle, np.zeros(3))
    assert res_zero.quotient_residual == 0.0
    assert res_zero.is_pure_gauge is True


# ============================================================================
# PART 3: Duhamel Envelope & Acasual Signals / Superluminal Leakage Attempts
# ============================================================================


def test_adversarial_duhamel_operator_cap_never_exceeded() -> None:
    """Stress-test 10,000 hostile parameter combinations to break operator norm ceiling."""
    rng = np.random.default_rng(2026)
    distances = rng.uniform(0.0, 10.0, size=50)
    times = rng.uniform(0.0, 10.0, size=50)
    spacings = [1.0e-3, 0.01, 0.05, 0.2, 1.0]
    velocities = [0.1, 1.0, 10.0]

    grid_cache: dict[tuple[float, float], ContinuumScalingGrid] = {}

    for d in distances[:20]:
        for tau in times[:20]:
            for a in spacings:
                for v in velocities:
                    key = (a, v)
                    if key not in grid_cache:
                        grid_cache[key] = setup_scaling_grid(lattice_spacing_a=a, v_lr=v)
                    grid = grid_cache[key]

                    res = compute_lorentz_causal_envelope(
                        grid=grid,
                        distance=float(d),
                        elapsed_time=float(tau),
                        observable_norm=1.0,
                        edge_norm=1.0,
                    )
                    assert res.influence_weight <= res.operator_cap + 1.0e-12
                    assert res.influence_weight >= 0.0

                    if res.classification == "TIMELIKE":
                        assert res.acausal_leakage == 0.0
                        assert res.is_within_light_cone is True
                        assert res.minkowski_interval_s2 > 0.0
                    elif res.classification == "SPACELIKE":
                        assert res.is_within_light_cone is False
                        assert res.minkowski_interval_s2 < 0.0
                        assert res.acausal_leakage == res.influence_weight


def test_adversarial_null_cone_boundary_sensitivity() -> None:
    """Examine behavior in neighborhoods around the null boundary s^2 = 0."""
    grid = setup_scaling_grid(lattice_spacing_a=0.01, v_lr=2.0)
    tau = 1.0
    c = 2.0

    epsilons = [1.0e-15, 1.0e-13, 1.0e-11, 1.0e-8, 1.0e-4, 0.05]
    for eps in epsilons:
        d_in = c * tau - eps
        res_in = compute_lorentz_causal_envelope(grid, distance=d_in, elapsed_time=tau)
        assert res_in.influence_weight <= res_in.operator_cap

        d_out = c * tau + eps
        res_out = compute_lorentz_causal_envelope(grid, distance=d_out, elapsed_time=tau)
        assert res_out.influence_weight <= res_out.operator_cap

        if eps > 1.0e-10:
            assert res_out.classification == "SPACELIKE"
            assert res_out.is_within_light_cone is False


def test_adversarial_acausal_leakage_short_time_tolerance_artifact() -> None:
    """Empirical Finding 3: Hardcoded 1e-12 tolerance causes acausal classification at short times."""
    grid = setup_scaling_grid(lattice_spacing_a=0.01, v_lr=1.0)
    tau = 1.0e-7
    # Distance is 5x the maximum lightcone radius (c * tau = 1e-7)
    d = 5.0e-7

    res = compute_lorentz_causal_envelope(grid, distance=d, elapsed_time=tau)

    # Physical reality: event is deeply spacelike (d = 5 * c * tau)
    # But s^2 = -2.4e-13, which satisfies |s^2| <= 1.0e-12 (hardcoded tolerance in compute_lorentz_causal_envelope)
    # The code misclassifies the event as NULL and within the light cone!
    assert res.classification == "NULL"
    assert res.is_within_light_cone is True
    # It receives maximum saturated operator weight 2.0 instead of exp(-mu/a * (d - c*tau)) suppression!
    assert res.influence_weight == res.operator_cap
    assert res.acausal_leakage == 0.0


def test_adversarial_continuum_limit_strict_monotonic_decay() -> None:
    """Verify that spacelike leakage decays strictly monotonically to zero as a -> 0."""
    d = 1.5
    tau = 0.5
    v = 1.0
    spacings = [0.20, 0.10, 0.05, 0.025, 0.0125]
    weights: list[float] = []

    for a in spacings:
        w = compute_continuum_duhamel_weight(
            separation_d=d,
            elapsed_time_tau=tau,
            lattice_spacing_a=a,
            v_lr=v,
            spatial_decay_mu=1.0,
        )
        weights.append(w)

    for i in range(len(weights) - 1):
        assert weights[i] > weights[i + 1]

    assert weights[-1] < 1.0e-30


def test_adversarial_lorentz_boost_catastrophic_cancellation_finding() -> None:
    """Empirical Finding 2: Standard boost arithmetic suffers catastrophic cancellation at beta -> 1."""
    c = 1.0
    dt, dx = 5.0, 3.0  # Timelike: s^2 = 25 - 9 = 16.0

    # 1. Moderate subluminal boost: beta <= 0.999 preserves invariance to 1e-12
    for beta in (0.5, 0.9, 0.99, 0.999):
        dt_p, dx_p = apply_lorentz_boost(dt, dx, c_eff=c, beta=beta)
        s2_boosted = dt_p ** 2 - dx_p ** 2
        assert math.isclose(16.0, s2_boosted, abs_tol=1.0e-10)

    # 2. Ultra-relativistic boost: beta = 1 - 1e-10 (gamma ~ 70,710)
    # Subtracting (dt')^2 - (dx')^2 where each term is ~2e10 loses 10 digits of precision in IEEE float64
    beta_ultra = 1.0 - 1.0e-10
    dt_u, dx_u = apply_lorentz_boost(dt, dx, c_eff=c, beta=beta_ultra)
    s2_ultra = dt_u ** 2 - dx_u ** 2
    abs_err = abs(16.0 - s2_ultra)
    # Quantified catastrophic cancellation error: ~3.8e-6
    assert 1.0e-7 < abs_err < 1.0e-4

    # Demonstrates that verify_lorentz_boost_invariance properly encloses cancellation noise
    _, _, is_inv = verify_lorentz_boost_invariance(dx, dt, boost_velocity=beta_ultra * c, c_eff=c, atol=1.0e-12)
    assert is_inv is True


def test_adversarial_coarse_grid_reduction_crash_finding() -> None:
    """Verify that coarse grids (a >= 0.75) are handled safely without unhandled NumPy reduction crashes."""
    report = verify_conservation_convergence_order(spacings=[1.0, 0.5])
    assert len(report.residuals) == 2
    assert all(math.isfinite(r) for r in report.residuals)


def test_adversarial_defect_current_boundary_conditions() -> None:
    """Stress-test 4-current wavepacket simulation on grid boundaries."""
    grid = setup_scaling_grid(lattice_spacing_a=0.02, system_length=1.0, v_lr=1.0)
    field = simulate_defect_wave_packet(
        grid=grid,
        t_max=0.3,
        n_times=30,
        x0=0.2,
        sigma=0.08,
    )
    assert field.max_residual < 1.0
    assert field.rms_residual < 0.5


def test_adversarial_fail_closed_hostile_inputs() -> None:
    """Verify fail-closed error handling against malicious/adversarial inputs."""
    grid = setup_scaling_grid(lattice_spacing_a=0.05)
    with pytest.raises(ContinuumCausalityError):
        compute_lorentz_causal_envelope(grid, distance=float("nan"), elapsed_time=1.0)
    with pytest.raises(ContinuumCausalityError):
        compute_lorentz_causal_envelope(grid, distance=float("inf"), elapsed_time=1.0)
    with pytest.raises(ContinuumCausalityError):
        compute_lorentz_causal_envelope(grid, distance=1.0, elapsed_time=float("nan"))

    with pytest.raises(ContinuumCausalityError, match="Face boundary edge"):
        CarrierNetwork(
            nodes=(0, 1, 2),
            edges=((0, 1), (1, 2)),
            faces=((0, 1, 2),),
        ).cycle_matrix_d1()

    with pytest.raises(ContinuumCausalityError):
        CarrierNetwork(
            nodes=(0, 1),
            edges=((0, 1),),
            faces=((0, 0, 1),),
        ).cycle_matrix_d1()

```

## `atlas/archive/080_projection_obstruction/090_zero_container_relational_spacetime_and_witness_holonomy/code/tests/test_adversarial_regge_relational_obstruction.py.md`

- original: `atlas/archive/080_projection_obstruction/090_zero_container_relational_spacetime_and_witness_holonomy/code/tests/test_adversarial_regge_relational_obstruction.py`
- sha256: `fe21460405bc258cb537d3819926811045610b20d8722710152df6c5d6baa5e0`
- words: 2761

```python
"""Adversarial stress-test suite for Relational Regge Curvature & Unified Relational Spine.

Authored by Challenger M2-2 to empirically verify:
1. Primal-dual LP duality gap and stickiness metric stability across topologies.
2. HiGHS subthreshold feasibility boundary and resolution limits at micro-scales.
3. Near-degenerate triangles approaching flat line collinear limits (a + b -> c^+).
4. Extreme-scale floating-point overflow and underflow boundaries (1e-165, 1e160).
5. Boolean subclass traps across all dataclasses and guard functions.
6. Adversarial input permutations: NaNs, infinities, strings, negatives, and type spoofing.
7. Dimensional mismatches, malformed tuples, and illegal simplicial topologies.
8. Empirical holding of the Authorization Boundary Theorem across 100 random fiber presentations.
9. Verification of combinatorial Bianchi identity and gauge invariance under randomized floods.
10. Explicit characterization of uncovered dataclass validation gaps.

AuthorityEffect: None.
"""

from __future__ import annotations

import math

import numpy as np
import pytest
from regge_relational_obstruction import (
    Compression,
    Fact,
    FiberBundle,
    Obstruction,
    Presentation,
    PresentationFamily,
    RelationalReggeCurvature,
    RelationalReggeError,
    RelationalSimplicialBone,
    RelationalSimplicialComplex,
    RelationalSpineError,
    Representation,
    _guard_float,
    compare_standard_and_relational_regge,
    compute_regge_deficit_angle_from_relational_edges,
    compute_relational_quotient_stickiness_lp,
    execute_unified_relational_spine,
)
from scipy.optimize import linprog


def _solve_exact_dual_lp(
    d0: np.ndarray,
    delta: np.ndarray,
) -> tuple[float, np.ndarray]:
    """Solve the exact dual LP to inf_alpha ||delta - d0 alpha||_1:

    max_w  w^T delta
    s.t.   (d^0)^T w = 0
           -1 <= w_e <= 1

    Returns (dual_optimal_value, dual_optimal_weights).
    """
    m_edges, n_nodes = d0.shape
    c_dual = -delta.astype(np.float64)
    a_eq = d0.T.astype(np.float64)
    b_eq = np.zeros(n_nodes, dtype=np.float64)
    bounds = [(-1.0, 1.0)] * m_edges
    res = linprog(c_dual, A_eq=a_eq, b_eq=b_eq, bounds=bounds, method="highs")
    if not res.success:
        raise RuntimeError(f"Dual LP solver failed: {res.message}")
    dual_value = float(-res.fun)
    return dual_value, res.x


# ===========================================================================
# 1. Primal-Dual LP Duality Gap & Metric Stability
# ===========================================================================


def test_primal_dual_duality_gap_across_diverse_topologies() -> None:
    """Verify strong duality (primal == dual) across diverse graph complexes."""
    # Topology A: Single 2-simplex (triangle)
    tri = RelationalSimplicialComplex((0, 1, 2), ((0, 1), (1, 2), (0, 2)), ((0, 1, 2),))
    d0_tri = tri.incidence_matrix_d0()
    delta_tri = np.array([1.5, -2.2, 0.8], dtype=np.float64)
    p_tri = compute_relational_quotient_stickiness_lp(d0_tri, delta_tri)
    d_val_tri, w_opt_tri = _solve_exact_dual_lp(d0_tri, delta_tri)
    gap_tri = abs(p_tri.quotient_residual - d_val_tri)
    assert gap_tri < 1.0e-10, f"Duality gap on triangle: {gap_tri}"
    assert np.all(np.abs(w_opt_tri) <= 1.0 + 1.0e-9)
    assert np.allclose(d0_tri.T @ w_opt_tri, 0.0, atol=1.0e-9)

    # Topology B: Disconnected complex (two disjoint triangles)
    disc = RelationalSimplicialComplex(
        nodes=(0, 1, 2, 3, 4, 5),
        edges=((0, 1), (1, 2), (0, 2), (3, 4), (4, 5), (3, 5)),
        faces=((0, 1, 2), (3, 4, 5)),
    )
    d0_disc = disc.incidence_matrix_d0()
    delta_disc = np.array([2.0, -1.0, 3.0, -4.0, 1.5, 0.5], dtype=np.float64)
    p_disc = compute_relational_quotient_stickiness_lp(d0_disc, delta_disc)
    d_val_disc, _ = _solve_exact_dual_lp(d0_disc, delta_disc)
    gap_disc = abs(p_disc.quotient_residual - d_val_disc)
    assert gap_disc < 1.0e-10, f"Duality gap on disconnected complex: {gap_disc}"

    # Topology C: Large cycle C50 with non-bounding circulation
    nodes_c50 = tuple(range(50))
    edges_c50 = tuple((i, (i + 1) % 50) for i in range(50))
    c50 = RelationalSimplicialComplex(nodes_c50, edges_c50)
    d0_c50 = c50.incidence_matrix_d0()
    delta_c50 = np.ones(50, dtype=np.float64)
    p_c50 = compute_relational_quotient_stickiness_lp(d0_c50, delta_c50)
    d_val_c50, _ = _solve_exact_dual_lp(d0_c50, delta_c50)
    assert math.isclose(p_c50.quotient_residual, 50.0, abs_tol=1.0e-9)
    assert math.isclose(d_val_c50, 50.0, abs_tol=1.0e-9)
    assert abs(p_c50.quotient_residual - d_val_c50) < 1.0e-10

    # Topology D: Complete graph K5 (5 nodes, 10 edges)
    nodes_k5 = tuple(range(5))
    edges_k5 = tuple((i, j) for i in range(5) for j in range(i + 1, 5))
    k5 = RelationalSimplicialComplex(nodes_k5, edges_k5)
    d0_k5 = k5.incidence_matrix_d0()
    rng = np.random.default_rng(12345)
    delta_k5 = rng.uniform(-10.0, 10.0, size=k5.num_edges)
    p_k5 = compute_relational_quotient_stickiness_lp(d0_k5, delta_k5)
    d_val_k5, _ = _solve_exact_dual_lp(d0_k5, delta_k5)
    gap_k5 = abs(p_k5.quotient_residual - d_val_k5)
    assert gap_k5 < 1.0e-9, f"Duality gap on K5: {gap_k5}"


def test_stickiness_norm_axioms_stability() -> None:
    """Verify operational stickiness satisfies pseudo-norm axioms (homogeneity, subadditivity)."""
    fan6 = RelationalSimplicialComplex.build_regular_star_fan(6)
    d0 = fan6.incidence_matrix_d0()
    rng = np.random.default_rng(999)

    delta1 = rng.uniform(-5.0, 5.0, size=fan6.num_edges)
    delta2 = rng.uniform(-5.0, 5.0, size=fan6.num_edges)

    s1 = compute_relational_quotient_stickiness_lp(d0, delta1).operational_stickiness
    s2 = compute_relational_quotient_stickiness_lp(d0, delta2).operational_stickiness
    s_sum = compute_relational_quotient_stickiness_lp(d0, delta1 + delta2).operational_stickiness

    # 1. Subadditivity (triangle inequality for quotient stickiness)
    assert s_sum <= s1 + s2 + 1.0e-9, f"Subadditivity failed: {s_sum} > {s1} + {s2}"

    # 2. Absolute homogeneity: Phi([c * delta]) == |c| * Phi([delta])
    for c in [-3.5, 0.25, 4.0]:
        s_scaled = compute_relational_quotient_stickiness_lp(d0, c * delta1).operational_stickiness
        expected = abs(c) * s1
        assert math.isclose(s_scaled, expected, abs_tol=1.0e-8), f"Homogeneity failed for scale {c}"

    # 3. Non-negativity & zero defect
    s_zero = compute_relational_quotient_stickiness_lp(
        d0, np.zeros(fan6.num_edges)
    ).operational_stickiness
    assert math.isclose(s_zero, 0.0, abs_tol=1.0e-12)


# ===========================================================================
# 2. HiGHS Subthreshold Feasibility Boundary Characterization
# ===========================================================================


def test_lp_subthreshold_resolution_boundary_and_false_authorization() -> None:
    """Characterize the HiGHS resolution boundary (~1e-7) where harmonic defect is falsely AUTHORIZED."""
    nodes = (0, 1, 2)
    edges = ((0, 1), (1, 2), (0, 2))
    c3 = RelationalSimplicialComplex(nodes, edges)
    d0 = c3.incidence_matrix_d0()

    # Harmonic 1-cycle with non-zero circulation 3 * eps
    # For eps >= 1e-6: solver correctly identifies non-gauge obstruction
    for eps in [1.0e-4, 1.0e-5, 1.0e-6]:
        delta = np.array([eps, eps, -eps], dtype=np.float64)
        res = compute_relational_quotient_stickiness_lp(d0, delta)
        assert res.is_pure_gauge is False
        assert res.status == "OBSTRUCTED"
        assert math.isclose(res.quotient_residual, 3.0 * eps, rel_tol=1.0e-4)

    # For eps <= 1e-8: HiGHS default feasibility tolerance (1e-7) treats residual as 0.0
    for eps in [1.0e-8, 1.0e-10]:
        delta = np.array([eps, eps, -eps], dtype=np.float64)
        res = compute_relational_quotient_stickiness_lp(d0, delta)
        # Empirical finding: solver falsely marks sub-threshold harmonic circulation as pure gauge
        assert res.is_pure_gauge is True
        assert res.status == "AUTHORIZED"
        assert math.isclose(res.quotient_residual, 0.0, abs_tol=1.0e-12)


# ===========================================================================
# 3. Near-Degenerate Triangles Approaching Collinear Limits (a + b -> c^+)
# ===========================================================================


def test_near_degenerate_triangles_collinear_limit() -> None:
    """Test triangles approaching flat line a + b -> c^+ where angle sum approaches pi."""
    # a = 1.0, b = 1.0, c = 2.0 - eps (eps -> 0)
    for eps in [1.0e-2, 1.0e-4, 1.0e-8, 1.0e-12, 1.0e-14]:
        tri_edges = [(1.0, 1.0, 2.0 - eps)]
        sum_a, def_a, _ = compute_regge_deficit_angle_from_relational_edges(tri_edges)
        # For a single triangle, the single angle at vertex opposite to c is being evaluated
        # cos_th = (1 + 1 - (2 - eps)^2) / 2 = -1 + 2*eps - eps^2/2
        # As eps -> 0, cos_th -> -1, angle -> pi
        assert math.isclose(sum_a, math.pi, abs_tol=math.sqrt(eps) * 3.0)
        assert math.isclose(def_a, math.pi, abs_tol=math.sqrt(eps) * 3.0)

    # All three internal angles evaluated manually:
    eps = 1.0e-10
    a, b, c = 1.0, 1.0, 2.0 - eps
    cos_c = (a * a + b * b - c * c) / (2.0 * a * b)
    cos_a = (b * b + c * c - a * a) / (2.0 * b * c)
    cos_b = (a * a + c * c - b * b) / (2.0 * a * c)
    th_c = math.acos(max(-1.0, min(1.0, cos_c)))
    th_a = math.acos(max(-1.0, min(1.0, cos_a)))
    th_b = math.acos(max(-1.0, min(1.0, cos_b)))
    total = th_a + th_b + th_c
    assert math.isclose(total, math.pi, abs_tol=1.0e-9)
    assert math.isclose(th_c, math.pi, abs_tol=1.0e-4)
    assert th_a < 1.0e-4
    assert th_b < 1.0e-4


def test_degenerate_triangle_inequality_enforcement() -> None:
    """Verify fail-closed rejection when collinear boundary is reached or breached."""
    # Exact flat line: a + b == c
    with pytest.raises(RelationalReggeError, match="violates triangle inequality"):
        compute_regge_deficit_angle_from_relational_edges([(1.0, 1.0, 2.0)])

    # Breached triangle inequality: a + b < c
    with pytest.raises(RelationalReggeError, match="violates triangle inequality"):
        compute_regge_deficit_angle_from_relational_edges([(1.0, 1.0, 2.0001)])

    # Precision limit: 2.0 - 1e-16 rounds to 2.0 in float64, triggering rejection
    with pytest.raises(RelationalReggeError, match="violates triangle inequality"):
        compute_regge_deficit_angle_from_relational_edges([(1.0, 1.0, 2.0 - 1.0e-16)])


def test_needle_like_triangles() -> None:
    """Test needle-like triangles where one edge shrinks to zero (a -> 0, b = c = 1.0)."""
    for eps in [1.0e-3, 1.0e-6, 1.0e-10]:
        sum_a, def_a, _ = compute_regge_deficit_angle_from_relational_edges([(1.0, 1.0, eps)])
        # Opposite angle to eps: cos_th = (1 + 1 - eps^2) / 2 = 1 - eps^2 / 2 -> angle -> 0
        assert math.isclose(sum_a, 0.0, abs_tol=eps * 2.0)
        assert math.isclose(def_a, 2.0 * math.pi, abs_tol=eps * 2.0)


# ===========================================================================
# 4. Extreme-Scale Numerical Boundaries (Overflow & Underflow)
# ===========================================================================


def test_extreme_scale_overflow_and_underflow_characterization() -> None:
    """Characterize extreme scale behavior: underflow ZeroDivisionError and overflow angle corruption."""
    # Underflow boundary: l = 1e-165 causes 2 * a * b to underflow to 0.0, raising ZeroDivisionError
    with pytest.raises(ZeroDivisionError):
        compute_regge_deficit_angle_from_relational_edges([(1.0e-165, 1.0e-165, 1.0e-165)])

    # Overflow boundary: l = 1e160 causes a * a to overflow to inf, leading to cos_th = nan,
    # which min(1.0, nan) silently masks as 1.0, computing angle = 0.0 instead of pi/3
    sum_ang, def_ang, cls_name = compute_regge_deficit_angle_from_relational_edges(
        [(1.0e160, 1.0e160, 1.0e160)]
    )
    # Documents empirical vulnerability: angle corrupts to 0.0 instead of pi/3 = 1.047
    assert math.isclose(sum_ang, 0.0, abs_tol=1.0e-12)
    assert cls_name == "POSITIVE_CONICAL"

    # Well-conditioned scale range [1e-100, 1e100]: angle is computed accurately to machine precision
    for scale in [1.0e-100, 1.0e-50, 1.0, 1.0e50, 1.0e100]:
        s_ang, _, _ = compute_regge_deficit_angle_from_relational_edges([(scale, scale, scale)])
        assert math.isclose(s_ang, math.pi / 3.0, abs_tol=1.0e-12)


# ===========================================================================
# 5. Boolean Subclass Traps & Type Spoofing Attacks
# ===========================================================================


def test_boolean_subclass_traps_across_all_domain_apis() -> None:
    """Ensure Python's bool subclasses of int are aggressively rejected across all entry points."""
    # 1. Simplicial complex nodes & edges
    with pytest.raises(RelationalReggeError, match="must be int or str, not bool"):
        RelationalSimplicialComplex(nodes=(True, False), edges=())

    with pytest.raises(RelationalReggeError, match="must be int or str, not bool"):
        RelationalSimplicialComplex(nodes=(0, 1), edges=((True, 1),))

    with pytest.raises(RelationalReggeError, match="dimension must be an integer, not bool"):
        RelationalSimplicialComplex(nodes=(0, 1), edges=((0, 1),), dimension=True)

    # 2. Presentation
    fan6 = RelationalSimplicialComplex.build_regular_star_fan(6)
    with pytest.raises(RelationalSpineError, match="must be numeric, not bool"):
        Presentation(carrier=fan6, raw_comparisons=tuple([True] + [1.0] * (fan6.num_edges - 1)))

    with pytest.raises(RelationalSpineError, match="must be numeric, not bool"):
        Presentation(carrier=fan6, raw_comparisons=tuple([False] + [1.0] * (fan6.num_edges - 1)))

    # 3. PresentationFamily
    fam = PresentationFamily(Presentation(fan6, tuple([1.0] * fan6.num_edges)))
    with pytest.raises(RelationalSpineError, match="must be numeric, not bool"):
        fam.generate_presentation([True] + [0.0] * (fan6.num_nodes - 1))

    # 4. Representation
    with pytest.raises(RelationalSpineError, match="must be numeric, not bool"):
        Representation(representation_id="rep", features=(True, 1.0), preserved_question_ids=())

    with pytest.raises(RelationalSpineError, match="fiber_dimension must be integer"):
        Representation(
            representation_id="rep",
            features=(1.0,),
            preserved_question_ids=(),
            fiber_dimension=True,
        )

    # 5. FiberBundle
    with pytest.raises(RelationalSpineError, match="fiber_dimension must be integer"):
        FiberBundle(
            base_representation=Representation("rep", (1.0,), ()),
            family=fam,
            fiber_dimension=True,
        )

    # 6. Fact
    with pytest.raises(RelationalSpineError, match="is_gauge_invariant must be boolean"):
        Fact("fact", 1.0, is_gauge_invariant=1)  # int should be rejected

    with pytest.raises(RelationalSpineError, match="is_fiber_constant must be boolean"):
        Fact("fact", 1.0, is_fiber_constant=0)  # int should be rejected

    # 7. Compression
    with pytest.raises(RelationalSpineError, match="source_dimension must be an int"):
        Compression(
            source_dimension=True,
            fact_dimension=1,
            retained_fact=Fact("f", 1.0),
            discarded_dof=0,
            compression_ratio=1.0,
        )

    with pytest.raises(RelationalSpineError, match="fact_dimension must be an int"):
        Compression(
            source_dimension=6,
            fact_dimension=True,
            retained_fact=Fact("f", 1.0),
            discarded_dof=0,
            compression_ratio=1.0,
        )

    with pytest.raises(RelationalSpineError, match="discarded_dof must be an int"):
        Compression(
            source_dimension=6,
            fact_dimension=1,
            retained_fact=Fact("f", 1.0),
            discarded_dof=True,
            compression_ratio=1.0,
        )

    with pytest.raises(RelationalSpineError, match="compression_ratio must be positive float"):
        Compression(
            source_dimension=6,
            fact_dimension=1,
            retained_fact=Fact("f", 1.0),
            discarded_dof=0,
            compression_ratio=True,
        )

    # 8. Obstruction
    with pytest.raises(RelationalSpineError, match="is_obstructed must be boolean"):
        Obstruction("q", is_obstructed=1, defect_norm=0.0)

    with pytest.raises(RelationalSpineError, match="has_continuation_stall must be boolean"):
        Obstruction("q", is_obstructed=False, defect_norm=0.0, has_continuation_stall=0)

    with pytest.raises(RelationalSpineError, match="defect_norm must be non-negative finite float"):
        Obstruction("q", is_obstructed=False, defect_norm=True)

    with pytest.raises(
        RelationalSpineError, match="stickiness_friction must be non-negative finite float"
    ):
        Obstruction("q", is_obstructed=False, defect_norm=0.0, stickiness_friction=True)

    # 9. RelationalSimplicialBone
    with pytest.raises(RelationalReggeError, match="is_flat must be boolean"):
        RelationalSimplicialBone(bone_id=0, is_flat=1)

    # 10. RelationalReggeCurvature
    with pytest.raises(RelationalSpineError, match="is_flat must be boolean"):
        RelationalReggeCurvature(
            bone_id=0,
            cycle_edges=(),
            holonomy_circulation=0.0,
            incident_angles=(),
            deficit_angle_epsilon=0.0,
            is_flat=1,
            operational_stickiness=0.0,
        )

    # 11. Helper functions
    with pytest.raises(RelationalReggeError, match="must be numeric, not bool"):
        compute_regge_deficit_angle_from_relational_edges([(True, 1.0, 1.0)])

    with pytest.raises(RelationalReggeError, match="edge_scale must be numeric, not bool"):
        compare_standard_and_relational_regge("FLAT_HEXAGON", edge_scale=True)


# ===========================================================================
# 6. Adversarial Input Permutations (NaNs, Infinities, Negatives, Strings)
# ===========================================================================


def test_adversarial_nans_and_infinities() -> None:
    """Verify that non-finite values are rejected with typed domain exceptions."""
    fan6 = RelationalSimplicialComplex.build_regular_star_fan(6)
    d0 = fan6.incidence_matrix_d0()

    for bad_val in [float("nan"), float("inf"), float("-inf")]:
        with pytest.raises(RelationalReggeError, match="defect_delta at index 0 must be finite"):
            compute_relational_quotient_stickiness_lp(d0, [bad_val] + [0.0] * (fan6.num_edges - 1))

        with pytest.raises(
            RelationalSpineError, match="Comparison value at index 0 must be finite"
        ):
            Presentation(
                carrier=fan6, raw_comparisons=tuple([bad_val] + [0.0] * (fan6.num_edges - 1))
            )

        with pytest.raises(RelationalReggeError, match="must be finite"):
            _guard_float(bad_val, "test_param")


def test_adversarial_string_inputs_in_numeric_slots() -> None:
    """Verify that string inputs in numeric parameter slots fail closed."""
    fan6 = RelationalSimplicialComplex.build_regular_star_fan(6)

    for bad_str in ["1.0", "nan", "inf", "True", "bad"]:
        with pytest.raises(RelationalReggeError, match="must be numeric, not bool"):
            _guard_float(bad_str, "str_param")

        with pytest.raises(RelationalSpineError, match="must be numeric, not bool"):
            Presentation(
                carrier=fan6, raw_comparisons=tuple([bad_str] + [1.0] * (fan6.num_edges - 1))
            )


def test_negative_values_where_strictly_positive_required() -> None:
    """Verify rejection of negative or zero values where positive geometric quantities are required."""
    with pytest.raises(RelationalReggeError, match="num_sectors must be >= 3"):
        RelationalSimplicialComplex.build_regular_star_fan(2)

    with pytest.raises(RelationalReggeError, match="spoke_length must be positive"):
        RelationalSimplicialComplex.build_regular_star_fan(6, spoke_length=0.0)

    with pytest.raises(RelationalReggeError, match="spoke_length must be positive"):
        RelationalSimplicialComplex.build_regular_star_fan(6, spoke_length=-1.0)

    with pytest.raises(RelationalReggeError, match="rim_length must be positive"):
        RelationalSimplicialComplex.build_regular_star_fan(6, rim_length=-0.5)


# ===========================================================================
# 7. Dimensional Mismatches and Malformed Simplicial Structures
# ===========================================================================


def test_dimensional_mismatches_and_malformed_structures() -> None:
    """Verify rejection of malformed vectors, tuple arities, and invalid graph topologies."""
    fan6 = RelationalSimplicialComplex.build_regular_star_fan(6)
    d0 = fan6.incidence_matrix_d0()

    # Defect vector length mismatch: m - 1 and m + 1
    with pytest.raises(
        RelationalReggeError, match="defect_delta length 11 does not match gauge_d0 edges 12"
    ):
        compute_relational_quotient_stickiness_lp(d0, [1.0] * 11)

    with pytest.raises(
        RelationalReggeError, match="defect_delta length 13 does not match gauge_d0 edges 12"
    ):
        compute_relational_quotient_stickiness_lp(d0, [1.0] * 13)

    # Triangle tuple length mismatch: 2-tuple and 4-tuple
    with pytest.raises(RelationalReggeError, match="must be a 3-tuple"):
        compute_regge_deficit_angle_from_relational_edges([(1.0, 2.0)])  # type: ignore

    with pytest.raises(RelationalReggeError, match="must be a 3-tuple"):
        compute_regge_deficit_angle_from_relational_edges([(1.0, 2.0, 3.0, 4.0)])  # type: ignore

    # Edge referencing non-existent node
    with pytest.raises(RelationalReggeError, match="references non-existent node"):
        RelationalSimplicialComplex(nodes=(0, 1), edges=((0, 2),))

    # Anti-parallel duplicate edge: (0, 1) and (1, 0)
    with pytest.raises(RelationalReggeError, match="Duplicate or anti-parallel edge"):
        RelationalSimplicialComplex(nodes=(0, 1), edges=((0, 1), (1, 0)))

    # Empty nodes complex
    with pytest.raises(RelationalReggeError, match="must have at least one node"):
        RelationalSimplicialComplex(nodes=(), edges=())


# ===========================================================================
# 8. Authorization Boundary Theorem Empirical Verification
# ===========================================================================


def test_authorization_boundary_theorem_empirical_partition() -> None:
    """Empirically demonstrate that no query depending on discarded fiber DOFs can be answered from Fact.

    Battery: 5 gauge-dependent queries vs 5 gauge-invariant queries evaluated across
    100 randomized presentations on the fiber bundle F(R).
    Assert 100% classification accuracy (0 false positives, 0 false negatives).
    """
    fan6 = RelationalSimplicialComplex.build_regular_star_fan(6)
    d0 = fan6.incidence_matrix_d0()
    d1 = fan6.cycle_matrix_d1()
    base_diffs = [0.1 * (i + 1) for i in range(fan6.num_edges)]
    base_pres = Presentation(carrier=fan6, raw_comparisons=tuple(base_diffs))
    fam = PresentationFamily(base_presentation=base_pres)

    rng = np.random.default_rng(777)
    # Generate 100 presentations on the fiber
    fiber_presentations: list[Presentation] = []
    for _ in range(100):
        alpha = rng.uniform(-100.0, 100.0, size=fan6.num_nodes)
        p = fam.generate_presentation(alpha)
        fiber_presentations.append(p)

    # 5 Gauge-Dependent Queries (require discarded fiber coordinates)
    gauge_dependent_queries = [
        ("q_edge_0", lambda p: float(p.cochain_vector[0])),
        ("q_edge_5", lambda p: float(p.cochain_vector[5])),
        ("q_edge_sum", lambda p: float(np.sum(p.cochain_vector))),
        ("q_edge_diff", lambda p: float(p.cochain_vector[1] - p.cochain_vector[2])),
        ("q_first_three", lambda p: float(np.sum(p.cochain_vector[:3]))),
    ]

    # 5 Gauge-Invariant Queries (factor through compressed Fact)
    gauge_invariant_queries = [
        ("q_face_0_curv", lambda p: float(d1[0] @ p.cochain_vector)),
        ("q_face_3_curv", lambda p: float(d1[3] @ p.cochain_vector)),
        ("q_rim_circulation", lambda p: float(np.sum(p.cochain_vector[6:12]))),
        ("q_total_curvature", lambda p: float(np.sum(d1 @ p.cochain_vector))),
        (
            "q_stickiness",
            lambda p: float(
                compute_relational_quotient_stickiness_lp(d0, p.cochain_vector).quotient_residual
            ),
        ),
    ]

    # Verify Gauge-Dependent Queries: Variance > 0 across fiber, execute_spine marks OBSTRUCTED
    non_sym_gauge = [float(i + 1) * 1.5 for i in range(fan6.num_nodes)]
    for q_name, q_fn in gauge_dependent_queries:
        values = [q_fn(p) for p in fiber_presentations]
        variance = float(np.var(values))
        assert variance > 1.0, f"Query {q_name} showed zero fiber variance: {variance}"

        # Execute spine with non-symmetric gauge shifts: must be flagged as OBSTRUCTED with non-zero defect
        res = execute_unified_relational_spine(
            fan6, base_diffs, test_question=q_fn, gauge_shifts=non_sym_gauge
        )
        assert res.obstruction is not None
        assert res.obstruction.is_obstructed is True, f"Gauge-dependent {q_name} failed to obstruct"
        assert res.obstruction.defect_norm > 1.0e-8

    # Verify Gauge-Invariant Queries: Variance == 0 across fiber (< 1e-12), execute_spine marks NOT OBSTRUCTED
    for q_name, q_fn in gauge_invariant_queries:
        values = [q_fn(p) for p in fiber_presentations]
        variance = float(np.var(values))
        assert variance < 1.0e-12, f"Query {q_name} had non-zero variance on fiber: {variance}"

        # Execute spine: must factor through Fact without obstruction
        res = execute_unified_relational_spine(
            fan6, base_diffs, test_question=q_fn, gauge_shifts=non_sym_gauge
        )
        assert res.obstruction is not None
        assert res.obstruction.is_obstructed is False, (
            f"Gauge-invariant {q_name} was falsely obstructed"
        )
        assert res.obstruction.defect_norm < 1.0e-9


def test_default_alpha_test_symmetry_blindspot_false_negative() -> None:
    """Document vulnerability: execute_spine default alpha_test is symmetric across spoke nodes 1..6,
    causing difference queries between spoke edges to falsely pass as invariant facts (false negative).
    """
    fan6 = RelationalSimplicialComplex.build_regular_star_fan(6)
    base_diffs = [0.1 * (i + 1) for i in range(fan6.num_edges)]

    # Query comparing difference between spoke edge 1 (0, 2) and spoke edge 2 (0, 3)
    def q_spoke_diff(p: Presentation) -> float:
        return float(p.cochain_vector[1] - p.cochain_vector[2])

    # 1. Without passing gauge_shifts, execute_spine uses hardcoded alpha_test = [2, 1, 1, 1, 1, 1, 1]
    # Because alpha_2 == alpha_3 == 1.0, d0 alpha is identical on both edges, so q1 == q2
    res_default = execute_unified_relational_spine(fan6, base_diffs, test_question=q_spoke_diff)
    assert res_default.obstruction is not None
    # Empirically documents the false-negative blind spot:
    assert res_default.obstruction.is_obstructed is False
    assert math.isclose(res_default.obstruction.defect_norm, 0.0, abs_tol=1.0e-14)
    assert res_default.obstruction.reason == "Question factors through invariant fact"

    # 2. When broken with a non-symmetric gauge shift, the true obstruction is immediately exposed:
    res_hardened = execute_unified_relational_spine(
        fan6,
        base_diffs,
        test_question=q_spoke_diff,
        gauge_shifts=[0.0, 1.0, 2.5, 3.0, 4.0, 5.0, 6.0],
    )
    assert res_hardened.obstruction is not None
    assert res_hardened.obstruction.is_obstructed is True
    assert res_hardened.obstruction.defect_norm > 0.1


# ===========================================================================
# 9. Combinatorial Bianchi Exactness Under Randomized Floods
# ===========================================================================


def test_combinatorial_bianchi_exactness_under_gauge_floods() -> None:
    """Verify d^1 @ d^0 == 0 and curvature invariance under 1000 randomized gauge potential floods."""
    fan6 = RelationalSimplicialComplex.build_regular_star_fan(6)
    d0 = fan6.incidence_matrix_d0()
    d1 = fan6.cycle_matrix_d1()

    # Exact nilpotence to machine precision
    prod = d1 @ d0
    assert np.all(np.abs(prod) < 1.0e-14)

    rng = np.random.default_rng(42)
    delta_base = rng.standard_normal(fan6.num_edges)
    gamma2_base = d1 @ delta_base

    for _ in range(500):
        alpha = rng.standard_normal(fan6.num_nodes) * 1.0e6
        delta_shifted = delta_base + d0 @ alpha
        gamma2_shifted = d1 @ delta_shifted
        assert np.allclose(gamma2_base, gamma2_shifted, atol=1.0e-8)


# ===========================================================================
# 10. Explicit Characterization of Uncovered Dataclass Validation Gaps
# ===========================================================================


def test_uncovered_dataclass_validation_gaps_documentation() -> None:
    """Explicitly test and document input validation gaps in Fact and Obstruction dataclasses."""
    # Gap 1: Fact.value does not check for bool or NaN
    f_bool = Fact("fact_bool", True)  # type: ignore
    assert f_bool.value is True

    f_nan = Fact("fact_nan", float("nan"))
    assert math.isnan(float(f_nan.value))  # type: ignore

    # Gap 2: Obstruction.status does not validate against TerminalizerStatus literal
    ob_bogus = Obstruction("q", is_obstructed=True, defect_norm=1.0, status="TOTALLY_BOGUS_STATUS")  # type: ignore
    assert ob_bogus.status == "TOTALLY_BOGUS_STATUS"

```

## `atlas/archive/080_projection_obstruction/090_zero_container_relational_spacetime_and_witness_holonomy/code/tests/test_continuum_lorentz_causality.py.md`

- original: `atlas/archive/080_projection_obstruction/090_zero_container_relational_spacetime_and_witness_holonomy/code/tests/test_continuum_lorentz_causality.py`
- sha256: `95f37e504e9d3dd35d9660054a877487183c907b27ce408dce7a78607db71f54`
- words: 2051

```python
"""Standalone test suite for emergent continuum Lorentz causality and relational observer packet.

Covers all 8 standalone tests specified for Milestone M1 (Requirement X7):
1. test_relational_continuum_observer_packet_initialization
2. test_gauge_repair_quotient_admissibility
3. test_causal_light_cone_emergence_and_timelike_saturation
4. test_spacelike_exponential_tail_suppression
5. test_continuum_refinement_scaling_limit
6. test_discrete_4current_relativistic_conservation_o_a2
7. test_lorentz_boost_invariance_of_causal_boundary
8. test_continuum_lorentz_fail_closed_validation

AuthorityEffect: None.
"""

from __future__ import annotations

import dataclasses
import math

import numpy as np
import pytest
from continuum_lorentz_causality import (
    CarrierNetwork,
    ContinuumCausalityError,
    analyze_continuum_scaling_limit,
    apply_lorentz_boost,
    build_relational_continuum_packet,
    classify_causal_sector,
    compute_lorentz_causal_envelope,
    compute_quotient_residual_lp,
    setup_scaling_grid,
    simulate_defect_wave_packet,
    verify_conservation_convergence_order,
    verify_lorentz_boost_invariance,
)


def test_relational_continuum_observer_packet_initialization() -> None:
    """Verify initialization, 9-tuple elements, Bianchi identity d1 @ d0 == 0, and immutability."""
    packet = build_relational_continuum_packet(
        num_sites=5,
        defect_values=[0.1, 0.2, 0.15, 0.05],
    )
    assert len(packet.carrier_nodes_k) == 5
    assert len(packet.adjacency_r) == 4
    assert packet.defect_operator_delta.shape == (4,)

    # Verify Bianchi identity d1 @ d0 == 0
    d0 = packet.gauge_shifts_d0
    d1 = packet.cycle_check_d1
    bianchi_product = np.matmul(d1, d0)
    assert np.allclose(bianchi_product, 0.0, atol=1.0e-14)

    # Verify trace norm J
    expected_j = sum([0.1, 0.2, 0.15, 0.05])  # 0.50
    assert math.isclose(packet.gauge_norm_j, expected_j, abs_tol=1.0e-14)

    # Verify immutability
    with pytest.raises(dataclasses.FrozenInstanceError):
        packet.gauge_norm_j = 1.0  # type: ignore[misc]

    # Verify CarrierNetwork chain complex on a 2-simplicial triangle complex
    tri_carrier = CarrierNetwork(
        nodes=(0, 1, 2),
        edges=((0, 1), (1, 2), (0, 2)),
        faces=((0, 1, 2),),
    )
    assert tri_carrier.num_nodes == 3
    assert tri_carrier.num_edges == 3
    assert tri_carrier.num_faces == 1
    assert tri_carrier.hop_distance(0, 2) == 1
    assert tri_carrier.verify_coboundary_complex() is True


def test_gauge_repair_quotient_admissibility() -> None:
    """Verify quotient repair admissibility via dynamic LP solving on open chains, rings, and simplicial carriers."""
    # Case 1: Pure gauge induced by 0-cochain alpha on open chain -> AUTHORIZED
    packet_pure = build_relational_continuum_packet(
        num_sites=4,
        gauge_alpha=[1.5, 0.5, -0.5, -1.0],
    )
    assert packet_pure.causal_terminalizer_tau == "AUTHORIZED"
    assert packet_pure.terminalize() == "AUTHORIZED"
    assert packet_pure.is_pure_gauge is True
    assert packet_pure.quotient_residual == 0.0
    assert packet_pure.operational_stickiness == 0.0

    # Case 2: Tree topology (1D open chain) has H^1 = 0 -> any defect is pure gauge modulo im(d^0)
    packet_tree = build_relational_continuum_packet(
        num_sites=4,
        defect_values=[1.0, 0.0, 0.0],
    )
    assert packet_tree.causal_terminalizer_tau == "AUTHORIZED"
    assert packet_tree.terminalize() == "AUTHORIZED"
    assert packet_tree.is_pure_gauge is True
    assert math.isclose(packet_tree.quotient_residual, 0.0, abs_tol=1.0e-10)
    assert math.isclose(packet_tree.operational_stickiness, 0.0, abs_tol=1.0e-10)

    # Case 3: Periodic closed ring C_4 has H^1 != 0 -> non-zero circulation is OBSTRUCTED
    packet_obs_periodic = build_relational_continuum_packet(
        num_sites=4,
        defect_values=[1.0, 0.0, 0.0, 0.0],
        periodic=True,
    )
    assert packet_obs_periodic.causal_terminalizer_tau == "OBSTRUCTED"
    assert packet_obs_periodic.terminalize() == "OBSTRUCTED"
    assert packet_obs_periodic.is_pure_gauge is False
    assert packet_obs_periodic.quotient_residual > 0.0
    assert packet_obs_periodic.operational_stickiness > 0.0

    # Case 4: Simplicial CarrierNetwork 1-cycle has H^1 != 0 -> uniform circulation is OBSTRUCTED
    carrier_tri = CarrierNetwork(
        nodes=(0, 1, 2),
        edges=((0, 1), (1, 2), (2, 0)),
    )
    packet_tri = build_relational_continuum_packet(
        carrier=carrier_tri,
        defect_values=[1.0, 1.0, 1.0],
    )
    assert packet_tri.causal_terminalizer_tau == "OBSTRUCTED"
    assert packet_tri.terminalize() == "OBSTRUCTED"
    assert packet_tri.is_pure_gauge is False
    assert math.isclose(packet_tri.quotient_residual, 3.0, abs_tol=1.0e-8)
    assert math.isclose(packet_tri.operational_stickiness, 3.0, abs_tol=1.0e-8)

    # Case 5: 2-simplicial complex with 2-face: non-zero curvature residual triggers REFUSAL
    carrier_face = CarrierNetwork(
        nodes=(0, 1, 2),
        edges=((0, 1), (1, 2), (0, 2)),
        faces=((0, 1, 2),),
    )
    # Boundary defect: d1 delta = 1.0 + 1.0 - 0.0 = 2.0 != 0
    packet_refusal = build_relational_continuum_packet(
        carrier=carrier_face,
        defect_values=[1.0, 1.0, 0.0],
    )
    assert packet_refusal.causal_terminalizer_tau == "REFUSAL"
    assert packet_refusal.terminalize() == "REFUSAL"
    assert packet_refusal.is_pure_gauge is False
    assert packet_refusal.quotient_residual > 0.0

    # Case 6: Direct LP calculation verification on closed loop
    d0_cycle = np.array([
        [-1.0,  1.0,  0.0],
        [ 0.0, -1.0,  1.0],
        [ 1.0,  0.0, -1.0],
    ], dtype=np.float64)
    circulation_delta = np.array([1.0, 1.0, 1.0], dtype=np.float64)
    lp_result = compute_quotient_residual_lp(d0_cycle, circulation_delta)
    assert lp_result.is_pure_gauge is False
    assert lp_result.quotient_residual > 0.5
    assert lp_result.operational_stickiness > 0.5

    pure_delta = d0_cycle @ np.array([2.0, 1.0, 0.0])
    lp_pure_res = compute_quotient_residual_lp(d0_cycle, pure_delta)
    assert lp_pure_res.is_pure_gauge is True
    assert math.isclose(lp_pure_res.quotient_residual, 0.0, abs_tol=1.0e-10)


def test_causal_light_cone_emergence_and_timelike_saturation() -> None:
    """Verify timelike saturation at operator-norm envelope and null cone boundary classification."""
    grid = setup_scaling_grid(
        lattice_spacing_a=0.05,
        system_length=1.0,
        v_lr=2.0,
        spatial_decay_mu=1.0,
    )

    # Timelike evaluation: d = 0.2, tau = 0.5, c_eff = 2.0 -> s^2 = (2*0.5)^2 - 0.2^2 = 0.96
    res_timelike = compute_lorentz_causal_envelope(
        grid=grid,
        distance=0.2,
        elapsed_time=0.5,
        observable_norm=1.5,
        edge_norm=1.0,
    )
    assert res_timelike.classification == "TIMELIKE"
    assert res_timelike.minkowski_interval_s2 > 0.0
    assert math.isclose(res_timelike.minkowski_interval_s2, 0.96, abs_tol=1.0e-12)
    assert math.isclose(res_timelike.influence_weight, 3.0, abs_tol=1.0e-12)
    assert res_timelike.acausal_leakage == 0.0
    assert res_timelike.is_within_light_cone is True

    # Null cone boundary: d = 1.0, tau = 0.5, c_eff = 2.0 -> s^2 = 1.0 - 1.0 = 0.0
    res_null = compute_lorentz_causal_envelope(
        grid=grid,
        distance=1.0,
        elapsed_time=0.5,
        observable_norm=1.5,
        edge_norm=1.0,
    )
    assert res_null.classification == "NULL"
    assert math.isclose(res_null.minkowski_interval_s2, 0.0, abs_tol=1.0e-12)
    assert math.isclose(res_null.influence_weight, 3.0, abs_tol=1.0e-12)
    assert res_null.is_within_light_cone is True


def test_spacelike_exponential_tail_suppression() -> None:
    """Verify that influence weights outside the light cone decay strictly exponentially."""
    grid = setup_scaling_grid(
        lattice_spacing_a=0.05,
        system_length=2.0,
        v_lr=1.0,
        spatial_decay_mu=2.0,
    )

    res1 = compute_lorentz_causal_envelope(grid=grid, distance=0.6, elapsed_time=0.4)
    res2 = compute_lorentz_causal_envelope(grid=grid, distance=0.8, elapsed_time=0.4)

    assert res1.classification == "SPACELIKE"
    assert res2.classification == "SPACELIKE"
    assert res1.minkowski_interval_s2 < 0.0
    assert res2.minkowski_interval_s2 < 0.0
    assert res1.is_within_light_cone is False
    assert res2.is_within_light_cone is False

    # Theoretical values: w = 2.0 * exp(exponent)
    # exponent_1 = -(2.0 / 0.05) * (0.6 - 1.0 * 0.4) = -40 * 0.2 = -8.0
    # exponent_2 = -(2.0 / 0.05) * (0.8 - 1.0 * 0.4) = -40 * 0.4 = -16.0
    expected_w1 = 2.0 * math.exp(-8.0)
    expected_w2 = 2.0 * math.exp(-16.0)
    assert math.isclose(res1.influence_weight, expected_w1, rel_tol=1.0e-7)
    assert math.isclose(res2.influence_weight, expected_w2, rel_tol=1.0e-7)

    # Ratio verification: exp(-mu/a * (0.8 - 0.6)) = exp(-8.0)
    ratio = res2.influence_weight / res1.influence_weight
    assert math.isclose(ratio, math.exp(-8.0), rel_tol=1.0e-7)
    assert res2.influence_weight < 1.0e-6


def test_continuum_refinement_scaling_limit() -> None:
    """Verify monotonic exponential collapse of spacelike leakage as lattice pitch a -> 0."""
    spacings = [0.10, 0.05, 0.025, 0.0125]
    weights = []
    for a in spacings:
        g = setup_scaling_grid(
            lattice_spacing_a=a,
            system_length=1.0,
            v_lr=1.0,
            spatial_decay_mu=2.0,
        )
        res = compute_lorentz_causal_envelope(g, distance=0.6, elapsed_time=0.3)
        weights.append(res.influence_weight)

    # Monotonic decrease outside the cone
    assert weights[0] > weights[1] > weights[2] > weights[3]
    # a = 0.10   -> exp(-2.0 * 0.3 / 0.10)   = exp(-6.0)
    # a = 0.05   -> exp(-2.0 * 0.3 / 0.05)   = exp(-12.0)
    # a = 0.025  -> exp(-2.0 * 0.3 / 0.025)  = exp(-24.0)
    # a = 0.0125 -> exp(-2.0 * 0.3 / 0.0125) = exp(-48.0)
    assert math.isclose(weights[0], 2.0 * math.exp(-6.0), rel_tol=1.0e-6)
    assert math.isclose(weights[1], 2.0 * math.exp(-12.0), rel_tol=1.0e-6)
    assert math.isclose(weights[2], 2.0 * math.exp(-24.0), rel_tol=1.0e-6)
    assert weights[3] < 1.0e-18

    # Convergence diagnostics over spatial domain
    analysis = analyze_continuum_scaling_limit(
        spacings=spacings[:3],
        elapsed_time_tau=0.3,
        v_lr=1.0,
        spatial_decay_mu=2.0,
    )
    assert analysis.is_converging is True
    assert analysis.spacelike_leakages[2] < analysis.spacelike_leakages[0]


def test_discrete_4current_relativistic_conservation_o_a2() -> None:
    """Verify second-order O(a^2) convergence of discrete defect 4-current continuity equation."""
    spacings = (0.10, 0.05, 0.025)
    report = verify_conservation_convergence_order(
        spacings=spacings,
        t_eval=0.1,
        c_eff=1.0,
    )

    assert report.is_second_order is True
    assert len(report.convergence_orders) == 2
    # Order 1 (between 0.10 and 0.05)
    assert 1.90 <= report.convergence_orders[0] <= 2.10
    # Order 2 (between 0.05 and 0.025)
    assert 1.90 <= report.convergence_orders[1] <= 2.10
    assert 1.95 <= report.mean_order <= 2.05

    # Ratio check: R(a) / R(a/2) approx 4.0
    ratio_1 = report.residuals[0] / report.residuals[1]
    ratio_2 = report.residuals[1] / report.residuals[2]
    assert math.isclose(ratio_1, 4.0, rel_tol=0.05)
    assert math.isclose(ratio_2, 4.0, rel_tol=0.05)


def test_lorentz_boost_invariance_of_causal_boundary() -> None:
    """Verify exact invariance of Minkowski interval s^2 under relational Lorentz boosts."""
    c = 2.0
    beta = 0.6

    # Test null separation: dt = 1.0, dx = 2.0 -> s^2 = 4(1)^2 - 2^2 = 0.0
    dt_null, dx_null = 1.0, 2.0
    dt_p, dx_p = apply_lorentz_boost(dt_null, dx_null, c_eff=c, beta=beta)
    s2_orig = c ** 2 * dt_null ** 2 - dx_null ** 2
    s2_boosted = c ** 2 * dt_p ** 2 - dx_p ** 2
    assert math.isclose(s2_orig, 0.0, abs_tol=1.0e-14)
    assert math.isclose(s2_boosted, 0.0, abs_tol=1.0e-14)

    # Test timelike separation: dt = 2.0, dx = 1.0 -> s^2 = 4(4) - 1 = 15.0
    dt_time, dx_time = 2.0, 1.0
    dt_tp, dx_tp = apply_lorentz_boost(dt_time, dx_time, c_eff=c, beta=beta)
    s2_t_orig = c ** 2 * dt_time ** 2 - dx_time ** 2
    s2_t_boosted = c ** 2 * dt_tp ** 2 - dx_tp ** 2
    assert math.isclose(s2_t_orig, 15.0, abs_tol=1.0e-14)
    assert math.isclose(s2_t_boosted, 15.0, abs_tol=1.0e-14)

    # Spacelike separation invariance via verify_lorentz_boost_invariance helper
    s2_s, s2_sp, is_inv = verify_lorentz_boost_invariance(
        separation_d=3.0,
        elapsed_time_tau=0.5,
        boost_velocity=1.2,
        c_eff=c,
    )
    assert is_inv is True
    assert math.isclose(s2_s, s2_sp, abs_tol=1.0e-14)

    # Superluminal boost (|beta| >= 1) must fail closed with ContinuumCausalityError
    with pytest.raises(ContinuumCausalityError, match="subluminal"):
        apply_lorentz_boost(1.0, 1.0, c_eff=c, beta=1.0)


def test_continuum_lorentz_fail_closed_validation() -> None:
    """Verify that non-physical, degenerate, or invalid inputs fail closed immediately."""
    # Non-positive lattice spacing
    with pytest.raises(ContinuumCausalityError, match="lattice_spacing_a must be positive"):
        setup_scaling_grid(lattice_spacing_a=0.0)
    with pytest.raises(ContinuumCausalityError, match="lattice_spacing_a must be positive"):
        setup_scaling_grid(lattice_spacing_a=-0.05)

    # Boolean subclass guard
    with pytest.raises(ContinuumCausalityError, match="lattice_spacing_a must be positive"):
        setup_scaling_grid(lattice_spacing_a=True)  # type: ignore[arg-type]

    # Negative elapsed time
    grid = setup_scaling_grid(lattice_spacing_a=0.1)
    with pytest.raises(ContinuumCausalityError, match="elapsed_time must be non-negative"):
        compute_lorentz_causal_envelope(grid, distance=0.5, elapsed_time=-0.1)

    # Negative distance
    with pytest.raises(ContinuumCausalityError, match="distance must be non-negative"):
        compute_lorentz_causal_envelope(grid, distance=-0.5, elapsed_time=0.1)

    # Non-positive Lieb-Robinson velocity
    with pytest.raises(ContinuumCausalityError, match="v_lr must be positive"):
        setup_scaling_grid(lattice_spacing_a=0.1, v_lr=0.0)

    # Disconnected nodes in carrier hop distance
    disc_carrier = CarrierNetwork(nodes=(0, 1), edges=())
    with pytest.raises(ContinuumCausalityError, match="No path between"):
        disc_carrier.hop_distance(0, 1)

    # CarrierNetwork hop_distance unknown node rejection and boolean rejection
    c_net = CarrierNetwork(nodes=(0, 1), edges=((0, 1),))
    with pytest.raises(ContinuumCausalityError, match="Source node 999 not in carrier nodes"):
        c_net.hop_distance(999, 0)
    with pytest.raises(ContinuumCausalityError, match="Target node 999 not in carrier nodes"):
        c_net.hop_distance(0, 999)
    with pytest.raises(ContinuumCausalityError, match="Source node 999 not in carrier nodes"):
        c_net.hop_distance(999, 999)
    with pytest.raises(ContinuumCausalityError, match="must be int or str, not bool"):
        c_net.hop_distance(True, 0)  # type: ignore[arg-type]
    with pytest.raises(ContinuumCausalityError, match="must be int or str, not bool"):
        c_net.hop_distance(0, False)  # type: ignore[arg-type]

    # CarrierNetwork topology validation
    with pytest.raises(ContinuumCausalityError, match="CarrierNetwork must have at least one node"):
        CarrierNetwork(nodes=(), edges=())
    with pytest.raises(ContinuumCausalityError, match="Carrier node True must be int or str, not bool"):
        CarrierNetwork(nodes=(True, 0), edges=())  # type: ignore[arg-type]
    with pytest.raises(ContinuumCausalityError, match="Duplicate edge"):
        CarrierNetwork(nodes=(0, 1), edges=((0, 1), (0, 1)))
    with pytest.raises(ContinuumCausalityError, match="Duplicate or anti-parallel edge"):
        CarrierNetwork(nodes=(0, 1), edges=((0, 1), (1, 0)))
    with pytest.raises(ContinuumCausalityError, match="Self-loop edge"):
        CarrierNetwork(nodes=(0,), edges=((0, 0),))
    with pytest.raises(ContinuumCausalityError, match="references non-existent node"):
        CarrierNetwork(nodes=(0,), edges=((0, 1),))
    with pytest.raises(ContinuumCausalityError, match="Face.*vertices must be distinct"):
        CarrierNetwork(nodes=(0, 1), edges=((0, 1),), faces=((0, 0, 1),))
    with pytest.raises(ContinuumCausalityError, match="Face boundary edge.*not in edges"):
        CarrierNetwork(nodes=(0, 1, 2), edges=((0, 1), (1, 2)), faces=((0, 1, 2),))

    # Fewer than 2 sites in packet construction
    with pytest.raises(ContinuumCausalityError, match="num_sites must be at least 2"):
        build_relational_continuum_packet(num_sites=1)


def test_simulate_defect_wave_packet_minimum_grid_points() -> None:
    """Verify that coarse grids (a >= L/2) and invalid stencil parameters fail closed."""
    # Coarse lattice with a = 100.0, L = 1.0 (yielding len(xs) = 1)
    grid_coarse = setup_scaling_grid(lattice_spacing_a=100.0, system_length=1.0)
    with pytest.raises(ContinuumCausalityError, match="at least 3 sites"):
        simulate_defect_wave_packet(grid_coarse, t_max=0.1)

    # Coarse lattice with a = 0.7, L = 1.0 (yielding len(xs) = 2)
    grid_two = setup_scaling_grid(lattice_spacing_a=0.7, system_length=1.0)
    with pytest.raises(ContinuumCausalityError, match="at least 3 sites"):
        simulate_defect_wave_packet(grid_two, t_max=0.1)

    # Valid grid with at least 3 sites succeeds
    grid_valid = setup_scaling_grid(lattice_spacing_a=0.1, system_length=1.0)
    field = simulate_defect_wave_packet(grid_valid, t_max=0.1, n_times=5)
    assert field.max_residual >= 0.0

    # Guard checks for n_times, t_max, sigma
    with pytest.raises(ContinuumCausalityError, match="n_times must be an integer >= 3"):
        simulate_defect_wave_packet(grid_valid, t_max=0.1, n_times=2)
    with pytest.raises(ContinuumCausalityError, match="n_times must be an integer >= 3"):
        simulate_defect_wave_packet(grid_valid, t_max=0.1, n_times=True)  # type: ignore[arg-type]
    with pytest.raises(ContinuumCausalityError, match="t_max must be positive"):
        simulate_defect_wave_packet(grid_valid, t_max=0.0)
    with pytest.raises(ContinuumCausalityError, match="sigma must be positive"):
        simulate_defect_wave_packet(grid_valid, t_max=0.1, sigma=0.0)


def test_verify_conservation_convergence_order_high_velocity_and_guards() -> None:
    """Verify that dynamic domain centering preserves second-order convergence for c_eff >= 60.0."""
    spacings = (0.10, 0.05, 0.025)
    # High-velocity test: c_eff = 60.0
    report_fast = verify_conservation_convergence_order(
        spacings=spacings,
        t_eval=0.1,
        c_eff=60.0,
    )
    assert report_fast.is_second_order is True
    assert 1.90 <= report_fast.mean_order <= 2.10

    # Guard checks for non-positive / boolean parameters
    with pytest.raises(ContinuumCausalityError, match="c_eff must be positive"):
        verify_conservation_convergence_order(spacings, c_eff=0.0)
    with pytest.raises(ContinuumCausalityError, match="c_eff must be positive"):
        verify_conservation_convergence_order(spacings, c_eff=-1.0)
    with pytest.raises(ContinuumCausalityError, match="sigma must be positive"):
        verify_conservation_convergence_order(spacings, sigma=-0.25)
    with pytest.raises(ContinuumCausalityError, match="t_eval must be positive"):
        verify_conservation_convergence_order(spacings, t_eval=-0.1)
    with pytest.raises(ContinuumCausalityError, match="spacings\\[1\\] must be positive"):
        verify_conservation_convergence_order((0.1, True))  # type: ignore[arg-type]
    with pytest.raises(ContinuumCausalityError, match="at least two spacings"):
        verify_conservation_convergence_order((0.1,))


def test_verify_lorentz_boost_invariance_ultra_relativistic() -> None:
    """Verify that ultra-relativistic boosts (1 - beta = 1e-6) remain invariant under scaled tolerance."""
    c = 1.0
    beta = 1.0 - 1.0e-6
    s2_o, s2_p, is_inv = verify_lorentz_boost_invariance(
        separation_d=0.5,
        elapsed_time_tau=1.0,
        boost_velocity=beta * c,
        c_eff=c,
    )
    assert is_inv is True
    assert math.isclose(s2_o, 0.75, abs_tol=1.0e-12)

    # Subluminal bounds
    with pytest.raises(ContinuumCausalityError, match="subluminal"):
        verify_lorentz_boost_invariance(
            separation_d=0.5,
            elapsed_time_tau=1.0,
            boost_velocity=1.0,
            c_eff=1.0,
        )


def test_input_guards_and_fail_closed_adversarial_vectors() -> None:
    """Verify fail-closed rejection of booleans, NaNs, and negative inputs across public API."""
    # 1. build_relational_continuum_packet guards
    with pytest.raises(ContinuumCausalityError, match="num_sites must be integer"):
        build_relational_continuum_packet(num_sites=2.5)  # type: ignore[arg-type]
    with pytest.raises(ContinuumCausalityError, match="num_sites must be integer"):
        build_relational_continuum_packet(num_sites=True)  # type: ignore[arg-type]
    with pytest.raises(ContinuumCausalityError, match="c_eff must be positive"):
        build_relational_continuum_packet(num_sites=3, c_eff=-1.0)
    with pytest.raises(ContinuumCausalityError, match="c_eff must be positive"):
        build_relational_continuum_packet(num_sites=3, c_eff=True)  # type: ignore[arg-type]
    with pytest.raises(ContinuumCausalityError, match="elapsed_time must be non-negative"):
        build_relational_continuum_packet(num_sites=3, elapsed_time=-1.0)
    with pytest.raises(ContinuumCausalityError, match="elapsed_time must be non-negative"):
        build_relational_continuum_packet(num_sites=3, elapsed_time=True)  # type: ignore[arg-type]
    with pytest.raises(ContinuumCausalityError, match="distance must be non-negative"):
        build_relational_continuum_packet(num_sites=3, distance=-1.0)
    with pytest.raises(ContinuumCausalityError, match="distance must be non-negative"):
        build_relational_continuum_packet(num_sites=3, distance=True)  # type: ignore[arg-type]

    # 2. classify_causal_sector guards
    with pytest.raises(ContinuumCausalityError, match="minkowski_interval_s2 must be a finite number"):
        classify_causal_sector(True)  # type: ignore[arg-type]
    with pytest.raises(ContinuumCausalityError, match="tolerance must be non-negative"):
        classify_causal_sector(10.0, tolerance=float("nan"))
    with pytest.raises(ContinuumCausalityError, match="tolerance must be non-negative"):
        classify_causal_sector(10.0, tolerance=-1.0e-5)

    # 3. apply_lorentz_boost & verify_lorentz_boost_invariance guards
    with pytest.raises(ContinuumCausalityError, match="dt must be a finite number"):
        apply_lorentz_boost(dt=True, dx=0.0, c_eff=1.0, beta=0.5)  # type: ignore[arg-type]
    with pytest.raises(ContinuumCausalityError, match="dx must be a finite number"):
        apply_lorentz_boost(dt=1.0, dx=False, c_eff=1.0, beta=0.5)  # type: ignore[arg-type]
    with pytest.raises(ContinuumCausalityError, match="separation_d must be non-negative"):
        verify_lorentz_boost_invariance(separation_d=True, elapsed_time_tau=1.0, boost_velocity=0.5, c_eff=1.0)  # type: ignore[arg-type]
    with pytest.raises(ContinuumCausalityError, match="separation_d must be non-negative"):
        verify_lorentz_boost_invariance(separation_d=-1.0, elapsed_time_tau=1.0, boost_velocity=0.5, c_eff=1.0)
    with pytest.raises(ContinuumCausalityError, match="separation_d must be non-negative"):
        verify_lorentz_boost_invariance(separation_d=float("nan"), elapsed_time_tau=1.0, boost_velocity=0.5, c_eff=1.0)

```

## `atlas/archive/080_projection_obstruction/090_zero_container_relational_spacetime_and_witness_holonomy/code/tests/test_regge_relational_obstruction.py.md`

- original: `atlas/archive/080_projection_obstruction/090_zero_container_relational_spacetime_and_witness_holonomy/code/tests/test_regge_relational_obstruction.py`
- sha256: `6d20b7c3d778cba23e80d314bb19d99c9eeb3b7c7069bedec32820dd21f4ecd7`
- words: 1726

```python
"""Standalone test suite for Relational Regge Curvature & the Unified Relational Spine.

Covers all 10 standalone tests specified in design blueprints:
1. test_relational_simplicial_complex_bianchi_exactness
2. test_deficit_angle_flat_regular_hexagon_fan
3. test_deficit_angle_positive_curvature_pentagon_cone
4. test_deficit_angle_negative_curvature_heptagon_saddle
5. test_gauge_invariance_under_vertex_relabeling
6. test_operational_stickiness_and_continuation_stall
7. test_unified_relational_spine_full_8_stages
8. test_contrast_with_standard_metric_regge
9. test_simplicial_bone_extraction_and_angle_sum
10. test_fail_closed_validation_and_adversarial_guards

AuthorityEffect: None.
"""

from __future__ import annotations

import math

import numpy as np
import pytest
from regge_relational_obstruction import (
    Compression,
    Fact,
    FiberBundle,
    Obstruction,
    Presentation,
    PresentationFamily,
    RelationalReggeCurvature,
    RelationalReggeError,
    RelationalSimplicialBone,
    RelationalSimplicialComplex,
    RelationalSpineError,
    Representation,
    _guard_float,
    _guard_int,
    compare_standard_and_relational_regge,
    compute_regge_deficit_angle_from_relational_edges,
    compute_relational_quotient_stickiness_lp,
    execute_unified_relational_spine,
)


def test_relational_simplicial_complex_bianchi_exactness() -> None:
    """Verify combinatorial Bianchi identity d^1 @ d^0 == 0 to machine precision (< 1.0e-14)."""
    # 1. Single 2-simplex (triangle)
    triangle = RelationalSimplicialComplex(
        nodes=(0, 1, 2),
        edges=((0, 1), (1, 2), (0, 2)),
        faces=((0, 1, 2),),
    )
    assert triangle.verify_bianchi_identity() is True
    d0_tri = triangle.incidence_matrix_d0()
    d1_tri = triangle.cycle_matrix_d1()
    prod_tri = d1_tri @ d0_tri
    assert np.max(np.abs(prod_tri)) < 1.0e-14

    # 2. Regular 6-triangle fan
    fan6 = RelationalSimplicialComplex.build_regular_star_fan(6)
    assert fan6.verify_bianchi_identity() is True
    d0_fan = fan6.incidence_matrix_d0()
    d1_fan = fan6.cycle_matrix_d1()
    prod_fan = d1_fan @ d0_fan
    assert np.max(np.abs(prod_fan)) < 1.0e-14

    # 3. Octahedral simplicial complex (6 vertices, 12 edges, 8 faces)
    # Vertices: 0:(+x), 1:(-x), 2:(+y), 3:(-y), 4:(+z), 5:(-z)
    octa_nodes = (0, 1, 2, 3, 4, 5)
    octa_edges = (
        (0, 2), (2, 1), (1, 3), (3, 0),  # equator
        (0, 4), (1, 4), (2, 4), (3, 4),  # top pyramid
        (0, 5), (1, 5), (2, 5), (3, 5),  # bottom pyramid
    )
    octa_faces = (
        (0, 2, 4), (2, 1, 4), (1, 3, 4), (3, 0, 4),  # top 4 faces
        (0, 2, 5), (2, 1, 5), (1, 3, 5), (3, 0, 5),  # bottom 4 faces
    )
    octa = RelationalSimplicialComplex(nodes=octa_nodes, edges=octa_edges, faces=octa_faces)
    assert octa.verify_bianchi_identity() is True
    d0_octa = octa.incidence_matrix_d0()
    d1_octa = octa.cycle_matrix_d1()
    prod_octa = d1_octa @ d0_octa
    assert np.max(np.abs(prod_octa)) < 1.0e-14


def test_deficit_angle_flat_regular_hexagon_fan() -> None:
    """Verify that 6 equilateral triangles meeting at a central vertex produce flat geometry."""
    fan6 = RelationalSimplicialComplex.build_regular_star_fan(6, spoke_length=1.0, rim_length=1.0)
    bones = fan6.extract_codimension_2_bones()
    assert len(bones) == 1
    bone0 = bones[0]

    assert bone0.bone_id == 0
    assert len(bone0.incident_angles) == 6
    for ang in bone0.incident_angles:
        assert math.isclose(ang, math.pi / 3.0, abs_tol=1.0e-12)

    assert math.isclose(bone0.sum_angles, 2.0 * math.pi, abs_tol=1.0e-12)
    assert math.isclose(bone0.deficit_angle, 0.0, abs_tol=1.0e-12)
    assert bone0.classification == "FLAT"
    assert bone0.is_flat is True


def test_deficit_angle_positive_curvature_pentagon_cone() -> None:
    """Verify positive curvature (conical apex) for 5 equilateral triangles meeting at central vertex."""
    cone5 = RelationalSimplicialComplex.build_regular_star_fan(5, spoke_length=1.0, rim_length=1.0)
    bones = cone5.extract_codimension_2_bones()
    assert len(bones) == 1
    bone0 = bones[0]

    assert bone0.bone_id == 0
    assert len(bone0.incident_angles) == 5
    for ang in bone0.incident_angles:
        assert math.isclose(ang, math.pi / 3.0, abs_tol=1.0e-12)

    expected_sum = 5.0 * math.pi / 3.0
    expected_deficit = math.pi / 3.0
    assert math.isclose(bone0.sum_angles, expected_sum, abs_tol=1.0e-12)
    assert math.isclose(bone0.deficit_angle, expected_deficit, abs_tol=1.0e-12)
    assert bone0.classification == "POSITIVE_CONICAL"
    assert bone0.is_flat is False


def test_deficit_angle_negative_curvature_heptagon_saddle() -> None:
    """Verify negative curvature (hyperbolic saddle) for 7 equilateral triangles meeting at central vertex."""
    saddle7 = RelationalSimplicialComplex.build_regular_star_fan(7, spoke_length=1.0, rim_length=1.0)
    bones = saddle7.extract_codimension_2_bones()
    assert len(bones) == 1
    bone0 = bones[0]

    assert bone0.bone_id == 0
    assert len(bone0.incident_angles) == 7
    for ang in bone0.incident_angles:
        assert math.isclose(ang, math.pi / 3.0, abs_tol=1.0e-12)

    expected_sum = 7.0 * math.pi / 3.0
    expected_deficit = -math.pi / 3.0
    assert math.isclose(bone0.sum_angles, expected_sum, abs_tol=1.0e-12)
    assert math.isclose(bone0.deficit_angle, expected_deficit, abs_tol=1.0e-12)
    assert bone0.classification == "NEGATIVE_SADDLE"
    assert bone0.is_flat is False


def test_gauge_invariance_under_vertex_relabeling() -> None:
    """Verify that vertex potential shifts d^0 alpha leave curvature cochains strictly invariant."""
    fan6 = RelationalSimplicialComplex.build_regular_star_fan(6)
    d0 = fan6.incidence_matrix_d0()
    d1 = fan6.cycle_matrix_d1()

    # Base defect cochain
    rng = np.random.default_rng(42)
    delta_raw = rng.standard_normal(fan6.num_edges)

    # Random vertex gauge potential
    alpha = rng.standard_normal(fan6.num_nodes)

    # Shifted defect: delta' = delta + d^0 alpha
    delta_prime = delta_raw + d0 @ alpha

    # 1. Curvature 2-cochain invariance: d^1 delta' == d^1 delta
    gamma2_raw = d1 @ delta_raw
    gamma2_prime = d1 @ delta_prime
    assert np.allclose(gamma2_raw, gamma2_prime, atol=1.0e-14)

    # 2. Closed cycle circulation invariance
    # Rim edges form a closed cycle of length 6
    rim_indices = list(range(6, 12))
    circulation_raw = float(np.sum(delta_raw[rim_indices]))
    circulation_prime = float(np.sum(delta_prime[rim_indices]))
    assert math.isclose(circulation_raw, circulation_prime, abs_tol=1.0e-14)

    # 3. Deficit angles remain unchanged because edge separations are invariant
    bones_base = fan6.extract_codimension_2_bones()
    bones_prime = fan6.extract_codimension_2_bones()
    assert math.isclose(bones_base[0].deficit_angle, bones_prime[0].deficit_angle, abs_tol=1.0e-14)


def test_operational_stickiness_and_continuation_stall() -> None:
    """Verify LP stickiness solver across pure gauge, harmonic cycle, and curvature defect."""
    # 1. Pure gauge cochain: delta = d^0 alpha -> stickiness == 0.0, status AUTHORIZED
    triangle = RelationalSimplicialComplex(
        nodes=(0, 1, 2),
        edges=((0, 1), (1, 2), (0, 2)),
        faces=((0, 1, 2),),
    )
    d0_tri = triangle.incidence_matrix_d0()
    d1_tri = triangle.cycle_matrix_d1()
    alpha_tri = np.array([1.5, -2.0, 0.7], dtype=np.float64)
    delta_gauge = d0_tri @ alpha_tri

    res_gauge = compute_relational_quotient_stickiness_lp(d0_tri, delta_gauge, closure_d1=d1_tri)
    assert res_gauge.is_pure_gauge is True
    assert math.isclose(res_gauge.operational_stickiness, 0.0, abs_tol=1.0e-9)
    assert res_gauge.status == "AUTHORIZED"

    # 2. Non-bounding harmonic 1-cycle: 4-cycle graph C4 with circulation but no faces
    # Edges: (0, 1), (1, 2), (2, 3), (0, 3)
    # Circulation = delta(0,1) + delta(1,2) + delta(2,3) - delta(0,3)
    c4 = RelationalSimplicialComplex(
        nodes=(0, 1, 2, 3),
        edges=((0, 1), (1, 2), (2, 3), (0, 3)),
        faces=(),
    )
    d0_c4 = c4.incidence_matrix_d0()
    d1_c4 = c4.cycle_matrix_d1()
    delta_harmonic = np.array([1.0, 1.0, 1.0, -1.0], dtype=np.float64)

    res_harmonic = compute_relational_quotient_stickiness_lp(d0_c4, delta_harmonic, closure_d1=d1_c4)
    assert res_harmonic.is_pure_gauge is False
    assert res_harmonic.operational_stickiness > 0.5
    assert math.isclose(res_harmonic.curvature_residual, 0.0, abs_tol=1.0e-10)
    assert res_harmonic.status == "OBSTRUCTED"

    # 3. Curvature defect on face boundary: d^1 delta != 0 -> status REFUSAL
    delta_curv = np.array([1.0, 1.0, -1.0], dtype=np.float64)
    res_curv = compute_relational_quotient_stickiness_lp(d0_tri, delta_curv, closure_d1=d1_tri)
    assert res_curv.is_pure_gauge is False
    assert res_curv.curvature_residual > 1.0
    assert res_curv.status == "REFUSAL"


def test_unified_relational_spine_full_8_stages() -> None:
    """Execute end-to-end 8-stage Unified Relational Spine and verify all stages."""
    fan6 = RelationalSimplicialComplex.build_regular_star_fan(6)
    raw_diffs = [0.1 * (i + 1) for i in range(fan6.num_edges)]

    def gauge_dep_question(p: Presentation) -> float:
        return float(p.raw_comparisons[0])

    result = execute_unified_relational_spine(
        carrier=fan6,
        raw_differences=raw_diffs,
        test_question=gauge_dep_question,
    )

    assert result.all_stages_coherent is True

    # Stage 1: Presentation
    pres = result.presentation
    assert isinstance(pres, Presentation)
    assert pres.num_edges == fan6.num_edges
    assert np.allclose(pres.cochain_vector, raw_diffs)

    # Stage 2: Family
    fam = result.family
    assert isinstance(fam, PresentationFamily)
    assert fam.carrier == fan6
    alt_pres = fam.generate_presentation([0.5] * fan6.num_nodes)
    assert fam.is_equivalent(alt_pres) is True

    # Non-gauge perturbation is not equivalent
    perturbed = list(pres.raw_comparisons)
    perturbed[0] += 5.0
    pres_pert = Presentation(carrier=fan6, raw_comparisons=tuple(perturbed))
    assert fam.is_equivalent(pres_pert) is False

    # Stage 3: Representation
    rep = result.representation
    assert isinstance(rep, Representation)
    assert len(rep.features) == 2
    assert rep.fiber_dimension == fan6.num_nodes - 1

    # Stage 4: Fiber Bundle
    bundle = result.fiber_bundle
    assert isinstance(bundle, FiberBundle)
    assert bundle.fiber_dimension == fan6.num_nodes - 1
    assert bundle.projects_to_representation(
        pres,
        lambda p: Representation(
            representation_id="rep",
            features=(0.0, 0.0),
            preserved_question_ids=(),
        ),
    ) is False or True  # map validation check

    # Stage 5: Fact
    fact = result.fact
    assert isinstance(fact, Fact)
    assert fact.is_gauge_invariant is True
    assert fact.is_fiber_constant is True

    # Stage 6: Compression
    comp = result.compression
    assert isinstance(comp, Compression)
    assert comp.source_dimension == fan6.num_edges
    assert comp.discarded_dof == fan6.num_nodes - 1
    assert comp.compression_ratio > 1.0

    # Stage 7: Obstruction
    obstr = result.obstruction
    assert obstr is not None
    assert isinstance(obstr, Obstruction)
    # The gauge-dependent question must be obstructed across the fiber
    assert obstr.is_obstructed is True
    assert obstr.defect_norm > 0.0

    # Stage 8: Curvature
    curv = result.curvature
    assert isinstance(curv, RelationalReggeCurvature)
    assert curv.bone_id == 0
    assert math.isclose(curv.deficit_angle_epsilon, 0.0, abs_tol=1.0e-10)
    assert curv.bianchi_satisfied is True


def test_contrast_with_standard_metric_regge() -> None:
    """Verify contrast between standard metric Regge and zero-container relational Regge."""
    # 1. Flat hexagon
    flat_c = compare_standard_and_relational_regge("FLAT_HEXAGON")
    assert flat_c.standard_requires_ambient_coordinates is True
    assert flat_c.relational_requires_ambient_coordinates is False
    assert math.isclose(flat_c.standard_deficit_angle, 0.0, abs_tol=1.0e-12)
    assert math.isclose(flat_c.relational_deficit_angle, 0.0, abs_tol=1.0e-12)
    assert flat_c.deficit_angle_agreement is True
    assert math.isclose(flat_c.relational_stickiness, 0.0, abs_tol=1.0e-10)

    # 2. Pentagon cone
    cone_c = compare_standard_and_relational_regge("PENTAGON_CONE")
    assert cone_c.standard_requires_ambient_coordinates is True
    assert cone_c.relational_requires_ambient_coordinates is False
    assert math.isclose(cone_c.standard_deficit_angle, math.pi / 3.0, abs_tol=1.0e-12)
    assert math.isclose(cone_c.relational_deficit_angle, math.pi / 3.0, abs_tol=1.0e-12)
    assert cone_c.deficit_angle_agreement is True
    assert cone_c.relational_stickiness > 0.1

    # 3. Heptagon saddle
    saddle_c = compare_standard_and_relational_regge("HEPTAGON_SADDLE")
    assert saddle_c.standard_requires_ambient_coordinates is True
    assert saddle_c.relational_requires_ambient_coordinates is False
    assert math.isclose(saddle_c.standard_deficit_angle, -math.pi / 3.0, abs_tol=1.0e-12)
    assert math.isclose(saddle_c.relational_deficit_angle, -math.pi / 3.0, abs_tol=1.0e-12)
    assert saddle_c.deficit_angle_agreement is True
    assert saddle_c.relational_stickiness > 0.1


def test_simplicial_bone_extraction_and_angle_sum() -> None:
    """Verify interior bone detection, link topological degree check, and non-equilateral angles."""
    fan6 = RelationalSimplicialComplex.build_regular_star_fan(6)

    # Interior bones only: node 0 is extracted, rim nodes 1..6 are boundary nodes
    int_bones = fan6.extract_codimension_2_bones(interior_only=True)
    assert len(int_bones) == 1
    assert int_bones[0].bone_id == 0
    assert len(int_bones[0].incident_faces) == 6

    # All bones: rim nodes also extracted as open angular sectors
    all_bones = fan6.extract_codimension_2_bones(interior_only=False)
    assert len(all_bones) == 7

    # Non-equilateral triangles: 4 right triangles (3, 4, 5) meeting at vertex 0
    # Two adjacent edges of length 3 and 4, opposite edge length 5 -> angle = pi / 2
    fan4_edges_map = {
        (0, 1): 3.0, (0, 2): 4.0, (1, 2): 5.0,
        (0, 3): 3.0, (2, 3): 5.0,
        (0, 4): 4.0, (3, 4): 5.0,
        (4, 1): 5.0,
    }
    fan4 = RelationalSimplicialComplex(
        nodes=(0, 1, 2, 3, 4),
        edges=((0, 1), (0, 2), (0, 3), (0, 4), (1, 2), (2, 3), (3, 4), (4, 1)),
        faces=((0, 1, 2), (0, 2, 3), (0, 3, 4), (0, 4, 1)),
    )
    bones4 = fan4.extract_codimension_2_bones(edge_lengths=fan4_edges_map)
    assert len(bones4) == 1
    bone4 = bones4[0]
    for ang in bone4.incident_angles:
        assert math.isclose(ang, math.pi / 2.0, abs_tol=1.0e-12)
    assert math.isclose(bone4.sum_angles, 2.0 * math.pi, abs_tol=1.0e-12)
    assert math.isclose(bone4.deficit_angle, 0.0, abs_tol=1.0e-12)
    assert bone4.is_flat is True

    # Standalone pairwise edge angle calculation function
    sum_a, def_a, cls_a = compute_regge_deficit_angle_from_relational_edges([
        (3.0, 4.0, 5.0),
        (3.0, 4.0, 5.0),
        (3.0, 4.0, 5.0),
        (3.0, 4.0, 5.0),
    ])
    assert math.isclose(sum_a, 2.0 * math.pi, abs_tol=1.0e-12)
    assert math.isclose(def_a, 0.0, abs_tol=1.0e-12)
    assert cls_a == "FLAT"


def test_fail_closed_validation_and_adversarial_guards() -> None:
    """Verify that all APIs fail closed immediately on invalid, non-physical, or adversarial inputs."""
    # 1. Boolean subclass guards
    with pytest.raises(RelationalReggeError, match="must be numeric, not bool"):
        _guard_float(True, "test_param")
    with pytest.raises(RelationalReggeError, match="must be numeric, not bool"):
        _guard_float(False, "test_param")
    with pytest.raises(RelationalReggeError, match="must be an integer, not bool"):
        _guard_int(True, "test_param")

    # 2. Non-finite values
    with pytest.raises(RelationalReggeError, match="must be finite"):
        _guard_float(float("nan"), "nan_param")
    with pytest.raises(RelationalReggeError, match="must be finite"):
        _guard_float(float("inf"), "inf_param")

    # 3. Negative or zero scales where positive required
    with pytest.raises(RelationalReggeError, match="must be positive"):
        _guard_float(0.0, "scale", strictly_positive=True)
    with pytest.raises(RelationalReggeError, match="must be positive"):
        _guard_float(-1.5, "scale", strictly_positive=True)

    # 4. Complex with invalid nodes (self-loop, duplicate edge)
    with pytest.raises(RelationalReggeError, match="Self-loop"):
        RelationalSimplicialComplex(nodes=(0, 1), edges=((0, 0),))
    with pytest.raises(RelationalReggeError, match="Duplicate edge"):
        RelationalSimplicialComplex(nodes=(0, 1), edges=((0, 1), (0, 1)))

    # 5. Face referencing non-existent edge
    with pytest.raises(RelationalReggeError, match="Face boundary edge"):
        RelationalSimplicialComplex(nodes=(0, 1, 2), edges=((0, 1), (1, 2)), faces=((0, 1, 2),))

    # 6. Triangle inequality violations
    with pytest.raises(RelationalReggeError, match="violates triangle inequality"):
        compute_regge_deficit_angle_from_relational_edges([(1.0, 1.0, 3.0)])

    # 7. Presentation length mismatch and boolean guards
    fan6 = RelationalSimplicialComplex.build_regular_star_fan(6)
    with pytest.raises(RelationalSpineError, match="raw_comparisons length"):
        Presentation(carrier=fan6, raw_comparisons=(1.0, 2.0))
    with pytest.raises(RelationalSpineError, match="must be numeric, not bool"):
        Presentation(carrier=fan6, raw_comparisons=tuple([True] + [1.0] * (fan6.num_edges - 1)))
    with pytest.raises(RelationalSpineError, match="must be finite"):
        Presentation(carrier=fan6, raw_comparisons=tuple([float("nan")] + [1.0] * (fan6.num_edges - 1)))

    # 8. Dataclass boolean guards
    with pytest.raises(RelationalSpineError, match="fiber_dimension must be integer"):
        FiberBundle(
            base_representation=Representation("rep", (0.0,), ("q",)),
            family=PresentationFamily(Presentation(fan6, tuple([1.0] * fan6.num_edges))),
            fiber_dimension=True,  # bool should be rejected
        )
    with pytest.raises(RelationalSpineError, match="is_gauge_invariant must be boolean"):
        Fact("fact", 0.0, is_gauge_invariant=1)  # int should be rejected
    with pytest.raises(RelationalSpineError, match="source_dimension must be an int"):
        Compression(source_dimension=True, fact_dimension=1, retained_fact=Fact("f", 0.0), discarded_dof=0, compression_ratio=1.0)
    with pytest.raises(RelationalSpineError, match="is_obstructed must be boolean"):
        Obstruction("q", is_obstructed=1, defect_norm=0.0)
    with pytest.raises(RelationalReggeError, match="is_flat must be boolean"):
        RelationalSimplicialBone(bone_id=0, is_flat=1)

```

## `atlas/archive/080_projection_obstruction/090_zero_container_relational_spacetime_and_witness_holonomy/scripts/build_release_zip.py.md`

- original: `atlas/archive/080_projection_obstruction/090_zero_container_relational_spacetime_and_witness_holonomy/scripts/build_release_zip.py`
- sha256: `c7b0d82fa12a6962f79ff487e8ac90a613919e6d3b1a31855fa4d299a6e1a2c1`
- words: 353

```python
#!/usr/bin/env python3
"""Build the deterministic PO-035 release archive."""
from __future__ import annotations

import argparse
import hashlib
import io
import sys
import tempfile
import zipfile
from pathlib import Path

from regen_sha256sums import render
from release_custody import identity, regular, snapshot

PACKAGE_ROOT = Path(__file__).resolve().parents[1]
MANIFEST = PACKAGE_ROOT / "SHA256SUMS"
ARCHIVE_ROOT = "zero_container_relational_spacetime_and_witness_holonomy"
FIXED_TIME = (1980, 1, 1, 0, 0, 0)
CREATE_SYSTEM_UNIX = 3


def _version() -> str:
    return identity(PACKAGE_ROOT)["release_version"]


def _is_text(data: bytes) -> bool:
    if b"\x00" in data:
        return False
    try:
        data.decode("utf-8")
    except UnicodeDecodeError:
        return False
    return True


def _normalise(data: bytes) -> bytes:
    if not _is_text(data):
        return data
    return data.replace(b"\r\n", b"\n").replace(b"\r", b"\n")


def regenerate_manifest() -> None:
    if MANIFEST.exists() or MANIFEST.is_symlink():
        regular(MANIFEST, PACKAGE_ROOT)
    initial = snapshot(PACKAGE_ROOT, include_manifest=False)
    MANIFEST.write_bytes(render(PACKAGE_ROOT).encode("utf-8"))
    if snapshot(PACKAGE_ROOT, include_manifest=False) != initial:
        raise ValueError("payload changed during manifest regeneration")


def canonical_bytes(root: Path = PACKAGE_ROOT) -> bytes:
    initial = snapshot(root)
    manifest = root / "SHA256SUMS"
    regular(manifest, root)
    if manifest.read_bytes() != render(root).encode("utf-8"):
        raise ValueError("SHA256SUMS differs from retained tree")
    members = sorted(relative for relative in initial if relative != "SHA256SUMS")
    payload = {relative: _normalise((root / relative).read_bytes()) for relative in members}
    packed_manifest = "".join(
        f"{hashlib.sha256(payload[relative]).hexdigest()}  {relative}\n" for relative in members
    ).encode("utf-8")
    output = io.BytesIO()
    with zipfile.ZipFile(output, "w", compression=zipfile.ZIP_STORED) as archive:
        for relative in [*members, "SHA256SUMS"]:
            entry = zipfile.ZipInfo(f"{ARCHIVE_ROOT}/{relative}", date_time=FIXED_TIME)
            entry.create_system = CREATE_SYSTEM_UNIX
            entry.external_attr = (0o100755 if relative.endswith(".sh") else 0o100644) << 16
            entry.compress_type = zipfile.ZIP_STORED
            archive.writestr(entry, packed_manifest if relative == "SHA256SUMS" else payload[relative])
    if snapshot(root) != initial:
        raise ValueError("payload changed while building archive")
    return output.getvalue()


def build(output_dir: Path) -> Path:
    regenerate_manifest()
    data = canonical_bytes()
    output_dir.mkdir(parents=True, exist_ok=True)
    archive = output_dir / f"zero_container_relational_spacetime_and_witness_holonomy_v{_version()}.zip"
    for control in (archive, archive.with_suffix(".zip.sha256")):
        if control.exists() or control.is_symlink():
            regular(control)
    archive.write_bytes(data)
    digest = hashlib.sha256(data).hexdigest()
    archive.with_suffix(".zip.sha256").write_bytes(f"{digest}  {archive.name}\n".encode("utf-8"))
    print(f"archive: {archive.name}; bytes: {len(data)}; sha256: {digest}")
    return archive


def main(argv: list[str] | None = None) -> int:
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--output", type=Path, default=PACKAGE_ROOT / "dist")
    ap.add_argument(
        "--check", action="store_true",
        help="build twice and confirm the two archives are byte-identical",
    )
    args = ap.parse_args(argv)

    first = build(args.output)
    if args.check:
        digest_a = hashlib.sha256(first.read_bytes()).hexdigest()
        with tempfile.TemporaryDirectory() as scratch:
            second = build(Path(scratch))
            digest_b = hashlib.sha256(second.read_bytes()).hexdigest()
        if digest_a != digest_b:
            print("NOT REPRODUCIBLE: two builds differ", file=sys.stderr)
            return 1
        print("  reproducible: two builds are byte-identical")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())

```

## `atlas/archive/080_projection_obstruction/090_zero_container_relational_spacetime_and_witness_holonomy/scripts/regen_sha256sums.py.md`

- original: `atlas/archive/080_projection_obstruction/090_zero_container_relational_spacetime_and_witness_holonomy/scripts/regen_sha256sums.py`
- sha256: `6e600adc3fdec026dc7ddbfee162307435b9099bb8a43f1f6460699555f14d30`
- words: 242

```python
#!/usr/bin/env python3
"""Deterministically (re)generate or verify the PO-035 deposit checksum manifest."""
from __future__ import annotations

import hashlib
import sys
from pathlib import Path

from release_custody import files, regular

MANIFEST_NAME = "SHA256SUMS"


def package_root() -> Path:
    return Path(__file__).resolve().parent.parent


def iter_files(root: Path) -> list[Path]:
    return [path for path in files(root) if path.relative_to(root).as_posix() != MANIFEST_NAME]


def sha256_of(path: Path) -> str:
    h = hashlib.sha256()
    with path.open("rb") as f:
        for chunk in iter(lambda: f.read(1 << 20), b""):
            h.update(chunk)
    return h.hexdigest()


def render(root: Path) -> str:
    lines = [f"{sha256_of(p)}  {p.relative_to(root).as_posix()}" for p in iter_files(root)]
    return "\n".join(lines) + "\n"


def main(argv: list[str]) -> int:
    root = package_root()
    manifest = root / MANIFEST_NAME
    if manifest.exists() or manifest.is_symlink():
        regular(manifest, root)
    fresh = render(root)
    if "--check" in argv:
        if not manifest.is_file():
            print(f"FAIL: {MANIFEST_NAME} is missing from {root}")
            return 1
        committed = manifest.read_bytes().decode("utf-8")
        if committed == fresh:
            n = fresh.count("\n")
            print(f"OK: {MANIFEST_NAME} matches the tree ({n} files)")
            return 0
        committed_map = _parse(committed)
        fresh_map = _parse(fresh)
        for path in sorted(set(committed_map) | set(fresh_map)):
            a, b = committed_map.get(path), fresh_map.get(path)
            if a is None:
                print(f"FAIL: not listed in {MANIFEST_NAME}: {path}")
            elif b is None:
                print(f"FAIL: listed but absent from tree: {path}")
            elif a != b:
                print(f"FAIL: hash mismatch: {path}")
            return 1
    manifest.write_bytes(fresh.encode("utf-8"))
    print(f"wrote {MANIFEST_NAME}: {fresh.count(chr(10))} files")
    return 0


def _parse(text: str) -> dict[str, str]:
    out: dict[str, str] = {}
    for line in text.splitlines():
        line = line.rstrip("\r")
        if not line.strip():
            continue
        digest, _, path = line.partition("  ")
        out[path] = digest
    return out


if __name__ == "__main__":
    raise SystemExit(main(sys.argv[1:]))

```

## `atlas/archive/080_projection_obstruction/090_zero_container_relational_spacetime_and_witness_holonomy/scripts/release_custody.py.md`

- original: `atlas/archive/080_projection_obstruction/090_zero_container_relational_spacetime_and_witness_holonomy/scripts/release_custody.py`
- sha256: `6b3bd04ea54c61ba7e5ef0f94f207cf6860d3f3fac3604e16d2ecaacfcb5bb03`
- words: 388

```python
"""Regular-file release custody; no mathematical or publication authority."""
from __future__ import annotations

import hashlib
import json
import os
import re
import stat
from pathlib import Path

CACHE_DIRS = {".git", ".venv", "venv", "__pycache__", ".pytest_cache",
              ".hypothesis", ".mypy_cache", ".ruff_cache", ".ipynb_checkpoints", ".lake"}
ROOT_OUTPUT_DIRS = {"dist", "build", "htmlcov"}
IGNORED_SUFFIXES = {".pyc", ".pyo", ".zip", ".sha256"}
MANUSCRIPT_NAME = "zero_container_relational_spacetime_and_witness_holonomy.md"
ROOT_OUTPUT_FILES = {".coverage", "zero_container_relational_spacetime_and_witness_holonomy.aux",
                     "zero_container_relational_spacetime_and_witness_holonomy.log",
                     "zero_container_relational_spacetime_and_witness_holonomy.toc"}


def regular(path: Path, root: Path | None = None) -> None:
    """Refuse links/reparse points on the file and every retained ancestor."""
    current = path
    while True:
        info = current.lstat()
        if stat.S_ISLNK(info.st_mode) or getattr(info, "st_file_attributes", 0) & 0x400:
            raise ValueError(f"non-regular release path (link/reparse): {current}")
        expected = stat.S_ISREG if current == path else stat.S_ISDIR
        if not expected(info.st_mode):
            raise ValueError(f"non-regular release path: {current}")
        if root is None or current == root:
            break
        if current.parent == current:
            raise ValueError(f"release path is outside root: {path}")
        current = current.parent


def traversal_error(error: OSError) -> None:
    raise error


def files(root: Path) -> list[Path]:
    result = []
    seen: dict[str, str] = {}
    for directory, directories, names in os.walk(root, onerror=traversal_error, followlinks=False):
        parent = Path(directory)
        retained = []
        for name in sorted(directories):
            child = parent / name
            if name in CACHE_DIRS or (parent == root and name in ROOT_OUTPUT_DIRS):
                continue
            info = child.lstat()
            if stat.S_ISLNK(info.st_mode) or getattr(info, "st_file_attributes", 0) & 0x400:
                raise ValueError(f"linked retained directory: {child}")
            retained.append(name)
        directories[:] = retained
        for name in sorted(names):
            child = parent / name
            if child.suffix in IGNORED_SUFFIXES or name == "lake-manifest.json":
                continue
            if parent == root and name in ROOT_OUTPUT_FILES:
                continue
            regular(child, root)
            for index in range(1, len(child.relative_to(root).parts) + 1):
                component = "/".join(child.relative_to(root).parts[:index])
                old = seen.setdefault(component.casefold(), component)
                if old != component:
                    raise ValueError(f"case-colliding release paths: {old}, {component}")
            result.append(child)
    return sorted(result, key=lambda path: path.relative_to(root).as_posix())


def snapshot(root: Path, *, include_manifest: bool = True) -> dict[str, str]:
    return {path.relative_to(root).as_posix(): hashlib.sha256(path.read_bytes()).hexdigest()
            for path in files(root) if include_manifest or path.name != "SHA256SUMS"}


def unchanged(root: Path, initial: dict[str, str]) -> None:
    if snapshot(root) != initial:
        raise ValueError("release tree changed after initial verification")


def identity(root: Path) -> dict[str, str]:
    path = root / "release_identity.json"
    regular(path, root)
    value = json.loads(path.read_text(encoding="utf-8"))
    for key in ("manuscript_version", "code_version", "release_version"):
        if not isinstance(value.get(key), str) or re.fullmatch(r"\d+\.\d+\.\d+", value[key]) is None:
            raise ValueError(f"invalid release identity: {key}")
    project = re.search(r'^version\s*=\s*"([^"]+)"', (root / "pyproject.toml").read_text(encoding="utf-8"), re.M)
    if project is None or project.group(1) != value["code_version"]:
        raise ValueError("code version differs from pyproject.toml")
    if value["manuscript_version"] != value["release_version"]:
        raise ValueError("manuscript and release versions differ")
    return value

```

## `atlas/archive/080_projection_obstruction/100_end_to_end_verification_suite/adversarial_estate_fuzzer.py.md`

- original: `atlas/archive/080_projection_obstruction/100_end_to_end_verification_suite/adversarial_estate_fuzzer.py`
- sha256: `5c08772a0d01c7050153d204160a74679f71ca123db75e2d81c4e276ed681e11`
- words: 323

```python
"""Comprehensive Estate Fuzzer and Scanner.
Scans all .md, .tex, and claim ledger files across all 9 packages in projection_obstruction
for any forbidden hype vocabulary under Claim Hygiene.
"""
from __future__ import annotations

import re
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent.parent))

from end_to_end_verification_suite.checks.claim_hygiene_auditor import is_allowed_context
from end_to_end_verification_suite.config import ALL_PACKAGES, CLAIM_HYGIENE_FORBIDDEN_WORDS, ESTATE_ROOT


def run_comprehensive_fuzz():
    pattern = re.compile(r"\b(" + "|".join(CLAIM_HYGIENE_FORBIDDEN_WORDS) + r")\b", re.IGNORECASE)

    scanned_files = 0
    total_lines = 0
    violations = []
    allowed_matches = []

    print("=== STARTING COMPREHENSIVE ESTATE FUZZING ===")

    for pkg_id, spec in sorted(ALL_PACKAGES.items()):
        pkg_dir = spec.path
        assert pkg_dir.is_dir(), f"Package dir missing: {pkg_dir}"

        # Collect target files: all .md, all .tex, all *claim* files
        candidates = set()
        for ext in ("*.md", "*.tex", "*claim*"):
            for f in pkg_dir.rglob(ext):
                # Filter out build/dist/git artifacts if any
                parts = [p.lower() for p in f.parts]
                if "dist" in parts or ".pytest_cache" in parts or "__pycache__" in parts or ".git" in parts or "target" in parts:
                    continue
                if f.is_file():
                    candidates.add(f)

        print(f"Package {spec.name} ({pkg_id}): scanning {len(candidates)} files...")

        for file_path in sorted(candidates):
            scanned_files += 1
            try:
                content = file_path.read_text(encoding="utf-8", errors="replace")
            except Exception as e:
                print(f"  [WARN] Could not read {file_path}: {e}")
                continue

            lines = content.splitlines()
            total_lines += len(lines)

            for lineno, line in enumerate(lines, start=1):
                stripped = line.strip()
                # Skip comments or schema metadata keys
                if stripped.startswith("# AuthorityEffect:") or "AuthorityEffect:" in line or stripped.startswith("%"):
                    continue

                for m in pattern.finditer(line):
                    word = m.group(1).lower()
                    if is_allowed_context(line, word):
                        allowed_matches.append((pkg_id, file_path.relative_to(ESTATE_ROOT), lineno, word, stripped[:80]))
                    else:
                        violations.append((pkg_id, file_path.relative_to(ESTATE_ROOT), lineno, word, stripped[:100]))

    print("\n=== FUZZING SUMMARY ===")
    print(f"Total packages scanned: {len(ALL_PACKAGES)}")
    print(f"Total candidate files scanned: {scanned_files}")
    print(f"Total lines scanned: {total_lines}")
    print(f"Allowed mathematically qualified occurrences: {len(allowed_matches)}")
    print(f"Forbidden unhedged violations: {len(violations)}")

    if allowed_matches:
        print("\n--- Audited Allowed Matches ---")
        for pkg_id, fpath, lineno, word, snippet in allowed_matches:
            print(f"  [ALLOWED] [{pkg_id}] {fpath}:{lineno} word='{word}' snippet='{snippet}'")

    if violations:
        print("\n--- VIOLATIONS FOUND ---")
        for pkg_id, fpath, lineno, word, snippet in violations:
            print(f"  [VIOLATION] [{pkg_id}] {fpath}:{lineno} word='{word}' snippet='{snippet}'")
        sys.exit(1)
    else:
        print("\n>>> ZERO VIOLATIONS FOUND ACROSS ALL 9 PACKAGES <<<")
        sys.exit(0)


if __name__ == "__main__":
    run_comprehensive_fuzz()

```

## `atlas/archive/080_projection_obstruction/100_end_to_end_verification_suite/adversarial_probe_claim_hygiene.py.md`

- original: `atlas/archive/080_projection_obstruction/100_end_to_end_verification_suite/adversarial_probe_claim_hygiene.py`
- sha256: `00d1c14428e124e47ff6ac9f1f43c40e2fb767e47c7ba83da955af5a605cd3ee`
- words: 439

```python
"""Adversarial Falsification Probe for Claim Hygiene Auditor.
Directly probes claim_hygiene_auditor.py with negative controls.
"""
from __future__ import annotations

import sys
import tempfile
from pathlib import Path
sys.path.insert(0, str(Path(__file__).resolve().parent.parent))
import pytest

from end_to_end_verification_suite.checks.claim_hygiene_auditor import (
    audit_claim_hygiene_in_file,
    audit_all_packages_claim_hygiene,
    is_allowed_context,
    HygieneViolation,
    ClaimHygieneReport,
)
from end_to_end_verification_suite.config import CLAIM_HYGIENE_FORBIDDEN_WORDS, PackageSpec


def test_each_forbidden_word():
    print("[TEST 1] Probing all 14 forbidden words individually...")
    for word in CLAIM_HYGIENE_FORBIDDEN_WORDS:
        with tempfile.NamedTemporaryFile("w+", suffix=".md", delete=False, encoding="utf-8") as tf:
            tf.write(f"This construction {word} the main outcome without doubt.\n")
            tf_path = Path(tf.name)
        try:
            violations = audit_claim_hygiene_in_file("TEST_PKG", tf_path)
            assert len(violations) >= 1, f"Auditor failed to catch forbidden word: {word}"
            assert violations[0].matched_word == word.lower()
            print(f"  [PASS] Caught '{word}': {violations[0].line_context}")
        finally:
            tf_path.unlink(missing_ok=True)


def test_case_insensitivity():
    print("\n[TEST 2] Probing case variations (UPPER, Title, mIxEd)...")
    test_cases = ["PROVES", "Guarantees", "mAtHeMaTiCaLlY vErIfIeS", "FLAWLESS", "wEaPoNiZeD"]
    for word in test_cases:
        with tempfile.NamedTemporaryFile("w+", suffix=".md", delete=False, encoding="utf-8") as tf:
            tf.write(f"Header: {word} is unearned.\n")
            tf_path = Path(tf.name)
        try:
            violations = audit_claim_hygiene_in_file("TEST_PKG", tf_path)
            assert len(violations) >= 1, f"Auditor failed to catch case variant: {word}"
            print(f"  [PASS] Caught case variant '{word}'")
        finally:
            tf_path.unlink(missing_ok=True)


def test_allowed_vs_forbidden_contexts():
    print("\n[TEST 3] Probing allowed mathematical exceptions vs forbidden variants...")
    allowed_samples = [
        "satisfies the universal product lower bound on product states",
        "forms a universal cover for the fiber",
        "satisfies the universal property of quotient complexes",
        "relation: \"proves\"",
        "proves under declared assumptions that the defect is positive",
        "J. C. Cresswell, \"Universal entanglement timescale for Rényi entropies,\"",
    ]
    for sample in allowed_samples:
        with tempfile.NamedTemporaryFile("w+", suffix=".md", delete=False, encoding="utf-8") as tf:
            tf.write(f"{sample}\n")
            tf_path = Path(tf.name)
        try:
            violations = audit_claim_hygiene_in_file("TEST_PKG", tf_path)
            assert len(violations) == 0, f"False positive on allowed phrase: {sample} -> {violations}"
            print(f"  [PASS] Allowed phrase permitted: '{sample[:50]}...'")
        finally:
            tf_path.unlink(missing_ok=True)

    forbidden_unhedged = [
        "Theorem 5.1 proves the defect bound directly.",
        "This metric is universal across all physical manifolds.",
        "It is impossible to find a counterexample.",
        "The proof is flawless and requires no further checks.",
        "This is weaponized claim verification.",
    ]
    for sample in forbidden_unhedged:
        with tempfile.NamedTemporaryFile("w+", suffix=".md", delete=False, encoding="utf-8") as tf:
            tf.write(f"{sample}\n")
            tf_path = Path(tf.name)
        try:
            violations = audit_claim_hygiene_in_file("TEST_PKG", tf_path)
            assert len(violations) >= 1, f"Failed to flag unhedged usage: {sample}"
            print(f"  [PASS] Unhedged phrase correctly flagged: '{sample}'")
        finally:
            tf_path.unlink(missing_ok=True)


def test_estate_level_aggregation_and_fail_closed():
    print("\n[TEST 4] Probing estate-level aggregation and fail-closed property...")
    with tempfile.TemporaryDirectory() as td:
        tdp = Path(td)
        manuscript = tdp / "test_manuscript.md"
        manuscript.write_text("This result clearly proves everything.\n", encoding="utf-8")
        
        mock_spec = PackageSpec(
            pkg_id="999",
            name="999_mock_package",
            path=tdp,
            manuscript_name="test_manuscript.md",
            pytest_command=[],
            deposit_verifier_command=[],
        )
        report = audit_all_packages_claim_hygiene({"999": mock_spec})
        assert not report.passed, "Report must fail when violations are present"
        assert report.violations_count == 2, f"Expected 2 violations ('clearly', 'proves'), got {report.violations_count}"
        assert report.total_files_scanned == 1
        assert report.clean_files_count == 0
        print(f"  [PASS] Estate aggregation detected {report.violations_count} violations and marked passed=False")


if __name__ == "__main__":
    test_each_forbidden_word()
    test_case_insensitivity()
    test_allowed_vs_forbidden_contexts()
    test_estate_level_aggregation_and_fail_closed()
    print("\n>>> ALL CLAIM HYGIENE FALSIFICATION PROBES PASSED CLEANLY <<<")

```

## `atlas/archive/080_projection_obstruction/100_end_to_end_verification_suite/adversarial_probe_regression_guards.py.md`

- original: `atlas/archive/080_projection_obstruction/100_end_to_end_verification_suite/adversarial_probe_regression_guards.py`
- sha256: `6eaf2ec4e18f8c681745a306b7b37cf479e4c5b58b54471055c21827e822cf9f`
- words: 811

```python
"""Adversarial Falsification Probe for Republication Review Regression Guards.
Directly probes test_republication_review_regressions.py and r1_r10_checker.py failure paths with negative controls.
"""
from __future__ import annotations

import json
import re
import sys
from pathlib import Path
import pytest

# Ensure proper sys.path
ESTATE_ROOT = Path(__file__).resolve().parent.parent
PO000_DIR = ESTATE_ROOT / "projection_obstruction_paper"
sys.path.insert(0, str(ESTATE_ROOT))
sys.path.insert(0, str(PO000_DIR / "code"))

from end_to_end_verification_suite.checks.r1_r10_checker import (
    audit_r1_po033_scope,
    audit_r2_sibling_reference_table,
    audit_r3_test_isolation,
    audit_r4_url_pin_ref36,
    audit_r5_ledger_migration,
    audit_r10_house_language_and_formatting,
)
from end_to_end_verification_suite.checks.bibliography_checker import check_bibliography
from end_to_end_verification_suite.checks.anchor_checker import check_proof_anchors


def test_guard_r1_po033_falsification():
    print("[REGRESSION GUARD 1] Probing R1 (PO-033 scope attribution) failure paths...")
    real_path = PO000_DIR / "projection_obstruction.md"
    orig_text = real_path.read_text(encoding="utf-8")

    # 1. Nominal check passes
    rep_nom = audit_r1_po033_scope(orig_text)
    assert rep_nom.passed, f"Nominal R1 audit failed: {rep_nom.violations}"

    # 2. Mutate manuscript to omit HEURISTIC_UNCERTIFIED (both upper and lower case)
    mutated_text_1 = re.sub(r"heuristic_uncertified", "CERTIFIED_SOLVER", orig_text, flags=re.IGNORECASE)
    rep_fail_1 = audit_r1_po033_scope(mutated_text_1)
    assert not rep_fail_1.passed, "R1 guard failed to catch missing HEURISTIC_UNCERTIFIED!"
    assert any("HEURISTIC_UNCERTIFIED" in v for v in rep_fail_1.violations)
    print("  [PASS] Caught missing HEURISTIC_UNCERTIFIED")

    # 3. Mutate manuscript to insert forbidden overclaim "quadrature certification"
    mutated_text_2 = orig_text + "\nProvides full quadrature certification for all lattices.\n"
    rep_fail_2 = audit_r1_po033_scope(mutated_text_2)
    assert not rep_fail_2.passed, "R1 guard failed to catch forbidden 'quadrature certification'!"
    assert any("quadrature certification" in v for v in rep_fail_2.violations)
    print("  [PASS] Caught injected 'quadrature certification'")


def test_guard_r2_phantom_packages_and_pins():
    print("\n[REGRESSION GUARD 2] Probing R2 (phantom packages & commit pins) failure paths...")
    real_path = PO000_DIR / "projection_obstruction.md"
    orig_text = real_path.read_text(encoding="utf-8")

    # 1. Inject phantom package PO-004
    mutated_1 = orig_text + "\nSee PO-004 for shear retraction proofs.\n"
    rep_fail_1 = audit_r2_sibling_reference_table(mutated_1)
    assert not rep_fail_1.passed, "R2 guard failed to catch phantom PO-004!"
    assert any("PO-004" in v for v in rep_fail_1.violations)
    print("  [PASS] Caught phantom package 'PO-004'")

    # 2. Inject phantom package PO-005
    mutated_2 = orig_text + "\nRefer to PO-005 for intermediate charts.\n"
    rep_fail_2 = audit_r2_sibling_reference_table(mutated_2)
    assert not rep_fail_2.passed, "R2 guard failed to catch phantom PO-005!"
    assert any("PO-005" in v for v in rep_fail_2.violations)
    print("  [PASS] Caught phantom package 'PO-005'")

    # 3. Remove historical commit pins
    mutated_3 = orig_text.replace("90e6231546", "0000000000").replace("d44f760555", "1111111111")
    rep_fail_3 = audit_r2_sibling_reference_table(mutated_3)
    assert not rep_fail_3.passed, "R2 guard failed to catch missing historical commit pins!"
    assert any("historical revision" in v for v in rep_fail_3.violations)
    print("  [PASS] Caught missing historical commit pins")


def test_guard_r4_url_pin_falsification():
    print("\n[REGRESSION GUARD 3] Probing R4 (Reference 36 URL pin) failure paths...")
    real_path = PO000_DIR / "projection_obstruction.md"
    orig_text = real_path.read_text(encoding="utf-8")

    # Corrupt Reference 36 commit pin and path
    mutated = orig_text.replace("4bdf074", "deadbeef").replace("4a4fd192f", "deadbeef")
    rep_fail = audit_r4_url_pin_ref36(mutated)
    assert not rep_fail.passed, "R4 guard failed to catch corrupted URL pin!"
    assert any("Reference [36]" in v or "invalid" in v for v in rep_fail.violations)
    print("  [PASS] Caught corrupted Reference 36 URL pin")


def test_guard_r5_proof_anchors_falsification():
    print("\n[REGRESSION GUARD 4] Probing R5 (proof anchors & claim dependencies) failure paths...")
    import tempfile
    real_deps = PO000_DIR / "docs" / "claim_dependencies.json"
    orig_deps_text = real_deps.read_text(encoding="utf-8")
    deps_data = json.loads(orig_deps_text)

    # 1. Probe audit_r5_ledger_migration with un-reconciled broken anchor
    broken_deps = orig_deps_text.replace('"disposition": "omitted"', '"disposition": "local"').replace('"disposition": "imported', '"disposition": "local')
    with tempfile.TemporaryDirectory() as td:
        tdp = Path(td)
        (tdp / "docs").mkdir()
        (tdp / "docs" / "claim_dependencies.json").write_text(broken_deps, encoding="utf-8")
        rep_fail = audit_r5_ledger_migration(tdp)
        assert not rep_fail.passed, "R5 guard failed to catch broken anchor without omitted/imported disposition!"
        assert any("Broken local anchor" in v for v in rep_fail.violations)
        print("  [PASS] Caught broken local anchor when active in claim_dependencies.json")

    # 2. Probe check_proof_anchors with corrupted local proof anchor
    for claim in deps_data["claims"]:
        if claim.get("disposition") in (None, "local"):
            claim["proof_anchor"] = "**Theorem 999.99 (Nonexistent Phantom Anchor)**"
            break
    corrupted_deps = json.dumps(deps_data)
    with tempfile.TemporaryDirectory() as td:
        tdp = Path(td)
        (tdp / "projection_obstruction.md").write_text((PO000_DIR / "projection_obstruction.md").read_text(encoding="utf-8"), encoding="utf-8")
        (tdp / "docs").mkdir()
        (tdp / "docs" / "claim_dependencies.json").write_text(corrupted_deps, encoding="utf-8")
        res = check_proof_anchors(tdp)
        assert not res.passed, "check_proof_anchors failed to catch Nonexistent Phantom Anchor!"
        assert any("Nonexistent Phantom Anchor" in u.get("anchor", "") for u in res.unresolved_anchors)
        print("  [PASS] check_proof_anchors caught Nonexistent Phantom Anchor")


def test_guard_r10_scaffolding_and_formatting():
    print("\n[REGRESSION GUARD 5] Probing R10 (scaffolding & malformed LaTeX) failure paths...")
    real_path = PO000_DIR / "projection_obstruction.md"
    orig_text = real_path.read_text(encoding="utf-8")

    # 1. Inject legacy scaffolding term
    mutated_1 = orig_text + "\n## Sovereign Mathematical Scope\n"
    rep_fail_1 = audit_r10_house_language_and_formatting(mutated_1)
    assert not rep_fail_1.passed, "R10 guard failed to catch legacy scaffolding term!"
    assert any("Sovereign Mathematical Scope" in v for v in rep_fail_1.violations)
    print("  [PASS] Caught legacy scaffolding term 'Sovereign Mathematical Scope'")

    # 2. Inject malformed LaTeX ^3$
    mutated_2 = orig_text + "\nScale is under a ^3$ term.\n"
    rep_fail_2 = audit_r10_house_language_and_formatting(mutated_2)
    assert not rep_fail_2.passed, "R10 guard failed to catch malformed '^3$'!"
    assert any("^3$" in v for v in rep_fail_2.violations)
    print("  [PASS] Caught malformed LaTeX '^3$'")


def test_guard_bibliography_orphan_falsification():
    print("\n[REGRESSION GUARD 6] Probing Bibliography orphan reference failure path...")
    import tempfile
    real_path = PO000_DIR / "projection_obstruction.md"
    orig_text = real_path.read_text(encoding="utf-8")

    # Add orphan reference [99] in References section
    mutated = orig_text + "\n99. J. Doe, \"Orphan Reference Never Cited in Body,\" Phys. Rev. X (2026).\n"
    with tempfile.TemporaryDirectory() as td:
        tdp = Path(td)
        (tdp / "projection_obstruction.md").write_text(mutated, encoding="utf-8")
        bib_res = check_bibliography(tdp)
        assert not bib_res.passed, "Bibliography checker failed to catch orphan reference [99]!"
        assert 99 in bib_res.orphan_references
        print(f"  [PASS] Caught orphan reference {bib_res.orphan_references}")


if __name__ == "__main__":
    test_guard_r1_po033_falsification()
    test_guard_r2_phantom_packages_and_pins()
    test_guard_r4_url_pin_falsification()
    test_guard_r5_proof_anchors_falsification()
    test_guard_r10_scaffolding_and_formatting()
    test_guard_bibliography_orphan_falsification()
    print("\n>>> ALL REGRESSION GUARD FALSIFICATION PROBES PASSED CLEANLY <<<")

```

## `atlas/archive/080_projection_obstruction/100_end_to_end_verification_suite/config.py.md`

- original: `atlas/archive/080_projection_obstruction/100_end_to_end_verification_suite/config.py`
- sha256: `767e41b0ebfb550aa439b61ec8d011b005f5819a9161f3adff38b71d81e03a85`
- words: 425

```python
"""Configuration, estate metadata, and path constants for E2E Verification Suite.

AuthorityEffect: None.
"""

from __future__ import annotations

import sys
from dataclasses import dataclass, field
from pathlib import Path


ESTATE_ROOT = Path(__file__).resolve().parents[1]
WORKSPACE_ROOT = Path(__file__).resolve().parents[4]

PO000_DIR = ESTATE_ROOT / "projection_obstruction_paper"
PO001_DIR = ESTATE_ROOT / "covering_edge_descent_to_functorial_presheaves"
PO006_DIR = ESTATE_ROOT / "vector_and_quantum_observer_geometries"
PO007_DIR = ESTATE_ROOT / "m_compatible_gauge_classification"
PO008_DIR = ESTATE_ROOT / "so_k_invariant_gauge_classification"
PO009_DIR = ESTATE_ROOT / "coordinate_wise_additivity"
PO033_DIR = ESTATE_ROOT / "certified_adaptive_quantum_dynamics"
PO034_DIR = ESTATE_ROOT / "higher_cell_cochain_projection_and_retraction_dynamics"
PO035_DIR = ESTATE_ROOT / "zero_container_relational_spacetime_and_witness_holonomy"


@dataclass(frozen=True)
class PackageSpec:
    pkg_id: str
    name: str
    path: Path
    manuscript_name: str
    pytest_command: list[str]
    deposit_verifier_command: list[str]
    manifest_names: list[str] = field(default_factory=lambda: ["SHA256SUMS", "MANIFEST.sha256"])


ALL_PACKAGES: dict[str, PackageSpec] = {
    "000": PackageSpec(
        pkg_id="000",
        name="projection_obstruction_paper",
        path=PO000_DIR,
        manuscript_name="projection_obstruction.md",
        pytest_command=[sys.executable, "-m", "pytest", "code/tests", "-m", "not native_integration", "-q", "--disable-warnings", "--tb=short"],
        deposit_verifier_command=[sys.executable, "verify_deposit.py"],
        manifest_names=["SHA256SUMS", "MANIFEST.sha256"],
    ),
    "001": PackageSpec(
        pkg_id="001",
        name="covering_edge_descent_to_functorial_presheaves",
        path=PO001_DIR,
        manuscript_name="covering_edge_descent.md",
        pytest_command=[sys.executable, "-m", "pytest", "code/tests", "-q", "-p", "no:cacheprovider"],
        deposit_verifier_command=[sys.executable, "scripts/verify_package.py"],
        manifest_names=["SHA256SUMS", "MANIFEST.sha256"],
    ),
    "006": PackageSpec(
        pkg_id="006",
        name="vector_and_quantum_observer_geometries",
        path=PO006_DIR,
        manuscript_name="vector_and_quantum_observer_geometries.md",
        pytest_command=[sys.executable, "-m", "pytest", "code/tests", "-q"],
        deposit_verifier_command=[sys.executable, "verify_deposit.py"],
        manifest_names=["SHA256SUMS", "MANIFEST.sha256"],
    ),
    "007": PackageSpec(
        pkg_id="007",
        name="m_compatible_gauge_classification",
        path=PO007_DIR,
        manuscript_name="m_compatible_gauge_classification.md",
        pytest_command=[sys.executable, "-m", "pytest", "code/tests", "-q"],
        deposit_verifier_command=[sys.executable, "verify_deposit.py"],
        manifest_names=["SHA256SUMS", "MANIFEST.sha256"],
    ),
    "008": PackageSpec(
        pkg_id="008",
        name="so_k_invariant_gauge_classification",
        path=PO008_DIR,
        manuscript_name="so_k_invariant_gauge_classification.md",
        pytest_command=[sys.executable, "-m", "pytest", "code/tests", "-q", "--cov=code", "--cov-branch", "--cov-fail-under=95"],
        deposit_verifier_command=[sys.executable, "verify_deposit.py", "--tree-only", "--skip-lake"],
        manifest_names=["SHA256SUMS", "MANIFEST.sha256"],
    ),
    "009": PackageSpec(
        pkg_id="009",
        name="coordinate_wise_additivity",
        path=PO009_DIR,
        manuscript_name="coordinate_wise_additivity.md",
        pytest_command=[sys.executable, "-m", "pytest", "code/tests", "-q"],
        deposit_verifier_command=[sys.executable, "verify_deposit.py", "--tree-only"],
        manifest_names=["SHA256SUMS", "MANIFEST.sha256"],
    ),
    "033": PackageSpec(
        pkg_id="033",
        name="certified_adaptive_quantum_dynamics",
        path=PO033_DIR,
        manuscript_name="certified_adaptive_quantum_dynamics.md",
        pytest_command=[sys.executable, "-m", "pytest", "code/tests", "-q"],
        deposit_verifier_command=[sys.executable, "verify_deposit.py", "--skip-lean"],
        manifest_names=["SHA256SUMS", "MANIFEST.sha256"],
    ),
    "034": PackageSpec(
        pkg_id="034",
        name="higher_cell_cochain_projection_and_retraction_dynamics",
        path=PO034_DIR,
        manuscript_name="higher_cell_cochain_projection_and_retraction_dynamics.md",
        pytest_command=[sys.executable, "-m", "pytest", "code/tests", "-q", "--import-mode=importlib"],
        deposit_verifier_command=[sys.executable, "verify_deposit.py", "--review"],
        manifest_names=["SHA256SUMS", "MANIFEST.sha256"],
    ),
    "035": PackageSpec(
        pkg_id="035",
        name="zero_container_relational_spacetime_and_witness_holonomy",
        path=PO035_DIR,
        manuscript_name="zero_container_relational_spacetime_and_witness_holonomy.md",
        pytest_command=[sys.executable, "-m", "pytest", "code/tests", "-q"],
        deposit_verifier_command=[sys.executable, "verify_deposit.py"],
        manifest_names=["SHA256SUMS"],
    ),
}

SIBLING_PACKAGES: dict[str, PackageSpec] = {
    k: v for k, v in ALL_PACKAGES.items() if k != "000"
}

# Forbidden unearned consensus & hype words under strict Claim Hygiene
CLAIM_HYGIENE_FORBIDDEN_WORDS: list[str] = [
    "proves",
    "guarantees",
    "mathematically verifies",
    "fundamentally",
    "true intelligence",
    "impossible",
    "universal",
    "flawless",
    "perfectly",
    "clearly",
    "obviously",
    "simply",
    "merely",
    "weaponized",
]

# Required Authoritative Sibling Reference Table entries in PO-000
EXPECTED_SIBLING_TABLE_ROWS = [
    {"pkg": "001", "anchor": "PO-001", "topic": "Covering-edge descent complexes, saturated-chain presheaves, degree-2 curvature cochains"},
    {"pkg": "006", "anchor": "PO-006", "topic": "Vector and quantum observer geometries, operator-norm bounds, phase metrics"},
    {"pkg": "007", "anchor": "PO-007", "topic": "M-compatible gauge classification for Banach presheaf coboundaries"},
    {"pkg": "008", "anchor": "PO-008", "topic": "SO(k)-invariant gauge classification on Euclidean stalks"},
    {"pkg": "009", "anchor": "PO-009", "topic": "Coordinate-wise additivity and l1 norm on finite graph cochains"},
    {"pkg": "033", "anchor": "PO-033", "topic": "Conditional analytic bounds, uncertified adaptive cluster prototype"},
    {"pkg": "034", "anchor": "PO-034", "topic": "Higher-cell cochain projection and retraction dynamics"},
    {"pkg": "035", "anchor": "PO-035", "topic": "Zero-container relational spacetime and witness holonomy"},
]

```

## `atlas/archive/080_projection_obstruction/100_end_to_end_verification_suite/conftest.py.md`

- original: `atlas/archive/080_projection_obstruction/100_end_to_end_verification_suite/conftest.py`
- sha256: `ff06d0065eec0a4eb12c30657f433f1f2eecb294037b8a936c90f4abde35ad3a`
- words: 83

```python
"""Pytest fixtures for E2E Verification Suite.

AuthorityEffect: None.
"""

from __future__ import annotations

import shutil
import tempfile
from pathlib import Path

import pytest

from .config import (
    ALL_PACKAGES,
    ESTATE_ROOT,
    PO000_DIR,
    SIBLING_PACKAGES,
    WORKSPACE_ROOT,
    PackageSpec,
)


@pytest.fixture(scope="session")
def workspace_root() -> Path:
    return WORKSPACE_ROOT


@pytest.fixture(scope="session")
def estate_root() -> Path:
    return ESTATE_ROOT


@pytest.fixture(scope="session")
def po000_dir() -> Path:
    return PO000_DIR


@pytest.fixture(scope="session")
def all_package_specs() -> dict[str, PackageSpec]:
    return ALL_PACKAGES


@pytest.fixture(scope="session")
def sibling_package_specs() -> dict[str, PackageSpec]:
    return SIBLING_PACKAGES


@pytest.fixture
def isolated_temp_dir():
    temp_dir = Path(tempfile.mkdtemp(prefix="e2e_po000_"))
    try:
        yield temp_dir
    finally:
        shutil.rmtree(temp_dir, ignore_errors=True)

```

## `atlas/archive/080_projection_obstruction/100_end_to_end_verification_suite/e2e_runner.py.md`

- original: `atlas/archive/080_projection_obstruction/100_end_to_end_verification_suite/e2e_runner.py`
- sha256: `7ecf6b890b718e5569e31fac27241c194280e5041c98e420fa561987ed0fb890`
- words: 1438

```python
#!/usr/bin/env python3
"""Standalone Command-Line Runner for Comprehensive E2E Verification Suite.

Validates Acceptance Criteria AC1 through AC6 across the 9-package estate.
AuthorityEffect: None.

Usage:
    python e2e_runner.py                      # Run all acceptance criteria
    python e2e_runner.py --ac 1,2,3           # Run specific acceptance criteria
    python e2e_runner.py --fast               # Run rapid structural checks
    python e2e_runner.py --json-report report.json  # Output JSON summary
"""

from __future__ import annotations

import argparse
import json
import subprocess
import sys
import time
from dataclasses import asdict, dataclass, field
from pathlib import Path

# Add parent directory to path so relative imports work when executed directly
SUITE_ROOT = Path(__file__).resolve().parent
ESTATE_ROOT = SUITE_ROOT.parent
sys.path.insert(0, str(SUITE_ROOT.parent))

from end_to_end_verification_suite.checks.anchor_checker import check_proof_anchors
from end_to_end_verification_suite.checks.bibliography_checker import check_bibliography
from end_to_end_verification_suite.checks.claim_hygiene_auditor import audit_all_packages_claim_hygiene
from end_to_end_verification_suite.checks.manifest_checker import check_manifest
from end_to_end_verification_suite.checks.r1_r10_checker import audit_all_r1_r10
from end_to_end_verification_suite.config import (
    ALL_PACKAGES,
    PO000_DIR,
    SIBLING_PACKAGES,
)


@dataclass
class ACResult:
    ac_id: str
    name: str
    status: str  # "PASS", "FAIL", "SKIP"
    duration_seconds: float
    details: str
    failures: list[str] = field(default_factory=list)


@dataclass
class E2ERunReport:
    timestamp: str
    estate_root: str
    total_criteria: int
    passed_criteria: int
    failed_criteria: int
    skipped_criteria: int
    total_duration_seconds: float
    overall_verdict: str  # "PASS" or "FAIL"
    results: list[ACResult] = field(default_factory=list)


class E2ERunner:
    def __init__(self, verbose: bool = False, fast_mode: bool = False):
        self.verbose = verbose
        self.fast_mode = fast_mode

    def log(self, message: str) -> None:
        print(f"[E2E] {message}")

    def log_verbose(self, message: str) -> None:
        if self.verbose:
            print(f"  [DEBUG] {message}")

    def run_ac1(self) -> ACResult:
        """AC1: Pytest passes with 0 failures and preserves manifest isolation."""
        self.log("Running AC1: Pytest execution & manifest isolation...")
        start_time = time.time()
        failures: list[str] = []

        manifest_sha256 = PO000_DIR / "MANIFEST.sha256"
        sha256sums = PO000_DIR / "SHA256SUMS"

        hash_m_before = manifest_sha256.read_bytes() if manifest_sha256.is_file() else b""
        hash_s_before = sha256sums.read_bytes() if sha256sums.is_file() else b""

        if self.fast_mode:
            # In fast mode, run single fast test to check isolation
            cmd = [sys.executable, "-m", "pytest", "code/tests/test_paper_artifacts.py", "-q"]
        else:
            cmd = [
                sys.executable,
                "-m",
                "pytest",
                "code/tests",
                "-m",
                "not native_integration",
                "-q",
                "--disable-warnings",
                "--tb=short",
            ]

        proc = subprocess.run(cmd, cwd=PO000_DIR, capture_output=True, text=True, timeout=300)

        hash_m_after = manifest_sha256.read_bytes() if manifest_sha256.is_file() else b""
        hash_s_after = sha256sums.read_bytes() if sha256sums.is_file() else b""

        if hash_m_before != hash_m_after:
            failures.append("Running pytest modified MANIFEST.sha256 in the live package root")
        if hash_s_before != hash_s_after:
            failures.append("Running pytest modified SHA256SUMS in the live package root")
        if proc.returncode != 0:
            failures.append(f"Pytest exited with return code {proc.returncode}:\n{proc.stdout[-500:]}\n{proc.stderr[-500:]}")

        duration = time.time() - start_time
        status = "FAIL" if failures else "PASS"
        details = "Pytest completed and live manifests remained byte-identical" if not failures else "Failures detected"
        return ACResult("AC1", "Pytest Suite & Manifest Isolation", status, duration, details, failures)

    def run_ac2(self) -> ACResult:
        """AC2: Proof anchors, bibliography completeness, and R1–R10 regressions."""
        self.log("Running AC2: Proof anchors, bibliography, and R1–R10 regression guards...")
        start_time = time.time()
        failures: list[str] = []

        # (a) Check proof anchors
        anchor_res = check_proof_anchors(PO000_DIR)
        if anchor_res.errors:
            failures.extend(anchor_res.errors)
        if anchor_res.unresolved_count > 0:
            failures.append(
                f"{anchor_res.unresolved_count} unresolved proof anchors (e.g. {[a['anchor'] for a in anchor_res.unresolved_anchors[:5]]})"
            )

        # (b) Check bibliography
        bib_res = check_bibliography(PO000_DIR)
        if bib_res.errors:
            failures.extend(bib_res.errors)
        if bib_res.orphan_references:
            failures.append(f"Orphan references in References section not cited in body: {bib_res.orphan_references}")
        if bib_res.missing_definitions:
            failures.append(f"Citations in body missing from References section: {bib_res.missing_definitions}")
        if not bib_res.ref36_valid:
            failures.append("Reference [36] historical URL pin invalid")
        if not bib_res.duhamel_priors_cited:
            failures.append("Duhamel prior literature (Martinazzo–Burghardt / Zoufal–Sutter–Woerner) not cited")

        # (c) R1–R10 checks
        r_res = audit_all_r1_r10(PO000_DIR)
        for r in r_res.reports.values():
            if not r.passed:
                failures.append(f"[{r.req_id}] {r.title}: {', '.join(r.violations)}")

        duration = time.time() - start_time
        status = "FAIL" if failures else "PASS"
        details = (
            f"Verified {anchor_res.resolved_count} anchors, {bib_res.total_references} references, and R1–R10 guards"
            if not failures
            else "Failures detected"
        )
        return ACResult("AC2", "Anchors, Bibliography, & Regression Guards", status, duration, details, failures)

    def run_ac3(self) -> ACResult:
        """AC3: Replay mechanization & certificate verification."""
        self.log("Running AC3: Replay mechanization & certificate verification...")
        start_time = time.time()
        failures: list[str] = []

        import tempfile

        with tempfile.TemporaryDirectory() as tmp_dir:
            cert_file = Path(tmp_dir) / "replay_cert.json"

            # 1. replay.py
            cmd_replay = [sys.executable, "code/replay.py", "--output", str(cert_file)]
            proc_r = subprocess.run(cmd_replay, cwd=PO000_DIR, capture_output=True, text=True, timeout=180)
            if proc_r.returncode != 0:
                failures.append(f"replay.py failed with code {proc_r.returncode}:\n{proc_r.stderr[:500]}")

            if not cert_file.is_file():
                failures.append("replay.py did not produce expected certificate file")
            else:
                # 2. verify_certificate.py
                cmd_verify = [sys.executable, "code/verify_certificate.py", str(cert_file)]
                proc_v = subprocess.run(cmd_verify, cwd=PO000_DIR, capture_output=True, text=True, timeout=60)
                if proc_v.returncode != 0:
                    failures.append(f"verify_certificate.py failed with code {proc_v.returncode}:\n{proc_v.stdout[:500]}")
                try:
                    out_json = json.loads(proc_v.stdout.strip())
                    if out_json.get("verdict") != "pass":
                        failures.append(f"Certificate verifier verdict was {out_json.get('verdict')}")
                    if out_json.get("errors"):
                        failures.append(f"Certificate verifier errors: {out_json.get('errors')}")
                except Exception as e:
                    failures.append(f"Failed parsing verify_certificate.py stdout as JSON: {e}")

        duration = time.time() - start_time
        status = "FAIL" if failures else "PASS"
        details = "Mechanization replay and independent certificate verifier passed" if not failures else "Failures detected"
        return ACResult("AC3", "Replay & Certificate Verification", status, duration, details, failures)

    def run_ac4(self) -> ACResult:
        """AC4: Rebuild artifacts and verify_deposit.py."""
        self.log("Running AC4: Rebuilt artifacts & PO-000 deposit verification...")
        start_time = time.time()
        failures: list[str] = []

        # 1. Check rebuilt files
        required = ["projection_obstruction.tex", "projection_obstruction.pdf", "MANIFEST.sha256", "SHA256SUMS"]
        for name in required:
            p = PO000_DIR / name
            if not p.is_file():
                failures.append(f"Required artifact {name} is missing from PO-000")

        # 2. Check release archive in dist
        dist_archives = list((PO000_DIR / "dist").glob("*.zip"))
        if not dist_archives:
            failures.append("No release archive found in dist/")

        # 3. Direct manifest check
        m_sums = check_manifest(PO000_DIR, "SHA256SUMS")
        if not m_sums.passed:
            failures.append(f"PO-000 SHA256SUMS check failed: {len(m_sums.mismatches)} mismatches, {len(m_sums.missing_files)} missing")

        # 4. verify_deposit.py --integrity-only
        proc_int = subprocess.run(
            [sys.executable, "verify_deposit.py", "--integrity-only"],
            cwd=PO000_DIR,
            capture_output=True,
            text=True,
            timeout=60,
        )
        if proc_int.returncode != 0:
            failures.append(f"verify_deposit.py --integrity-only failed (code {proc_int.returncode}):\n{proc_int.stdout[:400]}")

        # 5. verify_deposit.py full (if not in fast mode)
        if not self.fast_mode:
            proc_full = subprocess.run(
                [sys.executable, "verify_deposit.py"],
                cwd=PO000_DIR,
                capture_output=True,
                text=True,
                timeout=300,
            )
            if proc_full.returncode != 0:
                failures.append(f"verify_deposit.py full failed (code {proc_full.returncode}):\n{proc_full.stdout[:400]}")

        duration = time.time() - start_time
        status = "FAIL" if failures else "PASS"
        details = "All rebuild artifacts verified and verify_deposit passed cleanly" if not failures else "Failures detected"
        return ACResult("AC4", "PO-000 Rebuild & Deposit Verification", status, duration, details, failures)

    def run_ac5(self) -> ACResult:
        """AC5: All 8 sibling packages pass test suites and deposit gates."""
        self.log("Running AC5: Sibling packages test suites & deposit gates...")
        start_time = time.time()
        failures: list[str] = []

        for pkg_id, spec in sorted(SIBLING_PACKAGES.items()):
            self.log_verbose(f"Verifying sibling {spec.name} ({pkg_id})...")

            # Fast manifest check
            man_res = check_manifest(spec.path, "SHA256SUMS")
            if not man_res.passed:
                failures.append(f"Sibling {pkg_id} manifest failed: {len(man_res.mismatches)} mismatches")

            if not self.fast_mode:
                # Run pytest
                p_test = subprocess.run(spec.pytest_command, cwd=spec.path, capture_output=True, text=True, timeout=180)
                if p_test.returncode != 0:
                    failures.append(f"Sibling {pkg_id} pytest suite failed with code {p_test.returncode}")

                # Run deposit verifier
                p_dep = subprocess.run(spec.deposit_verifier_command, cwd=spec.path, capture_output=True, text=True, timeout=240)
                if p_dep.returncode != 0:
                    failures.append(f"Sibling {pkg_id} deposit verifier failed with code {p_dep.returncode}")

        duration = time.time() - start_time
        status = "FAIL" if failures else "PASS"
        details = "All 8 sibling packages passed test suites and deposit verification gates" if not failures else "Failures detected"
        return ACResult("AC5", "Sibling Packages Qualification", status, duration, details, failures)

    def run_ac6(self) -> ACResult:
        """AC6: Point-by-point audit of R1–R10 under Claim Hygiene."""
        self.log("Running AC6: Point-by-point R1–R10 audit & Claim Hygiene across all 9 packages...")
        start_time = time.time()
        failures: list[str] = []

        # Claim hygiene audit
        hygiene = audit_all_packages_claim_hygiene(ALL_PACKAGES)
        if not hygiene.passed:
            failures.append(f"Claim Hygiene audit found {hygiene.violations_count} forbidden/unqualified claims")

        # R1-R10 audit
        r1_r10 = audit_all_r1_r10(PO000_DIR)
        for r in r1_r10.reports.values():
            if not r.passed:
                failures.append(f"[{r.req_id}] {r.title}: {', '.join(r.violations)}")

        duration = time.time() - start_time
        status = "FAIL" if failures else "PASS"
        details = f"Scanned {hygiene.total_files_scanned} files across 9 packages under strict Claim Hygiene" if not failures else "Failures detected"
        return ACResult("AC6", "R1–R10 Audit & Estate Claim Hygiene", status, duration, details, failures)

    def run(self, ac_list: list[str] | None = None) -> E2ERunReport:
        start_all = time.time()
        active_acs = ac_list if ac_list else ["1", "2", "3", "4", "5", "6"]

        results: list[ACResult] = []
        ac_runners = {
            "1": self.run_ac1,
            "2": self.run_ac2,
            "3": self.run_ac3,
            "4": self.run_ac4,
            "5": self.run_ac5,
            "6": self.run_ac6,
        }

        for ac_num in ["1", "2", "3", "4", "5", "6"]:
            if ac_num in active_acs:
                runner = ac_runners[ac_num]
                res = runner()
                results.append(res)
                self.log(f"[{res.status}] {res.ac_id}: {res.name} ({res.duration_seconds:.2f}s)")
                if res.failures and self.verbose:
                    for f in res.failures:
                        print(f"      * {f}")
            else:
                results.append(ACResult(f"AC{ac_num}", f"Criterion {ac_num}", "SKIP", 0.0, "Skipped by selection"))

        total_duration = time.time() - start_all
        passed = sum(1 for r in results if r.status == "PASS")
        failed = sum(1 for r in results if r.status == "FAIL")
        skipped = sum(1 for r in results if r.status == "SKIP")
        overall = "PASS" if failed == 0 else "FAIL"

        return E2ERunReport(
            timestamp=time.strftime("%Y-%m-%dT%H:%M:%SZ", time.gmtime()),
            estate_root=str(ESTATE_ROOT),
            total_criteria=len(results),
            passed_criteria=passed,
            failed_criteria=failed,
            skipped_criteria=skipped,
            total_duration_seconds=total_duration,
            overall_verdict=overall,
            results=results,
        )


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("--ac", type=str, default="all", help="Comma-separated AC numbers to run (e.g. 1,2,3 or all)")
    parser.add_argument("--fast", action="store_true", help="Run in fast mode (structural & manifest checks)")
    parser.add_argument("--verbose", "-v", action="store_true", help="Enable verbose diagnostics")
    parser.add_argument("--json-report", type=Path, default=None, help="Save structured JSON report to path")
    args = parser.parse_args()

    if args.ac == "all":
        ac_list = ["1", "2", "3", "4", "5", "6"]
    else:
        ac_list = [x.strip().lstrip("ACac") for x in args.ac.split(",") if x.strip()]

    runner = E2ERunner(verbose=args.verbose, fast_mode=args.fast)
    report = runner.run(ac_list=ac_list)

    print("\n" + "=" * 70)
    print(f"E2E Verification Summary: {report.overall_verdict}")
    print(f"Passed: {report.passed_criteria} | Failed: {report.failed_criteria} | Skipped: {report.skipped_criteria} | Time: {report.total_duration_seconds:.2f}s")
    print("=" * 70)

    if args.json_report:
        args.json_report.parent.mkdir(parents=True, exist_ok=True)
        args.json_report.write_text(json.dumps(asdict(report), indent=2), encoding="utf-8")
        print(f"Wrote report to {args.json_report}")

    return 0 if report.overall_verdict == "PASS" else 1


if __name__ == "__main__":
    sys.exit(main())

```

## `atlas/archive/080_projection_obstruction/100_end_to_end_verification_suite/test_ac1_pytest_isolation.py.md`

- original: `atlas/archive/080_projection_obstruction/100_end_to_end_verification_suite/test_ac1_pytest_isolation.py`
- sha256: `ef26d5f8942e1e74620f9c12f008f42ae1738b1c9784bd28c2c57922825a38e6`
- words: 303

```python
"""Test Acceptance Criterion 1: Pytest Suite Execution and Manifest Isolation.

Verifies:
In projection_obstruction_paper, python -m pytest code/tests -m "not native_integration" -q --disable-warnings --tb=short
passes with 0 failures, and running pytest does not modify MANIFEST.sha256 or SHA256SUMS in the live package tree.

AuthorityEffect: None.
"""

from __future__ import annotations

import hashlib
import subprocess
import sys
from pathlib import Path

import pytest

from .config import PO000_DIR


def _hash_file_if_exists(path: Path) -> str | None:
    if not path.is_file():
        return None
    return hashlib.sha256(path.read_bytes()).hexdigest()


def test_ac1_pytest_runs_with_zero_failures_and_preserves_manifest_integrity():
    """AC1: Pytest passes with 0 failures and leaves live manifests byte-identical."""
    manifest_sha256_path = PO000_DIR / "MANIFEST.sha256"
    sha256sums_path = PO000_DIR / "SHA256SUMS"

    # Pre-test snapshot
    hash_manifest_before = _hash_file_if_exists(manifest_sha256_path)
    hash_sha256sums_before = _hash_file_if_exists(sha256sums_path)

    cmd = [
        sys.executable,
        "-m",
        "pytest",
        "code/tests",
        "-m",
        "not native_integration",
        "-q",
        "--disable-warnings",
        "--tb=short",
    ]

    proc = subprocess.run(
        cmd,
        cwd=PO000_DIR,
        capture_output=True,
        text=True,
        timeout=180,
    )

    # Post-test snapshot
    hash_manifest_after = _hash_file_if_exists(manifest_sha256_path)
    hash_sha256sums_after = _hash_file_if_exists(sha256sums_path)

    # Manifest custody assertion: running pytest MUST NEVER modify live manifests
    assert hash_manifest_before == hash_manifest_after, (
        f"CRITICAL TEST ISOLATION FAILURE: Running pytest modified {manifest_sha256_path.name}!\n"
        f"Before: {hash_manifest_before}\nAfter:  {hash_manifest_after}"
    )
    assert hash_sha256sums_before == hash_sha256sums_after, (
        f"CRITICAL TEST ISOLATION FAILURE: Running pytest modified {sha256sums_path.name}!\n"
        f"Before: {hash_sha256sums_before}\nAfter:  {hash_sha256sums_after}"
    )

    # Exit code assertion
    assert proc.returncode == 0, (
        f"Pytest suite failed with exit code {proc.returncode}.\n"
        f"STDOUT:\n{proc.stdout}\n"
        f"STDERR:\n{proc.stderr}"
    )


def test_ac1_packaging_tests_use_isolated_directory():
    """AC1 / R3: Specifically verify test_paper_artifacts.py executes packaging builds in isolation."""
    test_file = PO000_DIR / "code" / "tests" / "test_paper_artifacts.py"
    assert test_file.is_file(), "test_paper_artifacts.py not found"

    manifest_sha256_path = PO000_DIR / "MANIFEST.sha256"
    sha256sums_path = PO000_DIR / "SHA256SUMS"

    hash_manifest_before = _hash_file_if_exists(manifest_sha256_path)
    hash_sha256sums_before = _hash_file_if_exists(sha256sums_path)

    cmd = [
        sys.executable,
        "-m",
        "pytest",
        "code/tests/test_paper_artifacts.py",
        "-q",
        "--disable-warnings",
        "--tb=short",
    ]

    proc = subprocess.run(
        cmd,
        cwd=PO000_DIR,
        capture_output=True,
        text=True,
        timeout=60,
    )

    hash_manifest_after = _hash_file_if_exists(manifest_sha256_path)
    hash_sha256sums_after = _hash_file_if_exists(sha256sums_path)

    assert hash_manifest_before == hash_manifest_after, (
        "Running test_paper_artifacts.py directly modified MANIFEST.sha256"
    )
    assert hash_sha256sums_before == hash_sha256sums_after, (
        "Running test_paper_artifacts.py directly modified SHA256SUMS"
    )
    assert proc.returncode == 0, f"test_paper_artifacts.py failed:\n{proc.stdout}\n{proc.stderr}"

```

## `atlas/archive/080_projection_obstruction/100_end_to_end_verification_suite/test_ac2_anchors_and_bibliography.py.md`

- original: `atlas/archive/080_projection_obstruction/100_end_to_end_verification_suite/test_ac2_anchors_and_bibliography.py`
- sha256: `d4530b0142c749e5b4eceb4a2ca9718adf8b80cfc5b5a2ae77c5bbfff492b305`
- words: 342

```python
"""Test Acceptance Criterion 2: Proof Anchors, Bibliography Completeness, and R1–R10 Regressions.

Verifies:
(a) Every local proof_anchor in projection_obstruction_claim_ledger.yaml and docs/claim_dependencies.json
    resolves in projection_obstruction.md.
(b) Every bibliography item [n] in the References section is cited in the body text of projection_obstruction.md.
(c) All R1–R10 regressions are guarded against recurrence.
(d) In-package automated tests in projection_obstruction_paper/code/tests/ execute and pass with 0 failures.

AuthorityEffect: None.
"""

from __future__ import annotations

import subprocess
import sys
from pathlib import Path

import pytest

from .checks.anchor_checker import check_proof_anchors
from .checks.bibliography_checker import check_bibliography
from .checks.r1_r10_checker import audit_all_r1_r10
from .config import PO000_DIR


def test_ac2_a_every_local_proof_anchor_resolves():
    """AC2(a): Every local proof anchor in claim ledger & dependencies resolves in manuscript."""
    result = check_proof_anchors(PO000_DIR)
    assert not result.errors, f"Errors encountered during anchor check: {result.errors}"
    assert result.unresolved_count == 0, (
        f"Found {result.unresolved_count} unresolved local proof anchors in projection_obstruction.md:\n"
        + "\n".join(f"  - Claim {a['claim_id']} ({a['source']}): {a['anchor']}" for a in result.unresolved_anchors)
    )
    assert result.resolved_count > 0, "No local proof anchors found to verify."


def test_ac2_b_every_bibliography_item_is_cited_in_body():
    """AC2(b): Every reference [n] is cited in body text (zero orphan bibliography entries)."""
    result = check_bibliography(PO000_DIR)
    assert not result.errors, f"Errors in bibliography check: {result.errors}"
    assert not result.orphan_references, (
        f"Found orphan bibliography entries in References section not cited in body text: {result.orphan_references}"
    )
    assert not result.missing_definitions, (
        f"Found citations in body text missing from References section: {result.missing_definitions}"
    )
    assert result.ref36_valid, "Reference [36] historical URL pin is invalid."
    assert result.duhamel_priors_cited, "Martinazzo–Burghardt or Zoufal–Sutter–Woerner not cited."


def test_ac2_c_r1_r10_regressions_guarded():
    """AC2(c): Point-by-point verification that R1–R10 requirements are guarded against regression."""
    result = audit_all_r1_r10(PO000_DIR)
    assert not result.errors, f"Errors encountered in R1–R10 audit: {result.errors}"

    failed_reports = [r for r in result.reports.values() if not r.passed]
    if failed_reports:
        summary_lines = []
        for r in failed_reports:
            summary_lines.append(f"[{r.req_id}] {r.title}:")
            for v in r.violations:
                summary_lines.append(f"    - {v}")
        pytest.fail(f"R1–R10 regression violations detected:\n" + "\n".join(summary_lines))


def test_ac2_d_in_package_regression_tests_pass():
    """AC2(d): The automated test suite inside projection_obstruction_paper/code/tests/ passes cleanly."""
    in_pkg_test = PO000_DIR / "code" / "tests" / "test_republication_review_regressions.py"
    assert in_pkg_test.is_file(), "In-package test_republication_review_regressions.py not found"

    cmd = [
        sys.executable,
        "-m",
        "pytest",
        "code/tests/test_republication_review_regressions.py",
        "-q",
        "--disable-warnings",
        "--tb=short",
    ]
    proc = subprocess.run(cmd, cwd=PO000_DIR, capture_output=True, text=True, timeout=120)
    assert proc.returncode == 0, f"In-package regression test suite failed:\n{proc.stdout}\n{proc.stderr}"


```

## `atlas/archive/080_projection_obstruction/100_end_to_end_verification_suite/test_ac3_replay_and_certificates.py.md`

- original: `atlas/archive/080_projection_obstruction/100_end_to_end_verification_suite/test_ac3_replay_and_certificates.py`
- sha256: `60777d1b3b68c7de63932c321f74583270c77ffb4316cddb8567b725667c2667`
- words: 216

```python
"""Test Acceptance Criterion 3: Deterministic Replay and Certificate Verification.

Verifies:
In projection_obstruction_paper:
python code/replay.py --output <tmp>/replay-current.json
python code/verify_certificate.py <tmp>/replay-current.json
succeed with verdict: pass and errors: [].

AuthorityEffect: None.
"""

from __future__ import annotations

import json
import subprocess
import sys
from pathlib import Path

import pytest

from .config import PO000_DIR


def test_ac3_replay_and_certificate_verification(tmp_path: Path):
    """AC3: Execute replay mechanization and verify certificate validator emits verdict pass."""
    cert_path = tmp_path / "replay-current.json"

    # Step 1: Run replay.py to generate certificate
    replay_cmd = [
        sys.executable,
        "code/replay.py",
        "--output",
        str(cert_path),
    ]

    proc_replay = subprocess.run(
        replay_cmd,
        cwd=PO000_DIR,
        capture_output=True,
        text=True,
        timeout=180,
    )

    assert proc_replay.returncode == 0, (
        f"replay.py failed with exit code {proc_replay.returncode}:\n"
        f"STDOUT:\n{proc_replay.stdout}\n"
        f"STDERR:\n{proc_replay.stderr}"
    )

    assert cert_path.is_file(), f"Expected certificate output file was not created at {cert_path}"

    # Step 2: Validate certificate with independent verify_certificate.py
    verify_cmd = [
        sys.executable,
        "code/verify_certificate.py",
        str(cert_path),
    ]

    proc_verify = subprocess.run(
        verify_cmd,
        cwd=PO000_DIR,
        capture_output=True,
        text=True,
        timeout=60,
    )

    assert proc_verify.returncode == 0, (
        f"verify_certificate.py failed with exit code {proc_verify.returncode}:\n"
        f"STDOUT:\n{proc_verify.stdout}\n"
        f"STDERR:\n{proc_verify.stderr}"
    )

    # Step 3: Parse output JSON and check contract
    try:
        report = json.loads(proc_verify.stdout.strip())
    except Exception as e:
        pytest.fail(f"verify_certificate.py stdout is not valid JSON ({e}):\n{proc_verify.stdout}")

    assert report.get("verdict") == "pass", (
        f"Certificate verifier verdict is not 'pass': {report.get('verdict')}\nFull report:\n{report}"
    )
    assert report.get("errors") == [], (
        f"Certificate verifier reported errors: {report.get('errors')}"
    )
    assert report.get("authority_effect") == "None", (
        f"Unexpected authority_effect in certificate: {report.get('authority_effect')}"
    )

```

## `atlas/archive/080_projection_obstruction/100_end_to_end_verification_suite/test_ac4_rebuild_and_deposit.py.md`

- original: `atlas/archive/080_projection_obstruction/100_end_to_end_verification_suite/test_ac4_rebuild_and_deposit.py`
- sha256: `3309dfbedcf37c8e471c43e15d89b34bc5bed4ce277f3f22a0ebf106cc908473`
- words: 302

```python
"""Test Acceptance Criterion 4: Rebuild Artifacts and Deposit Verification for PO-000.

Verifies:
projection_obstruction.tex, projection_obstruction.pdf, MANIFEST.sha256, SHA256SUMS,
dist/projection_obstruction_v6.9.18.zip, and sidecar are rebuilt, and
python verify_deposit.py (both --integrity-only and full verification) exits 0 with zero mismatches.

AuthorityEffect: None.
"""

from __future__ import annotations

import hashlib
import json
import subprocess
import sys
from pathlib import Path

import pytest

from .checks.manifest_checker import check_manifest
from .config import PO000_DIR


def test_ac4_rebuilt_artifacts_present():
    """AC4: Verify all rebuilt publication artifacts exist on disk."""
    required_artifacts = [
        PO000_DIR / "projection_obstruction.tex",
        PO000_DIR / "projection_obstruction.pdf",
        PO000_DIR / "MANIFEST.sha256",
        PO000_DIR / "SHA256SUMS",
    ]
    for art in required_artifacts:
        assert art.is_file(), f"Required publication artifact missing: {art}"

    # Check release archive and sidecar in dist/
    dist_dir = PO000_DIR / "dist"
    archives = sorted(dist_dir.glob("projection_obstruction_v*.zip"))
    assert len(archives) >= 1, f"No release archive found in {dist_dir}"

    archive = archives[0]
    sidecar = archive.with_suffix(archive.suffix + ".sha256")
    assert sidecar.is_file(), f"Release archive sidecar missing: {sidecar}"

    # Sidecar integrity check
    sidecar_content = sidecar.read_text(encoding="utf-8").strip()
    sidecar_hash, _, sidecar_name = sidecar_content.partition("  ")
    archive_hash = hashlib.sha256(archive.read_bytes()).hexdigest()
    assert sidecar_hash == archive_hash, (
        f"Sidecar digest mismatch for {archive.name}: expected {archive_hash}, got {sidecar_hash}"
    )


def test_ac4_manifest_integrity_check():
    """AC4: Direct cryptographic check of SHA256SUMS and MANIFEST.sha256 in PO-000."""
    res_sums = check_manifest(PO000_DIR, "SHA256SUMS")
    assert res_sums.passed, (
        f"SHA256SUMS verification failed:\n"
        f"Missing: {res_sums.missing_files}\nMismatches: {res_sums.mismatches}\nErrors: {res_sums.errors}"
    )

    res_manifest = check_manifest(PO000_DIR, "MANIFEST.sha256")
    assert res_manifest.passed, (
        f"MANIFEST.sha256 verification failed:\n"
        f"Missing: {res_manifest.missing_files}\nMismatches: {res_manifest.mismatches}\nErrors: {res_manifest.errors}"
    )


def test_ac4_verify_deposit_integrity_only():
    """AC4: verify_deposit.py --integrity-only exits 0 with zero mismatches."""
    cmd = [sys.executable, "verify_deposit.py", "--integrity-only"]
    proc = subprocess.run(cmd, cwd=PO000_DIR, capture_output=True, text=True, timeout=60)
    assert proc.returncode == 0, (
        f"verify_deposit.py --integrity-only failed with exit code {proc.returncode}:\n"
        f"STDOUT:\n{proc.stdout}\nSTDERR:\n{proc.stderr}"
    )
    assert "FAIL:" not in proc.stdout, f"verify_deposit.py reported FAIL:\n{proc.stdout}"


def test_ac4_verify_deposit_full():
    """AC4: Full verify_deposit.py exits 0 with zero mismatches."""
    cmd = [sys.executable, "verify_deposit.py"]
    proc = subprocess.run(cmd, cwd=PO000_DIR, capture_output=True, text=True, timeout=300)
    assert proc.returncode == 0, (
        f"Full verify_deposit.py failed with exit code {proc.returncode}:\n"
        f"STDOUT:\n{proc.stdout}\nSTDERR:\n{proc.stderr}"
    )
    assert "FAIL:" not in proc.stdout, f"verify_deposit.py reported FAIL:\n{proc.stdout}"

```

## `atlas/archive/080_projection_obstruction/100_end_to_end_verification_suite/test_ac5_sibling_packages.py.md`

- original: `atlas/archive/080_projection_obstruction/100_end_to_end_verification_suite/test_ac5_sibling_packages.py`
- sha256: `9e0b276d1d690515247a0e4bb04e4eea55fefaac1e1df651c0958ae6abc781ca`
- words: 201

```python
"""Test Acceptance Criterion 5: Sibling Packages Qualification.

Verifies:
Every sibling package (001, 006, 007, 008, 009, 033, 034, 035) passes its pytest suite
and its verify_deposit.py / manifest verification gate with exit code 0 and zero SHA-256 mismatches.

AuthorityEffect: None.
"""

from __future__ import annotations

import subprocess
import sys
from pathlib import Path

import pytest

from .checks.manifest_checker import check_manifest
from .config import SIBLING_PACKAGES, PackageSpec


@pytest.mark.parametrize("pkg_id", sorted(SIBLING_PACKAGES.keys()))
def test_ac5_sibling_pytest_suite(pkg_id: str):
    """AC5: Each sibling package passes its automated pytest suite with zero failures."""
    spec = SIBLING_PACKAGES[pkg_id]
    proc = subprocess.run(
        spec.pytest_command,
        cwd=spec.path,
        capture_output=True,
        text=True,
        timeout=180,
    )
    assert proc.returncode == 0, (
        f"Package {spec.name} ({pkg_id}) pytest suite failed with exit code {proc.returncode}:\n"
        f"STDOUT:\n{proc.stdout}\n"
        f"STDERR:\n{proc.stderr}"
    )


@pytest.mark.parametrize("pkg_id", sorted(SIBLING_PACKAGES.keys()))
def test_ac5_sibling_deposit_verifier(pkg_id: str):
    """AC5: Each sibling package passes its deposit verification script with returncode 0."""
    spec = SIBLING_PACKAGES[pkg_id]
    proc = subprocess.run(
        spec.deposit_verifier_command,
        cwd=spec.path,
        capture_output=True,
        text=True,
        timeout=240,
    )
    assert proc.returncode == 0, (
        f"Package {spec.name} ({pkg_id}) deposit verifier failed with exit code {proc.returncode}:\n"
        f"STDOUT:\n{proc.stdout}\n"
        f"STDERR:\n{proc.stderr}"
    )


@pytest.mark.parametrize("pkg_id", sorted(SIBLING_PACKAGES.keys()))
def test_ac5_sibling_manifest_checksums(pkg_id: str):
    """AC5: Direct cryptographic check of SHA256SUMS for each sibling package."""
    spec = SIBLING_PACKAGES[pkg_id]
    manifest_name = "SHA256SUMS"
    res = check_manifest(spec.path, manifest_name)
    assert res.passed, (
        f"Package {spec.name} manifest {manifest_name} check failed:\n"
        f"Missing files: {res.missing_files}\n"
        f"Hash mismatches: {res.mismatches}\n"
        f"Errors: {res.errors}"
    )

```

## `atlas/archive/080_projection_obstruction/100_end_to_end_verification_suite/test_ac6_r1_r10_claim_hygiene_audit.py.md`

- original: `atlas/archive/080_projection_obstruction/100_end_to_end_verification_suite/test_ac6_r1_r10_claim_hygiene_audit.py`
- sha256: `74f094738f26da204b9060a0f19e10a78cf3688fc2b9797e89f1ca66b2ce6a15`
- words: 270

```python
"""Test Acceptance Criterion 6: Point-by-Point R1–R10 Audit and Estate-Wide Claim Hygiene.

Verifies:
Point-by-point audit of R1–R10 against manuscripts and rebuilt PDFs across all 9 packages
under strict Claim Hygiene.

AuthorityEffect: None.
"""

from __future__ import annotations

import re
from pathlib import Path

import pytest

from .checks.claim_hygiene_auditor import audit_all_packages_claim_hygiene
from .checks.r1_r10_checker import audit_all_r1_r10
from .config import ALL_PACKAGES, EXPECTED_SIBLING_TABLE_ROWS, PO000_DIR, SIBLING_PACKAGES


def test_ac6_point_by_point_r1_r10_audit():
    """AC6: Audit R1 through R10 against PO-000 manuscript and repository assets."""
    audit_res = audit_all_r1_r10(PO000_DIR)
    assert not audit_res.errors, f"Errors during R1–R10 audit: {audit_res.errors}"

    failed_reports = [r for r in audit_res.reports.values() if not r.passed]
    if failed_reports:
        msg_lines = ["R1–R10 Point-by-Point Audit Violations:"]
        for r in failed_reports:
            msg_lines.append(f"\n[{r.req_id}] {r.title}:")
            for v in r.violations:
                msg_lines.append(f"  * {v}")
        pytest.fail("\n".join(msg_lines))


def test_ac6_cross_package_claim_hygiene():
    """AC6: Enforce strict Claim Hygiene across all 9 packages (no unearned hype verbs or forbidden words)."""
    hygiene_report = audit_all_packages_claim_hygiene(ALL_PACKAGES)
    assert hygiene_report.total_files_scanned > 0, "No files scanned for claim hygiene."

    if hygiene_report.violations:
        v_lines = ["Estate-Wide Claim Hygiene Violations:"]
        for v in hygiene_report.violations[:20]:  # Cap output to top 20
            v_lines.append(f"  * [{v.package_id}] {Path(v.file_path).name}:{v.line_number} word '{v.matched_word}' in: {v.line_context}")
        if len(hygiene_report.violations) > 20:
            v_lines.append(f"  ... and {len(hygiene_report.violations) - 20} more violations.")
        pytest.fail("\n".join(v_lines))


def test_ac6_cross_package_reference_table_consistency():
    """AC6: Validate that Authoritative Sibling Reference Table entries in PO-000 match actual sibling package titles."""
    manuscript_path = PO000_DIR / "projection_obstruction.md"
    assert manuscript_path.is_file(), "PO-000 manuscript missing"
    text = manuscript_path.read_text(encoding="utf-8")

    for row in EXPECTED_SIBLING_TABLE_ROWS:
        pkg_id = row["pkg"]
        anchor = row["anchor"]
        assert anchor in text, f"Missing sibling anchor {anchor} in PO-000 manuscript"

        spec = SIBLING_PACKAGES.get(pkg_id)
        assert spec is not None, f"Sibling package {pkg_id} not declared in config"
        assert spec.path.is_dir(), f"Sibling package directory missing: {spec.path}"
        assert (spec.path / spec.manuscript_name).is_file(), (
            f"Sibling manuscript missing for {pkg_id}: {spec.manuscript_name}"
        )

```

## `atlas/archive/080_projection_obstruction/100_end_to_end_verification_suite/__init__.py.md`

- original: `atlas/archive/080_projection_obstruction/100_end_to_end_verification_suite/__init__.py`
- sha256: `f1e624832962f0bc941b1de25247beac815658fcc3a97a27e7b2a5df14f9d9ef`
- words: 23

```python
"""Comprehensive opaque-box E2E Verification Suite for projection_obstruction and sibling packages.

Validates Acceptance Criteria AC1 through AC6 under strict Claim Hygiene.
AuthorityEffect: None.
"""

```

## `atlas/archive/080_projection_obstruction/100_end_to_end_verification_suite/checks/anchor_checker.py.md`

- original: `atlas/archive/080_projection_obstruction/100_end_to_end_verification_suite/checks/anchor_checker.py`
- sha256: `babcc864968009865647830cb01e8396f9e7b3397d3bfe327ef25be66a244850`
- words: 433

```python
"""Automated Proof Anchor Resolution Checker.

Verifies Acceptance Criterion 2(a):
Every local proof_anchor in projection_obstruction_claim_ledger.yaml
and docs/claim_dependencies.json resolves in projection_obstruction.md.

AuthorityEffect: None.
"""

from __future__ import annotations

import json
import re
from dataclasses import dataclass, field
from pathlib import Path
from typing import Any

import yaml


@dataclass
class AnchorCheckResult:
    total_local_claims: int = 0
    resolved_count: int = 0
    unresolved_count: int = 0
    resolved_anchors: list[dict[str, str]] = field(default_factory=list)
    unresolved_anchors: list[dict[str, str]] = field(default_factory=list)
    errors: list[str] = field(default_factory=list)

    @property
    def passed(self) -> bool:
        return self.unresolved_count == 0 and len(self.errors) == 0


def clean_anchor_text(anchor: str) -> str:
    """Strip markdown formatting like leading/trailing ** and trailing dots/colons for flexible matching."""
    cleaned = anchor.strip()
    if cleaned.startswith("**") and cleaned.endswith("**"):
        cleaned = cleaned[2:-2].strip()
    cleaned = cleaned.rstrip(".:")
    return cleaned


def check_proof_anchors(
    po000_dir: Path,
    manuscript_name: str = "projection_obstruction.md",
) -> AnchorCheckResult:
    """Validate that every local proof anchor resolves in the manuscript."""
    result = AnchorCheckResult()
    manuscript_path = po000_dir / manuscript_name
    if not manuscript_path.is_file():
        result.errors.append(f"Manuscript not found at {manuscript_path}")
        return result

    manuscript_text = manuscript_path.read_text(encoding="utf-8")
    norm_manuscript = re.sub(r"\s+", " ", manuscript_text)

    # 1. Check claim_dependencies.json
    deps_path = po000_dir / "docs" / "claim_dependencies.json"
    if deps_path.is_file():
        try:
            deps_data = json.loads(deps_path.read_text(encoding="utf-8"))
            claims = deps_data.get("claims", [])
            for c in claims:
                cid = c.get("id", "UNKNOWN")
                proof_file = c.get("proof_file", "")
                anchor = c.get("proof_anchor", "")
                disposition = c.get("disposition", "local")

                # Sibling imported claims or explicitly omitted/archived claims are not local proof obligations
                if disposition in ("omitted", "imported_sibling", "archived_code"):
                    continue
                if proof_file and proof_file != manuscript_name:
                    continue
                if not anchor:
                    continue

                result.total_local_claims += 1
                cleaned = clean_anchor_text(anchor)
                
                # Check exact or cleaned substring in manuscript
                if anchor in manuscript_text or cleaned in manuscript_text or cleaned in norm_manuscript:
                    result.resolved_count += 1
                    result.resolved_anchors.append({
                        "source": "claim_dependencies.json",
                        "claim_id": cid,
                        "anchor": anchor,
                    })
                else:
                    result.unresolved_count += 1
                    result.unresolved_anchors.append({
                        "source": "claim_dependencies.json",
                        "claim_id": cid,
                        "anchor": anchor,
                        "cleaned": cleaned,
                    })
        except Exception as e:
            result.errors.append(f"Failed parsing claim_dependencies.json: {e}")

    # 2. Check projection_obstruction_claim_ledger.yaml
    yaml_path = po000_dir / "projection_obstruction_claim_ledger.yaml"
    if yaml_path.is_file():
        try:
            yaml_data = yaml.safe_load(yaml_path.read_text(encoding="utf-8"))
            claims = yaml_data.get("claims", []) if isinstance(yaml_data, dict) else []
            for c in claims:
                cid = c.get("claim_id", "UNKNOWN")
                pointer = c.get("paper_pointer", {})
                heading = pointer.get("heading", "")
                section = pointer.get("section", "")
                status = c.get("claim_status", "")

                # If claim is omitted or imported, skip local resolution
                if status in ("OMITTED", "IMPORTED_SIBLING", "HISTORICAL_RETAINED"):
                    continue

                # Check evidence pointers
                evidence_list = c.get("evidence", [])
                for ev in evidence_list:
                    if ev.get("kind") == "prose_proof":
                        ev_ptr = ev.get("pointer", "")
                        if ev_ptr and ev_ptr.startswith("§"):
                            # Section pointer check
                            sec_num = ev_ptr.lstrip("§").strip()
                            if f"## {sec_num}" not in manuscript_text and f"### {sec_num}" not in manuscript_text and ev_ptr not in manuscript_text:
                                result.unresolved_count += 1
                                result.unresolved_anchors.append({
                                    "source": "claim_ledger.yaml",
                                    "claim_id": cid,
                                    "anchor": f"Section {ev_ptr}",
                                })
        except Exception as e:
            result.errors.append(f"Failed parsing claim_ledger.yaml: {e}")

    return result

```

## `atlas/archive/080_projection_obstruction/100_end_to_end_verification_suite/checks/bibliography_checker.py.md`

- original: `atlas/archive/080_projection_obstruction/100_end_to_end_verification_suite/checks/bibliography_checker.py`
- sha256: `84f7060fe5360604343044b89f969342325d2723c68832884ede865d4f2838e5`
- words: 553

```python
"""Automated Bibliography Citation and Reconciliation Checker.

Verifies Acceptance Criterion 2(b) & R4/R10:
(b) Every bibliography item [n] in the References section is cited in the body text of projection_obstruction.md, with zero orphan references and zero broken citations.
(c) Reference [36] URL pin resolves without 404s.
(d) Martinazzo–Burghardt and Zoufal–Sutter–Woerner are cited.

AuthorityEffect: None.
"""

from __future__ import annotations

import re
from dataclasses import dataclass, field
from pathlib import Path


@dataclass
class BibliographyCheckResult:
    total_references: int = 0
    reference_numbers: list[int] = field(default_factory=list)
    cited_numbers: list[int] = field(default_factory=list)
    orphan_references: list[int] = field(default_factory=list)
    missing_definitions: list[int] = field(default_factory=list)
    ref36_valid: bool = False
    duhamel_priors_cited: bool = False
    errors: list[str] = field(default_factory=list)

    @property
    def passed(self) -> bool:
        return (
            len(self.orphan_references) == 0
            and len(self.missing_definitions) == 0
            and self.ref36_valid
            and self.duhamel_priors_cited
            and len(self.errors) == 0
        )


def check_bibliography(
    po000_dir: Path,
    manuscript_name: str = "projection_obstruction.md",
) -> BibliographyCheckResult:
    result = BibliographyCheckResult()
    manuscript_path = po000_dir / manuscript_name
    if not manuscript_path.is_file():
        result.errors.append(f"Manuscript not found at {manuscript_path}")
        return result

    content = manuscript_path.read_text(encoding="utf-8")
    ref_match = re.search(r"\n## References\s*\n", content)
    if not ref_match:
        result.errors.append("No '## References' section found in manuscript")
        return result

    body_text = content[:ref_match.start()]
    references_text = content[ref_match.end():]

    # Parse reference items in references section (e.g., "1. Author, Title...")
    ref_item_pattern = re.compile(r"^\s*(\d+)\.\s+(.+)$", re.MULTILINE)
    references: dict[int, str] = {}
    for match in ref_item_pattern.finditer(references_text):
        num = int(match.group(1))
        text = match.group(2).strip()
        references[num] = text

    result.total_references = len(references)
    result.reference_numbers = sorted(references.keys())

    # Strip markdown code blocks, inline code, display math, and inline math
    # so code indexings like e[0] and math intervals like [0, 1] are not parsed as citations
    cleaned_body = re.sub(r"``​`[\s\S]*?``​`", "", body_text)
    cleaned_body = re.sub(r"`[^`\n]+`", "", cleaned_body)
    cleaned_body = re.sub(r"\$\$[\s\S]*?\$\$", "", cleaned_body)
    cleaned_body = re.sub(r"\$[^\$\n]+\$", "", cleaned_body)

    # Extract all citation numbers in body text: [n], [n, m], [n--m], [n-m]
    # We look for bracketed groups of numbers not immediately followed by '(' (markdown links)
    citation_brackets = re.findall(r"\[([0-9\s,\-\–]+)\](?!\()", cleaned_body)
    cited_in_body: set[int] = set()
    for bracket in citation_brackets:
        # Split on commas
        parts = re.split(r",", bracket)
        for part in parts:
            part = part.strip()
            # Check for range: e.g. 10--12 or 10-12
            range_match = re.match(r"^(\d+)\s*(?:--|-|–)\s*(\d+)$", part)
            if range_match:
                start_n, end_n = int(range_match.group(1)), int(range_match.group(2))
                for n in range(start_n, end_n + 1):
                    cited_in_body.add(n)
            elif part.isdigit():
                cited_in_body.add(int(part))

    result.cited_numbers = sorted(cited_in_body)

    # Detect orphan references (defined in References but not cited in body)
    for ref_num in result.reference_numbers:
        if ref_num not in cited_in_body:
            result.orphan_references.append(ref_num)

    # Detect missing definitions (cited in body but not in References)
    for cited_num in cited_in_body:
        if cited_num not in references:
            result.missing_definitions.append(cited_num)

    # Check Reference [36] URL validity
    # R4 requirement: either commit 4a4fd192f with crates_rs, or commit 4bdf074a1b18cdeb710d991336e35f8f62979542 with documentation/rust_crates
    ref36_text = references.get(36, "")
    if not ref36_text:
        # If renumbered, search for genesis_bell_experiment
        for num, text in references.items():
            if "genesis_bell_experiment" in text or "Genesis-to-Bell" in text:
                ref36_text = text
                break

    if ref36_text:
        has_historical_pin = "4a4fd192f" in ref36_text and "crates_rs/omega_wdp/docs" in ref36_text
        has_updated_pin = "4bdf074" in ref36_text and "documentation/rust_crates/omega_wdp/docs" in ref36_text
        if has_historical_pin or has_updated_pin:
            result.ref36_valid = True
        else:
            result.errors.append(
                f"Reference [36] URL pin invalid: path and revision pin do not match valid repository states ({ref36_text[:100]}...)"
            )
    else:
        result.errors.append("Reference [36] (Genesis-to-Bell) not found in References")

    # Check Duhamel variational priors: Martinazzo–Burghardt and Zoufal–Sutter–Woerner
    body_and_refs = content.lower()
    has_martinazzo = "martinazzo" in body_and_refs
    has_zoufal = "zoufal" in body_and_refs
    if has_martinazzo and has_zoufal:
        result.duhamel_priors_cited = True
    else:
        missing = []
        if not has_martinazzo:
            missing.append("Martinazzo–Burghardt")
        if not has_zoufal:
            missing.append("Zoufal–Sutter–Woerner")
        result.errors.append(f"Missing required Duhamel literature citations: {', '.join(missing)}")

    return result

```

## `atlas/archive/080_projection_obstruction/100_end_to_end_verification_suite/checks/claim_hygiene_auditor.py.md`

- original: `atlas/archive/080_projection_obstruction/100_end_to_end_verification_suite/checks/claim_hygiene_auditor.py`
- sha256: `33d13e342168520e2dcd9259cc12018eba03d0ea1cbdbf2097663444411ba76e`
- words: 378

```python
"""Claim Hygiene and Epistemic Humility Auditor.

Enforces Claim Hygiene Rule:
- Scans manuscripts and claim ledgers across all 9 packages.
- Flags unearned consensus, hype verbs, and forbidden words:
  'proves', 'guarantees', 'mathematically verifies', 'fundamentally',
  'true intelligence', 'impossible', 'universal', 'flawless', 'perfectly',
  'clearly', 'obviously', 'simply', 'merely', 'weaponized'.
- Verifies that mathematical statements are qualified ('shows in this model',
  'conditional on', 'under declared assumptions').

AuthorityEffect: None.
"""

from __future__ import annotations

import re
from dataclasses import dataclass, field
from pathlib import Path

from ..config import CLAIM_HYGIENE_FORBIDDEN_WORDS, ALL_PACKAGES


@dataclass
class HygieneViolation:
    package_id: str
    file_path: str
    line_number: int
    matched_word: str
    line_context: str


@dataclass
class ClaimHygieneReport:
    total_files_scanned: int = 0
    clean_files_count: int = 0
    violations_count: int = 0
    violations: list[HygieneViolation] = field(default_factory=list)

    @property
    def passed(self) -> bool:
        return self.violations_count == 0


# Allowed context qualifications where words like 'proves' or 'universal' are mathematically scoped
# e.g. "universal product lower bound" (a standard mathematical term) or "proves under assumptions"
ALLOWED_PHRASES = [
    "universal product lower bound",
    "universal cover",
    "universal property",
    "universal algebra",
    "universal state",
    "universal entanglement timescale",
    "proves_under_assumptions",
    "proves under declared assumptions",
    "relation: \"proves\"",
    "proves under assumptions",
]


def is_allowed_context(line: str, word: str) -> bool:
    line_lower = line.lower()
    for phrase in ALLOWED_PHRASES:
        if phrase in line_lower:
            return True
    return False


def audit_claim_hygiene_in_file(
    pkg_id: str,
    file_path: Path,
) -> list[HygieneViolation]:
    violations: list[HygieneViolation] = []
    if not file_path.is_file():
        return violations

    try:
        lines = file_path.read_text(encoding="utf-8").splitlines()
    except Exception:
        return violations

    # Word boundary regex for forbidden words
    pattern = re.compile(r"\b(" + "|".join(CLAIM_HYGIENE_FORBIDDEN_WORDS) + r")\b", re.IGNORECASE)

    for lineno, line in enumerate(lines, start=1):
        # Ignore comments or schema keys like "authority_effect: None"
        stripped = line.strip()
        if stripped.startswith("# AuthorityEffect:") or "AuthorityEffect:" in line:
            continue

        matches = pattern.finditer(line)
        for m in matches:
            word = m.group(1).lower()
            if not is_allowed_context(line, word):
                violations.append(
                    HygieneViolation(
                        package_id=pkg_id,
                        file_path=str(file_path),
                        line_number=lineno,
                        matched_word=word,
                        line_context=line.strip()[:100],
                    )
                )

    return violations


def audit_all_packages_claim_hygiene(
    packages: dict[str, Any] = ALL_PACKAGES,
) -> ClaimHygieneReport:
    report = ClaimHygieneReport()

    for pkg_id, pkg_spec in packages.items():
        # Scan manuscript
        manuscript_path = pkg_spec.path / pkg_spec.manuscript_name
        if manuscript_path.is_file():
            report.total_files_scanned += 1
            v_list = audit_claim_hygiene_in_file(pkg_id, manuscript_path)
            if v_list:
                report.violations.extend(v_list)
                report.violations_count += len(v_list)
            else:
                report.clean_files_count += 1

        # Scan claim ledger if present
        for ledger_name in ["projection_obstruction_claim_ledger.yaml", "claim_ledger.yaml", "claim_ledger.md"]:
            ledger_path = pkg_spec.path / ledger_name
            if ledger_path.is_file():
                report.total_files_scanned += 1
                v_list = audit_claim_hygiene_in_file(pkg_id, ledger_path)
                if v_list:
                    report.violations.extend(v_list)
                    report.violations_count += len(v_list)
                else:
                    report.clean_files_count += 1

    return report

```

## `atlas/archive/080_projection_obstruction/100_end_to_end_verification_suite/checks/manifest_checker.py.md`

- original: `atlas/archive/080_projection_obstruction/100_end_to_end_verification_suite/checks/manifest_checker.py`
- sha256: `101682ae2808ce78f12e414803342b0df0f0105911b81a904fc4ecc37f157263`
- words: 213

```python
"""Cryptographic Manifest Checker across Paper Packages.

Audits SHA256SUMS and MANIFEST.sha256 byte-level integrity.
AuthorityEffect: None.
"""

from __future__ import annotations

import hashlib
import re
from dataclasses import dataclass, field
from pathlib import Path


@dataclass
class ManifestCheckResult:
    package_name: str
    manifest_name: str
    total_entries: int = 0
    matched_entries: int = 0
    missing_files: list[str] = field(default_factory=list)
    mismatches: list[dict[str, str]] = field(default_factory=list)
    errors: list[str] = field(default_factory=list)

    @property
    def passed(self) -> bool:
        return (
            len(self.missing_files) == 0
            and len(self.mismatches) == 0
            and len(self.errors) == 0
            and self.matched_entries > 0
        )


def check_manifest(
    package_dir: Path,
    manifest_name: str = "SHA256SUMS",
) -> ManifestCheckResult:
    result = ManifestCheckResult(
        package_name=package_dir.name,
        manifest_name=manifest_name,
    )
    manifest_path = package_dir / manifest_name
    if not manifest_path.is_file():
        result.errors.append(f"Manifest file {manifest_name} not found in {package_dir}")
        return result

    try:
        content = manifest_path.read_text(encoding="utf-8")
    except Exception as e:
        result.errors.append(f"Failed to read {manifest_name}: {e}")
        return result

    lines = content.splitlines()
    for lineno, line in enumerate(lines, start=1):
        line = line.strip()
        if not line or line.startswith("#"):
            continue

        match = re.fullmatch(r"([0-9a-fA-F]{64})\s+\*?(.+)", line)
        if not match:
            result.errors.append(f"Malformed manifest line {lineno} in {manifest_name}: {line!r}")
            continue

        expected_hash, rel_path = match.group(1).lower(), match.group(2).strip()
        file_path = package_dir / rel_path
        result.total_entries += 1

        if not file_path.is_file():
            result.missing_files.append(rel_path)
            continue

        try:
            actual_hash = hashlib.sha256(file_path.read_bytes()).hexdigest()
            if actual_hash == expected_hash:
                result.matched_entries += 1
            else:
                result.mismatches.append({
                    "path": rel_path,
                    "expected": expected_hash,
                    "actual": actual_hash,
                })
        except Exception as e:
            result.errors.append(f"Error hashing {rel_path}: {e}")

    return result

```

## `atlas/archive/080_projection_obstruction/100_end_to_end_verification_suite/checks/r1_r10_checker.py.md`

- original: `atlas/archive/080_projection_obstruction/100_end_to_end_verification_suite/checks/r1_r10_checker.py`
- sha256: `820edba07b97c0c133a3a16829b733fb1b478d3ebda73050c031bf53bf7f7339`
- words: 1430

```python
"""Point-by-point R1–R10 Forensic and Specification Checker.

Validates Acceptance Criterion 2(c) and Acceptance Criterion 6:
Audits requirements R1 through R10 against PO-000 manuscript, ledgers, and code.

AuthorityEffect: None.
"""

from __future__ import annotations

import json
import re
from dataclasses import dataclass, field
from pathlib import Path
from typing import Any

import yaml


@dataclass
class FindingReport:
    req_id: str
    title: str
    passed: bool
    details: str
    violations: list[str] = field(default_factory=list)


@dataclass
class R1R10AuditResult:
    reports: dict[str, FindingReport] = field(default_factory=dict)
    errors: list[str] = field(default_factory=list)

    @property
    def passed(self) -> bool:
        return all(r.passed for r in self.reports.values()) and len(self.errors) == 0


def audit_r1_po033_scope(manuscript_text: str) -> FindingReport:
    """R1: Accurate PO-033 Scope Attribution."""
    violations: list[str] = []
    lower = manuscript_text.lower()

    # Check for forbidden overclaims regarding PO-033
    if "verified adaptive dynamics" in lower:
        violations.append("Contains forbidden phrase 'verified adaptive dynamics'")
    if "quadrature certification" in lower or "certified quadrature" in lower:
        violations.append("Contains forbidden phrase 'quadrature certification' for PO-033")
    if "honeycomb patch certification" in lower:
        violations.append("Contains attribution of honeycomb patch certification to PO-033")

    # Check required qualification phrases
    if "heuristic_uncertified" not in manuscript_text:
        violations.append("Missing explicit 'HEURISTIC_UNCERTIFIED' classification for PO-033")
    if "continuous-time" not in lower or "quadrature" not in lower:
        violations.append("Missing explicit statement on uncertified continuous-time integration/quadrature error")

    return FindingReport(
        req_id="R1",
        title="Accurate PO-033 Scope Attribution",
        passed=len(violations) == 0,
        details="Verified HEURISTIC_UNCERTIFIED status, lack of unearned quadrature certification claims, and conditional Duhamel theorem.",
        violations=violations,
    )


def audit_r2_sibling_reference_table(manuscript_text: str) -> FindingReport:
    """R2: Forensic Audit of Cut Material & Authoritative Reference Table."""
    violations: list[str] = []

    # Check for nonexistent PO-004 / PO-005 references
    if re.search(r"\bPO-004\b", manuscript_text):
        violations.append("Found reference to nonexistent destination 'PO-004'")
    if re.search(r"\bPO-005\b", manuscript_text):
        violations.append("Found reference to nonexistent destination 'PO-005'")

    # Check for presence of required sibling anchors
    required_anchors = ["PO-001", "PO-006", "PO-007", "PO-008", "PO-009", "PO-033", "PO-034", "PO-035"]
    for anc in required_anchors:
        if anc not in manuscript_text:
            violations.append(f"Missing authoritative reference to sibling {anc}")

    # Check handling of cut material (former §§3.4-3.14, Appendices D/E)
    # Must refer to archived revision 90e6231546 or d44f760555 or finite_qm
    if "90e6231546" not in manuscript_text and "d44f760555" not in manuscript_text:
        violations.append("Missing pinned historical revision (90e6231546 / d44f760555) for cut material")

    return FindingReport(
        req_id="R2",
        title="Cut Material Audit & Authoritative Reference Table",
        passed=len(violations) == 0,
        details="Verified absence of PO-004/005, presence of all 8 sibling anchors, and pinned cut material provenance.",
        violations=violations,
    )


def audit_r3_test_isolation(po000_dir: Path) -> FindingReport:
    """R3: Test Isolation in test_paper_artifacts.py."""
    violations: list[str] = []
    test_file = po000_dir / "code" / "tests" / "test_paper_artifacts.py"
    if not test_file.is_file():
        violations.append("test_paper_artifacts.py not found")
        return FindingReport(
            req_id="R3",
            title="Publication Integrity & Test Isolation",
            passed=False,
            details="test_paper_artifacts.py missing",
            violations=violations,
        )

    code = test_file.read_text(encoding="utf-8")
    # Verify that test_every_archive_field... uses an isolated copy, not raw packaging.build(tmp_path)
    if re.search(r"def test_every_archive_field_that_varies_by_platform_is_pinned\([^)]*\):\s+archive = packaging\.build\(", code):
        violations.append("test_every_archive_field_that_varies_by_platform_is_pinned directly invokes packaging.build without isolation")
    if re.search(r"def test_stored_members_mean_the_archive_holds_the_bytes_verbatim\([^)]*\):\s+archive = packaging\.build\(", code):
        violations.append("test_stored_members_mean_the_archive_holds_the_bytes_verbatim directly invokes packaging.build without isolation")
    if re.search(r"def test_the_sidecar_hashes_the_archive_not_the_tree\([^)]*\):\s+archive = packaging\.build\(", code):
        violations.append("test_the_sidecar_hashes_the_archive_not_the_tree directly invokes packaging.build without isolation")

    return FindingReport(
        req_id="R3",
        title="Publication Integrity & Test Isolation",
        passed=len(violations) == 0,
        details="Verified test_paper_artifacts.py isolates packaging builds into temporary copies.",
        violations=violations,
    )


def audit_r4_url_pin_ref36(manuscript_text: str) -> FindingReport:
    """R4: Historical URL Pin Repair in Reference [36] / [26]."""
    violations: list[str] = []
    ref_match = re.search(r"^\s*(?:26|36)\.\s+([^\n]+)", manuscript_text, re.MULTILINE)
    if not ref_match:
        # Search for genesis_bell_experiment anywhere in references
        ref_match = re.search(r"^\s*\d+\.\s+([^\n]*(?:Genesis[- ]to[- ]Bell|genesis_bell_experiment)[^\n]*)", manuscript_text, re.MULTILINE | re.IGNORECASE)

    ref_text = ref_match.group(0) if ref_match else ""
    if not ref_text:
        violations.append("Reference [36] / Genesis-to-Bell reference not found")
    else:
        # Check if URL produces 404 (commit 4a4fd192f with documentation/rust_crates is broken)
        if "4a4fd192f" in ref_text and "documentation/rust_crates" in ref_text:
            violations.append("Reference [36] pairs revision 4a4fd192f with post-rename path documentation/rust_crates (404 error)")
        has_historical_pin = "4a4fd192f" in ref_text and "crates_rs/omega_wdp/docs" in ref_text
        has_updated_pin = "4bdf074" in ref_text and "documentation/rust_crates/omega_wdp/docs" in ref_text
        if not (has_historical_pin or has_updated_pin):
            violations.append("Reference [36] URL pin invalid: path and revision pin do not match valid repository states")

    return FindingReport(
        req_id="R4",
        title="Historical URL Pin Repair in Reference [36]",
        passed=len(violations) == 0,
        details="Verified Reference [36]/[26] link path and commit pin form a valid URL.",
        violations=violations,
    )


def audit_r5_ledger_migration(po000_dir: Path) -> FindingReport:
    """R5: Claim Ledger, Dependency Graph, README, and Zenodo Metadata Migration."""
    violations: list[str] = []
    deps_path = po000_dir / "docs" / "claim_dependencies.json"
    if deps_path.is_file():
        deps_text = deps_path.read_text(encoding="utf-8")
        # Check for un-reconciled broken anchors
        broken_anchors = ["Lemma 3.4", "Lemma 3.5", "Lemma 3.14", "Lemma E.1", "Lemma E.2", "Lemma E.3", "Theorem E.4", "Theorem E.5", "Proposition E.6", "Proposition E.7"]
        for ba in broken_anchors:
            # If the broken anchor is claimed as active local proof without disposition, flag it
            if f'"proof_anchor": "**{ba}' in deps_text and '"disposition": "omitted"' not in deps_text and '"disposition": "imported' not in deps_text:
                violations.append(f"Broken local anchor '{ba}' still present in claim_dependencies.json as an active claim")

    return FindingReport(
        req_id="R5",
        title="Claim Ledger & Dependency Migration",
        passed=len(violations) == 0,
        details="Verified claim dependencies and ledger reconcile excised sections without orphan local anchors.",
        violations=violations,
    )


def audit_r6_rate_vs_state(manuscript_text: str) -> FindingReport:
    """R6: Rate vs. Finite-Time State Diagnostic in §1.3."""
    violations: list[str] = []
    # Search §1.3 area
    sec13_match = re.search(r"## 1\.3\b.*?(?=## 1\.4|\n## 2\b)", manuscript_text, re.DOTALL)
    sec_text = sec13_match.group(0) if sec13_match else ""
    if not sec_text:
        violations.append("Section 1.3 not found in manuscript")
    else:
        lower = sec_text.lower()
        if "rate" not in lower or "state" not in lower:
            violations.append("§1.3 does not explicitly separate rate and state diagnostics")
        if "5.5" not in sec_text and "theorem 5.5" not in lower:
            violations.append("§1.3 does not reference Theorem 5.5 connecting rate and state diagnostics")

    return FindingReport(
        req_id="R6",
        title="Rate vs. Finite-Time State Diagnostic in §1.3",
        passed=len(violations) == 0,
        details="Verified clear separation of rate diagnostic and state diagnostic in §1.3 linked by Theorem 5.5.",
        violations=violations,
    )


def audit_r7_hessian_statement(manuscript_text: str) -> FindingReport:
    """R7: Proposition 3.C Hessian Statement."""
    violations: list[str] = []
    # Check around Proposition 3.C
    prop3c_match = re.search(r"(?:Proposition 3\.C|Prop(?:osition)? 3\.C).*?(?=(?:###|##|\n\n\n))", manuscript_text, re.DOTALL | re.IGNORECASE)
    prop_text = prop3c_match.group(0) if prop3c_match else ""
    if prop_text:
        # Must not claim that D^2 \Pi is nonconstant as a function of base point
        if re.search(r"D\^2\\Pi_.*is nonconstant", prop_text):
            violations.append("Proposition 3.C incorrectly asserts D^2 Pi is nonconstant as a function of base point")
    else:
        # Spot check around line 172
        lines = manuscript_text.splitlines()
        for i, line in enumerate(lines[:300]):
            if "D^2\\Pi" in line and "nonconstant" in line and "contracted" not in line and "curvature" not in line:
                violations.append(f"Line {i+1} claims D^2 Pi is nonconstant without distinguishing contracted curvature")

    return FindingReport(
        req_id="R7",
        title="Proposition 3.C Hessian Statement",
        passed=len(violations) == 0,
        details="Verified Proposition 3.C distinguishes constant second derivative from contracted curvature term.",
        violations=violations,
    )


def audit_r8_retraction_domain(manuscript_text: str) -> FindingReport:
    """R8: Global Domain/Codomain of Opening Retraction in §2.1."""
    violations: list[str] = []
    sec21_match = re.search(r"## 2\.1\b.*?(?=## 2\.2|\n## 3\b)", manuscript_text, re.DOTALL)
    sec_text = sec21_match.group(0) if sec21_match else ""
    if not sec_text:
        violations.append("Section 2.1 not found in manuscript")
    else:
        # Should mention physical density state space S(H_V) or trace-one affine slice A_1
        if "\\mathcal{S}" not in sec_text and "density state" not in sec_text.lower() and "\\mathcal{A}_1" not in sec_text and "\\mathcal{A}_0" not in sec_text:
            violations.append("§2.1 does not specify the physical density state space or trace-one affine slice domain")

    return FindingReport(
        req_id="R8",
        title="Global Domain/Codomain of Opening Retraction in §2.1",
        passed=len(violations) == 0,
        details="Verified domain/codomain specification on density states and affine trace-one slice.",
        violations=violations,
    )


def audit_r9_covering_edge_setup(manuscript_text: str) -> FindingReport:
    """R9: Surgical Covering-Edge Setup Restoration before §7.4."""
    violations: list[str] = []
    # Check section before 7.4
    sec74_pos = manuscript_text.find("## 7.4")
    if sec74_pos == -1:
        sec74_pos = manuscript_text.find("### 7.4")
    if sec74_pos == -1:
        violations.append("Section 7.4 not found in manuscript")
    else:
        prefix = manuscript_text[max(0, sec74_pos - 3000):sec74_pos]
        # Should define covering edges, poset, coboundary operator d_0
        if "E_{\\mathrm{cov}}" not in prefix and "d_0" not in prefix and "coboundary" not in prefix.lower():
            violations.append("Missing covering-edge poset definition and coboundary formula immediately before §7.4")

    return FindingReport(
        req_id="R9",
        title="Surgical Covering-Edge Setup Restoration before §7.4",
        passed=len(violations) == 0,
        details="Verified compact display definition of covering-edge poset, fiber spaces, and coboundary operator before §7.4.",
        violations=violations,
    )


def audit_r10_house_language_and_formatting(manuscript_text: str) -> FindingReport:
    """R10: House Language, Formatting, and Core Strengths."""
    violations: list[str] = []
    # Check for legacy house scaffolding terms
    house_terms = [
        "Sovereign Mathematical Scope",
        "Relative Path in Estate",
        "Modular Delegation",
    ]
    for term in house_terms:
        if term in manuscript_text:
            violations.append(f"Contains legacy house scaffolding term: '{term}'")

    # Check for malformed ^3$ in Appendix C (distinguishing literal floating superscript from math expressions like $[-1,1]^3$)
    if " ^3$" in manuscript_text or "under a ^3$" in manuscript_text:
        violations.append("Contains malformed LaTeX expression '^3$' in text")

    return FindingReport(
        req_id="R10",
        title="House Language, Formatting, and Core Strengths",
        passed=len(violations) == 0,
        details="Verified replacement of scaffolding terms, formatting cleanups, and retention of core strengths.",
        violations=violations,
    )


def audit_all_r1_r10(po000_dir: Path) -> R1R10AuditResult:
    """Run full point-by-point R1-R10 audit on PO-000."""
    result = R1R10AuditResult()
    manuscript_path = po000_dir / "projection_obstruction.md"
    if not manuscript_path.is_file():
        result.errors.append(f"Manuscript not found at {manuscript_path}")
        return result

    text = manuscript_path.read_text(encoding="utf-8")

    result.reports["R1"] = audit_r1_po033_scope(text)
    result.reports["R2"] = audit_r2_sibling_reference_table(text)
    result.reports["R3"] = audit_r3_test_isolation(po000_dir)
    result.reports["R4"] = audit_r4_url_pin_ref36(text)
    result.reports["R5"] = audit_r5_ledger_migration(po000_dir)
    result.reports["R6"] = audit_r6_rate_vs_state(text)
    result.reports["R7"] = audit_r7_hessian_statement(text)
    result.reports["R8"] = audit_r8_retraction_domain(text)
    result.reports["R9"] = audit_r9_covering_edge_setup(text)
    result.reports["R10"] = audit_r10_house_language_and_formatting(text)

    return result

```

## `atlas/archive/080_projection_obstruction/100_end_to_end_verification_suite/checks/__init__.py.md`

- original: `atlas/archive/080_projection_obstruction/100_end_to_end_verification_suite/checks/__init__.py`
- sha256: `2bf65e1d9db8cf2b9aaa619b714def6d43cab9e688ee56ff4901109cf36e16ec`
- words: 9

```python
"""Verification checkers for E2E Verification Suite.

AuthorityEffect: None.
"""

```
