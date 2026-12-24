"""Exact finite Hamilton-Jacobi dynamic programming, countermodels, and witnesses.

Implements the finite-cost comparison and recurrence constructions for
`atlas/papers/006_quantum_mechanics_and_gravity/010_theory_of_finite_quantum_mechanics/docs/dynamics`:
1. `HJ-01`: U0 comparison `(D, Z)` and signed-residual vs. zero-verdict collision.
2. `HJ-02`: Finite layered DAG least-action recurrence `best_append` with exact
   rational/integer arithmetic, path witnesses, and unreachable-node exclusion.
3. `HJ-03` / `HJ-04`: 1D free-particle endpoint action `S(t, x) = m(x - x_0)^2/(2t)`
   satisfying `S_t + S_x^2 / (2m) = 0` and exact discrete Bellman excess identity.
4. `HJ-06`: Dropped-extension-test coarse report countermodel and crossing-branch
   non-differentiability witness.
"""

from __future__ import annotations

from dataclasses import dataclass
from fractions import Fraction
from typing import Callable, Generic, Hashable, Iterable, Mapping, Sequence, TypeVar

X = TypeVar("X", bound=Hashable)
R = TypeVar("R")
V = TypeVar("V")
Cost = int | Fraction


def _require_not_bool_number(value: object, name: str) -> int | Fraction:
    if isinstance(value, bool) or not isinstance(value, (int, Fraction)):
        raise TypeError(f"{name} must be int or Fraction, got {type(value).__name__}")
    return value


def _to_fraction(value: int | Fraction, name: str) -> Fraction:
    checked = _require_not_bool_number(value, name)
    return Fraction(checked)


@dataclass(frozen=True)
class U0Comparison(Generic[X, R]):
    """Comparison pair `(D, Z)` with diagonal reflexivity `Z(D(x, x))`."""

    difference: Callable[[X, X], R]
    is_zero: Callable[[R], bool]

    def is_null(self, x: X, y: X) -> bool:
        return bool(self.is_zero(self.difference(x, y)))

    def is_apart(self, x: X, y: X) -> bool:
        return not self.is_null(x, y)

    def all_null(self, base: X, alternatives: Iterable[X]) -> bool:
        return all(self.is_null(base, alt) for alt in alternatives)


def null(comparison: U0Comparison[X, R], x: X, y: X) -> bool:
    return comparison.is_null(x, y)


def apart(comparison: U0Comparison[X, R], x: X, y: X) -> bool:
    return comparison.is_apart(x, y)


def all_null(
    comparison: U0Comparison[X, R],
    base: X,
    alternatives: Iterable[X],
) -> bool:
    return comparison.all_null(base, alternatives)


@dataclass(frozen=True)
class SignedCollisionWitness:
    """Two shifts sharing the same zero verdict while having opposite residuals."""

    base: int
    target_pos: int
    target_neg: int
    residual_pos: int
    residual_neg: int
    verdict_pos: bool
    verdict_neg: bool


def zero_verdict_signed_collision() -> SignedCollisionWitness:
    """Witness `0 -> 1` and `0 -> -1` sharing `Z(D(0, y)) == False`."""

    comp: U0Comparison[int, int] = U0Comparison(
        difference=lambda x, y: y - x,
        is_zero=lambda r: r == 0,
    )
    r_pos = comp.difference(0, 1)
    r_neg = comp.difference(0, -1)
    v_pos = comp.is_null(0, 1)
    v_neg = comp.is_null(0, -1)
    if v_pos != v_neg or r_pos != -r_neg or r_pos == 0:
        raise ValueError("Signed collision invariant failed.")
    return SignedCollisionWitness(
        base=0,
        target_pos=1,
        target_neg=-1,
        residual_pos=r_pos,
        residual_neg=r_neg,
        verdict_pos=v_pos,
        verdict_neg=v_neg,
    )


@dataclass(frozen=True)
class LayeredEdge:
    """Directed edge from layer `layer` to `layer + 1` with additive cost."""

    layer: int
    source: str
    target: str
    cost: Fraction

    def __post_init__(self) -> None:
        if isinstance(self.layer, bool) or not isinstance(self.layer, int) or self.layer < 0:
            raise ValueError(f"layer must be a non-negative int, got {self.layer!r}")
        object.__setattr__(self, "cost", _to_fraction(self.cost, "cost"))


@dataclass(frozen=True)
class LayeredComparisonSystem:
    """Finite time-layered comparison graph with start state at layer 0."""

    num_layers: int
    start_state: str
    edges: tuple[LayeredEdge, ...]

    def __post_init__(self) -> None:
        if isinstance(self.num_layers, bool) or not isinstance(self.num_layers, int):
            raise TypeError("num_layers must be an int")
        if self.num_layers < 0:
            raise ValueError("num_layers must be non-negative")
        for edge in self.edges:
            if edge.layer >= self.num_layers:
                raise ValueError(
                    f"Edge layer {edge.layer} must be < num_layers ({self.num_layers})"
                )

    def edges_from_layer(self, layer: int) -> tuple[LayeredEdge, ...]:
        return tuple(e for e in self.edges if e.layer == layer)


@dataclass(frozen=True)
class LayeredHJResult:
    """Attained optimal-action table, predecessor reports, and minimizing path witnesses."""

    values: dict[tuple[int, str], Fraction]
    predecessors: dict[tuple[int, str], str | None]
    paths: dict[tuple[int, str], tuple[str, ...]]
    unreachable_queried: tuple[tuple[int, str], ...]

    def value_at(self, layer: int, state: str) -> Fraction:
        key = (layer, state)
        if key not in self.values:
            raise KeyError(
                f"Endpoint {key} is unreachable and remains outside the value domain."
            )
        return self.values[key]


def solve_layered_hj(
    system: LayeredComparisonSystem,
    query_endpoints: Sequence[tuple[int, str]] = (),
) -> LayeredHJResult:
    """Compute `S_{k+1}(y) = min_{x -> y} (S_k(x) + K_k(x, y))` over reachable nodes."""

    values: dict[tuple[int, str], Fraction] = {(0, system.start_state): Fraction(0)}
    predecessors: dict[tuple[int, str], str | None] = {(0, system.start_state): None}
    paths: dict[tuple[int, str], tuple[str, ...]] = {
        (0, system.start_state): (system.start_state,)
    }

    for k in range(system.num_layers):
        candidates_by_target: dict[str, list[tuple[Fraction, str]]] = {}
        for edge in system.edges_from_layer(k):
            prev_key = (k, edge.source)
            if prev_key not in values:
                continue
            cand_cost = values[prev_key] + edge.cost
            candidates_by_target.setdefault(edge.target, []).append(
                (cand_cost, edge.source)
            )
        for target, cands in candidates_by_target.items():
            best_cost, best_pred = min(cands, key=lambda item: (item[0], item[1]))
            next_key = (k + 1, target)
            values[next_key] = best_cost
            predecessors[next_key] = best_pred
            paths[next_key] = paths[(k, best_pred)] + (target,)

    unreachable = tuple(ep for ep in query_endpoints if ep not in values)
    return LayeredHJResult(
        values=values,
        predecessors=predecessors,
        paths=paths,
        unreachable_queried=unreachable,
    )


@dataclass(frozen=True)
class CoarseReportCountermodel:
    """`HJ-06` witness: dropping extension legality underpredicts exact least action."""

    coarse_predicted_cost: Fraction
    exact_least_cost: Fraction
    legal_full_paths: tuple[tuple[str, ...], ...]
    refined_values: Mapping[tuple[int, str], Fraction]


def coarse_report_countermodel() -> CoarseReportCountermodel:
    """Construct the two-prefix dropped-extension countermodel (`HJ-06`).

    Layer 0 -> Layer 1:
      - `start -> p_dead` (cost 0, coarse report `x`, cannot extend to `y`)
      - `start -> p_live` (cost 1, coarse report `x`, extends `p_live -> y` with cost 0)
    Coarse recurrence merges `p_dead` and `p_live` into report `x` with cost `min(0, 1) = 0`,
    and seeing edge `x -> y` of cost 0 predicts total cost 0. Every legal full path
    costs 1, which the refined report distinguishing `(p_dead, p_live)` recovers.
    """

    refined_system = LayeredComparisonSystem(
        num_layers=2,
        start_state="start",
        edges=(
            LayeredEdge(0, "start", "x_dead", Fraction(0)),
            LayeredEdge(0, "start", "x_live", Fraction(1)),
            LayeredEdge(1, "x_live", "y", Fraction(0)),
        ),
    )
    refined = solve_layered_hj(refined_system, query_endpoints=((2, "y"), (2, "x_dead_to_y")))

    coarse_layer_1_cost = min(Fraction(0), Fraction(1))
    coarse_predicted = coarse_layer_1_cost + Fraction(0)
    exact_cost = refined.value_at(2, "y")

    return CoarseReportCountermodel(
        coarse_predicted_cost=coarse_predicted,
        exact_least_cost=exact_cost,
        legal_full_paths=(refined.paths[(2, "y")],),
        refined_values=refined.values,
    )


@dataclass(frozen=True)
class FreeParticleEndpoint:
    """Exact 1D free-particle endpoint action `S(t, x) = m (x - x_0)^2 / (2 t)`."""

    mass: Fraction
    x0: Fraction
    t: Fraction
    x: Fraction
    action: Fraction
    grad_x: Fraction
    partial_t: Fraction
    hamiltonian: Fraction
    hj_pde_residual: Fraction

    def discrete_bellman_candidate(self, h: int | Fraction, v: int | Fraction) -> Fraction:
        """Return `S(t - h, x - h v) + h * (m v^2 / 2)` for `0 < h < t`."""

        h_q = _to_fraction(h, "h")
        v_q = _to_fraction(v, "v")
        if h_q <= 0 or h_q >= self.t:
            raise ValueError(f"Step size h={h_q} must satisfy 0 < h < t={self.t}")
        prev_t = self.t - h_q
        prev_x = self.x - h_q * v_q
        prev_action = self.mass * (prev_x - self.x0) ** 2 / (2 * prev_t)
        edge_cost = h_q * (self.mass * v_q ** 2 / 2)
        return prev_action + edge_cost

    def discrete_bellman_excess(self, h: int | Fraction, v: int | Fraction) -> Fraction:
        """Return exact difference `S(t - h, x - h v) + h L(v) - S(t, x)`."""

        return self.discrete_bellman_candidate(h, v) - self.action

    def expected_discrete_excess(self, h: int | Fraction, v: int | Fraction) -> Fraction:
        """Exact closed form `m h t (v - v^*)^2 / (2 (t - h))` with `v^* = S_x / m`."""

        h_q = _to_fraction(h, "h")
        v_q = _to_fraction(v, "v")
        if h_q <= 0 or h_q >= self.t:
            raise ValueError(f"Step size h={h_q} must satisfy 0 < h < t={self.t}")
        v_star = self.grad_x / self.mass
        return self.mass * h_q * self.t * (v_q - v_star) ** 2 / (2 * (self.t - h_q))

    def one_step_taylor_remainder(self, h: int | Fraction, v: int | Fraction) -> Fraction:
        """Exact difference `S(t - h, x - h v) - [S(t, x) - h (S_t + S_x v)]`."""

        h_q = _to_fraction(h, "h")
        v_q = _to_fraction(v, "v")
        if h_q <= 0 or h_q >= self.t:
            raise ValueError(f"Step size h={h_q} must satisfy 0 < h < t={self.t}")
        prev_t = self.t - h_q
        prev_x = self.x - h_q * v_q
        prev_action = self.mass * (prev_x - self.x0) ** 2 / (2 * prev_t)
        linearized = self.action - h_q * (self.partial_t + self.grad_x * v_q)
        return prev_action - linearized


def free_particle_endpoint(
    mass: int | Fraction,
    x0: int | Fraction,
    t: int | Fraction,
    x: int | Fraction,
) -> FreeParticleEndpoint:
    """Evaluate exact 1D free-particle endpoint quantities over `Fraction`."""

    m_q = _to_fraction(mass, "mass")
    x0_q = _to_fraction(x0, "x0")
    t_q = _to_fraction(t, "t")
    x_q = _to_fraction(x, "x")
    if m_q <= 0:
        raise ValueError(f"mass must be > 0, got {m_q}")
    if t_q <= 0:
        raise ValueError(f"t must be > 0, got {t_q}")

    dx = x_q - x0_q
    action = m_q * dx ** 2 / (2 * t_q)
    grad_x = m_q * dx / t_q
    partial_t = -m_q * dx ** 2 / (2 * t_q ** 2)
    hamiltonian = grad_x ** 2 / (2 * m_q)
    residual = partial_t + hamiltonian
    return FreeParticleEndpoint(
        mass=m_q,
        x0=x0_q,
        t=t_q,
        x=x_q,
        action=action,
        grad_x=grad_x,
        partial_t=partial_t,
        hamiltonian=hamiltonian,
        hj_pde_residual=residual,
    )


@dataclass(frozen=True)
class CrossingBranchesWitness:
    """Two smooth free-particle branches crossing with equal action and distinct momenta."""

    t: Fraction
    x: Fraction
    branch1_action: Fraction
    branch2_action: Fraction
    branch1_slope: Fraction
    branch2_slope: Fraction
    left_envelope_slope: Fraction
    right_envelope_slope: Fraction


def crossing_branches_witness() -> CrossingBranchesWitness:
    """Witness two branches from `x0 = -1` and `x0 = 1` crossing at `(t=1, x=0)`.

    With `m = 1`, `t = 1`:
      - `S_1(1, x) = (x + 1)^2 / 2` has `S_1(1, 0) = 1/2`, `S_{1,x}(1, 0) = +1`.
      - `S_2(1, x) = (x - 1)^2 / 2` has `S_2(1, 0) = 1/2`, `S_{2,x}(1, 0) = -1`.
    For `x < 0`, `min(S_1, S_2) = S_1` (slope `+1` at `0^-`);
    for `x > 0`, `min(S_1, S_2) = S_2` (slope `-1` at `0^+`), so the pointwise
    minimum is not differentiable at `(1, 0)`.
    """

    b1 = free_particle_endpoint(mass=1, x0=-1, t=1, x=0)
    b2 = free_particle_endpoint(mass=1, x0=1, t=1, x=0)
    return CrossingBranchesWitness(
        t=Fraction(1),
        x=Fraction(0),
        branch1_action=b1.action,
        branch2_action=b2.action,
        branch1_slope=b1.grad_x,
        branch2_slope=b2.grad_x,
        left_envelope_slope=b1.grad_x,
        right_envelope_slope=b2.grad_x,
    )
