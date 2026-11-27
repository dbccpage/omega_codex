"""Exact float-free QuantumPresheaf and Cech cohomology over a finite causal set.

AuthorityEffect: None.
"""

from __future__ import annotations

from dataclasses import dataclass
from fractions import Fraction

from gr_l1.domain.presheaf.basic_matrix import coerce_exact_fraction
from gr_l1.domain.presheaf.causal_set import CausalEvent, CausalSet
from gr_l1.domain.presheaf.density import (
    DensityMatrix,
    DensityMatrixCandidate,
    try_partial_trace,
    try_schatten1_distance,
)
from gr_l1.domain.result import DomainError, Err, Ok, Result

StateCarrier = DensityMatrix | DensityMatrixCandidate


def _ensure_validated_state(
    state: StateCarrier, label: str
) -> Result[DensityMatrix, DomainError]:
    if isinstance(state, DensityMatrix):
        return Ok(state)
    if isinstance(state, DensityMatrixCandidate):
        return state.validate()
    return Err(
        DomainError("INVALID_DENSITY_MATRIX", f"Unsupported state carrier at {label}"),
        refusal=True,
    )


@dataclass(frozen=True, slots=True)
class QuantumPresheaf:
    """Immutable tuple-backed presheaf Q: Caus(C)^op -> Hilb over exact Q(i) states."""

    causal_set: CausalSet
    dimensions: tuple[tuple[int, int], ...] = ()
    states: tuple[tuple[int, StateCarrier], ...] = ()

    def __eq__(self, other: object) -> bool:
        if type(self) is not type(other) or not isinstance(other, QuantumPresheaf):
            return False
        return (self.causal_set, self.dimensions, self.states) == (
            other.causal_set,
            other.dimensions,
            other.states,
        )

    def __hash__(self) -> int:
        return hash((QuantumPresheaf, self.causal_set, self.dimensions, self.states))

    def _past_size(self, event: CausalEvent) -> int:
        count = 1
        for ev in self.causal_set.events:
            if ev.label != event.label and self.causal_set.precedes(ev, event):
                count += 1
        return count

    def local_dimension(self, event: CausalEvent) -> int:
        """Return declared local Hilbert-space dimension or bounded power-of-two default."""
        dim_map = dict(self.dimensions)
        if event.label in dim_map:
            return dim_map[event.label]
        past = self._past_size(event)
        return 1 << min(max(1, past), 3)

    def assign_state(
        self, event: CausalEvent, state: StateCarrier
    ) -> QuantumPresheaf:
        """Return a new QuantumPresheaf with state assigned at event."""
        if not isinstance(state, (DensityMatrix, DensityMatrixCandidate)):
            raise TypeError("state must be DensityMatrix or DensityMatrixCandidate")
        dims = dict(self.dimensions)
        states = dict(self.states)
        dims[event.label] = state.dim
        states[event.label] = state
        return QuantumPresheaf(
            causal_set=self.causal_set,
            dimensions=tuple(sorted(dims.items())),
            states=tuple(sorted(states.items())),
        )

    def try_assign_state(
        self, event: CausalEvent, state: StateCarrier
    ) -> Result[QuantumPresheaf, DomainError]:
        """Validate state as an exact physical DensityMatrix before assigning at event."""
        val_res = _ensure_validated_state(state, f"event {event.label}")
        if isinstance(val_res, Err):
            return val_res
        return Ok(self.assign_state(event, val_res.value))

    def get_state(self, event: CausalEvent) -> StateCarrier | None:
        """Return local state carrier at event, or None if unassigned."""
        return dict(self.states).get(event.label)

    def restriction(
        self, x: CausalEvent, y: CausalEvent
    ) -> Result[DensityMatrix, DomainError]:
        """Restrict state from x to y (with y <= x) via exact partial trace."""
        if not self.causal_set.precedes(y, x):
            return Err(
                DomainError(
                    "ORDER_VIOLATION",
                    f"Event {y.label} does not precede {x.label}",
                ),
                refusal=True,
            )
        raw_x = self.get_state(x)
        if raw_x is None:
            return Err(
                DomainError("MISSING_STATE", f"No state assigned at event {x.label}"),
                refusal=True,
            )
        rho_x_res = _ensure_validated_state(raw_x, f"event {x.label}")
        if isinstance(rho_x_res, Err):
            return rho_x_res
        rho_x = rho_x_res.value
        d_y = self.local_dimension(y)
        if d_y == rho_x.dim:
            return Ok(rho_x)
        if d_y > rho_x.dim or rho_x.dim % d_y != 0:
            return Err(
                DomainError(
                    "INCOMPATIBLE_DIMENSION",
                    f"d_y={d_y} does not divide d_x={rho_x.dim}",
                ),
                refusal=True,
            )
        return try_partial_trace(rho_x, keep_dim=d_y)

    def _pair_tear(
        self, x: CausalEvent, y: CausalEvent, tol: Fraction
    ) -> str | None:
        raw_y = self.get_state(y)
        if raw_y is None:
            return None
        val_y = _ensure_validated_state(raw_y, f"event {y.label}")
        if isinstance(val_y, Err):
            return f"Refusal at ({x.label},{y.label}): {val_y.error.code}"
        res = self.restriction(x, y)
        if isinstance(res, Err):
            return f"Refusal at ({x.label},{y.label}): {res.error.code}"
        dist_res = try_schatten1_distance(res.value, val_y.value)
        if isinstance(dist_res, Err):
            return f"Refusal at ({x.label},{y.label}): {dist_res.error.code}"
        if dist_res.value > tol:
            return (
                f"Sheaf tear at ({x.label},{y.label}): "
                f"schatten1 trace distance = {dist_res.value}"
            )
        return None

    def is_consistent(
        self, tolerance: int | Fraction = Fraction(0, 1)
    ) -> tuple[bool, list[str]]:
        """Check exact rational restriction compatibility across ordered pairs y <= x."""
        tol_res = coerce_exact_fraction(tolerance)
        if isinstance(tol_res, Err):
            if tol_res.error.code == "FLOAT_FORBIDDEN":
                raise TypeError(f"{tol_res.error.code}: {tol_res.error.message}")
            raise ValueError(f"{tol_res.error.code}: {tol_res.error.message}")
        tol = tol_res.value
        tears: list[str] = []
        for x in self.causal_set.events:
            if self.get_state(x) is None:
                continue
            for y in self.causal_set.events:
                if y.label == x.label or not self.causal_set.precedes(y, x):
                    continue
                tear = self._pair_tear(x, y, tol)
                if tear is not None:
                    tears.append(tear)
        return len(tears) == 0, tears


@dataclass(frozen=True, slots=True)
class CechCohomology:
    """Exact rational Cech coboundary obstruction diagnostics over covering edges."""

    quantum_presheaf: QuantumPresheaf

    def __eq__(self, other: object) -> bool:
        if type(self) is not type(other) or not isinstance(other, CechCohomology):
            return False
        return self.quantum_presheaf == other.quantum_presheaf

    def __hash__(self) -> int:
        return hash((CechCohomology, self.quantum_presheaf))

    def _edges(self) -> list[tuple[CausalEvent, CausalEvent]]:
        cs = self.quantum_presheaf.causal_set
        edges: list[tuple[CausalEvent, CausalEvent]] = []
        for a in cs.events:
            for b in cs.events:
                if a.label == b.label or not cs.precedes(a, b):
                    continue
                is_cover = not any(
                    z.label not in (a.label, b.label)
                    and cs.precedes(a, z)
                    and cs.precedes(z, b)
                    for z in cs.events
                )
                if is_cover:
                    edges.append((a, b))
        return edges

    def try_coboundary_norm(self) -> Result[Fraction, DomainError]:
        """Return exact rational sum of Schatten-1 trace distances across covering edges."""
        total = Fraction(0, 1)
        for a, b in self._edges():
            raw_a = self.quantum_presheaf.get_state(a)
            raw_b = self.quantum_presheaf.get_state(b)
            if raw_a is None or raw_b is None:
                continue
            val_a = _ensure_validated_state(raw_a, f"event {a.label}")
            if isinstance(val_a, Err):
                return val_a
            res = self.quantum_presheaf.restriction(b, a)
            if isinstance(res, Err):
                return res
            if res.value.dim != val_a.value.dim:
                return Err(
                    DomainError(
                        "INCOMPATIBLE_DIMENSION",
                        f"Restricted dimension {res.value.dim} != assigned {val_a.value.dim}",
                    ),
                    refusal=True,
                )
            dist_res = try_schatten1_distance(res.value, val_a.value)
            if isinstance(dist_res, Err):
                return dist_res
            total += dist_res.value
        return Ok(total)

    def try_h1_obstruction(self) -> Result[Fraction, DomainError]:
        """Return exact rational normalized obstruction in [0, 1] intersect Q."""
        norm_res = self.try_coboundary_norm()
        if isinstance(norm_res, Err):
            return norm_res
        edges = self._edges()
        if not edges:
            return Ok(Fraction(0, 1))
        return Ok(min(Fraction(1, 1), norm_res.value / Fraction(len(edges), 1)))

    def try_is_classical(
        self, threshold: int | Fraction = Fraction(1, 20)
    ) -> Result[bool, DomainError]:
        """Check whether exact normalized obstruction is strictly below threshold."""
        thr_res = coerce_exact_fraction(threshold)
        if isinstance(thr_res, Err):
            return thr_res
        h1_res = self.try_h1_obstruction()
        if isinstance(h1_res, Err):
            return h1_res
        return Ok(h1_res.value < thr_res.value)

    def try_decoherence_parameter(self) -> Result[Fraction, DomainError]:
        """Return exact 1 - h1_obstruction in [0, 1] intersect Q."""
        h1_res = self.try_h1_obstruction()
        if isinstance(h1_res, Err):
            return h1_res
        return Ok(Fraction(1, 1) - h1_res.value)

    def coboundary_norm(self) -> Fraction:
        res = self.try_coboundary_norm()
        if isinstance(res, Err):
            raise ValueError(f"{res.error.code}: {res.error.message}")
        return res.value

    def h1_obstruction(self) -> Fraction:
        res = self.try_h1_obstruction()
        if isinstance(res, Err):
            raise ValueError(f"{res.error.code}: {res.error.message}")
        return res.value

    def is_classical(self, threshold: int | Fraction = Fraction(1, 20)) -> bool:
        res = self.try_is_classical(threshold=threshold)
        if isinstance(res, Err):
            if res.error.code == "FLOAT_FORBIDDEN":
                raise TypeError(f"{res.error.code}: {res.error.message}")
            raise ValueError(f"{res.error.code}: {res.error.message}")
        return res.value

    def decoherence_parameter(self) -> Fraction:
        res = self.try_decoherence_parameter()
        if isinstance(res, Err):
            raise ValueError(f"{res.error.code}: {res.error.message}")
        return res.value


__all__ = ["CechCohomology", "QuantumPresheaf"]
