"""Quantum presheaf and Cech cohomology over a finite causal set.

AuthorityEffect: None.
"""

from __future__ import annotations

from dataclasses import dataclass

from gr_l1.domain.presheaf.causal_set import CausalEvent, CausalSet
from gr_l1.domain.presheaf.density_matrix import (
    DensityMatrix,
    schatten1_distance,
    try_partial_trace,
)
from gr_l1.domain.result import DomainError, Err, Ok, Result


@dataclass(frozen=True, slots=True)
class QuantumPresheaf:
    """Immutable tuple-backed presheaf Q: Caus(C)^op -> Hilb."""

    causal_set: CausalSet
    dimensions: tuple[tuple[int, int], ...] = ()
    states: tuple[tuple[int, DensityMatrix], ...] = ()

    def __eq__(self, other: object) -> bool:
        if type(self) is not type(other) or not isinstance(other, QuantumPresheaf):
            return False
        return (self.causal_set, self.dimensions, self.states) == (
            other.causal_set,
            other.dimensions,
            other.states,
        )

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
        self, event: CausalEvent, state: DensityMatrix
    ) -> QuantumPresheaf:
        """Return a new QuantumPresheaf with state assigned at event."""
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
        self, event: CausalEvent, state: DensityMatrix
    ) -> Result[QuantumPresheaf, DomainError]:
        """Validate that state is a physical density matrix before assigning at event."""
        try:
            psd_ok = state.is_positive_semidefinite()
            tr_val = state.trace()
        except (ArithmeticError, ValueError, RuntimeError) as exc:
            return Err(
                DomainError(
                    "INVALID_DENSITY_MATRIX",
                    f"State validation failed at event {event.label}: {exc}",
                ),
                refusal=True,
            )
        if not psd_ok:
            return Err(
                DomainError(
                    "INVALID_DENSITY_MATRIX",
                    f"State at event {event.label} must be finite, Hermitian, and PSD",
                ),
                refusal=True,
            )
        if not (tr_val == tr_val and abs(tr_val - 1.0) <= 1e-9):
            return Err(
                DomainError(
                    "UNNORMALIZED_STATE",
                    f"State at event {event.label} must have trace 1",
                ),
                refusal=True,
            )
        return Ok(self.assign_state(event, state))

    def get_state(self, event: CausalEvent) -> DensityMatrix | None:
        """Return local density matrix at event, or None if unassigned."""
        return dict(self.states).get(event.label)

    def restriction(
        self, x: CausalEvent, y: CausalEvent
    ) -> Result[DensityMatrix, DomainError]:
        """Restrict state from x to y (with y <= x) via partial trace."""
        if not self.causal_set.precedes(y, x):
            return Err(
                DomainError(
                    "ORDER_VIOLATION",
                    f"Event {y.label} does not precede {x.label}",
                ),
                refusal=True,
            )
        rho_x = self.get_state(x)
        if rho_x is None:
            return Err(
                DomainError("MISSING_STATE", f"No state assigned at event {x.label}"),
                refusal=True,
            )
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

    def is_consistent(self, tolerance: float = 1e-6) -> tuple[bool, list[str]]:
        """Verify sheaf restriction compatibility across all ordered pairs y <= x."""
        tears: list[str] = []
        for x in self.causal_set.events:
            if self.get_state(x) is None:
                continue
            for y in self.causal_set.events:
                if y.label == x.label or not self.causal_set.precedes(y, x):
                    continue
                rho_y = self.get_state(y)
                if rho_y is None:
                    continue
                res = self.restriction(x, y)
                if isinstance(res, Err):
                    tears.append(f"Refusal at ({x.label},{y.label}): {res.error.code}")
                    continue
                dist = schatten1_distance(res.value, rho_y)
                if dist > tolerance:
                    tears.append(
                        f"Sheaf tear at ({x.label},{y.label}): "
                        f"schatten1 trace distance = {dist:.6f}"
                    )
        return len(tears) == 0, tears


@dataclass(frozen=True, slots=True)
class CechCohomology:
    """Cech H^1 obstruction diagnostics over causal covering edges."""

    quantum_presheaf: QuantumPresheaf

    def __eq__(self, other: object) -> bool:
        if type(self) is not type(other) or not isinstance(other, CechCohomology):
            return False
        return self.quantum_presheaf == other.quantum_presheaf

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

    def try_coboundary_norm(self) -> Result[float, DomainError]:
        """Return sum of Schatten-1 trace distances across covering edges, or Err on refusal."""
        total = 0.0
        for a, b in self._edges():
            rho_a = self.quantum_presheaf.get_state(a)
            rho_b = self.quantum_presheaf.get_state(b)
            if rho_a is None or rho_b is None:
                continue
            res = self.quantum_presheaf.restriction(b, a)
            if isinstance(res, Err):
                return res
            if res.value.dim != rho_a.dim:
                return Err(
                    DomainError(
                        "INCOMPATIBLE_DIMENSION",
                        f"Restricted dimension {res.value.dim} != assigned {rho_a.dim}",
                    ),
                    refusal=True,
                )
            total += schatten1_distance(res.value, rho_a)
        return Ok(float(total))

    def try_h1_obstruction(self) -> Result[float, DomainError]:
        """Return normalized obstruction in [0, 1], propagating restriction refusals."""
        norm_res = self.try_coboundary_norm()
        if isinstance(norm_res, Err):
            return norm_res
        edges = self._edges()
        if not edges:
            return Ok(0.0)
        return Ok(min(1.0, norm_res.value / float(len(edges))))

    def try_is_classical(self, threshold: float = 0.05) -> Result[bool, DomainError]:
        """Check whether normalized obstruction is strictly below threshold."""
        h1_res = self.try_h1_obstruction()
        if isinstance(h1_res, Err):
            return h1_res
        return Ok(h1_res.value < threshold)

    def try_decoherence_parameter(self) -> Result[float, DomainError]:
        """Return 1 - h1_obstruction, propagating any restriction refusal."""
        h1_res = self.try_h1_obstruction()
        if isinstance(h1_res, Err):
            return h1_res
        return Ok(1.0 - h1_res.value)

    def coboundary_norm(self) -> float:
        """Return sum of Schatten-1 trace distances across assigned covering edges."""
        res = self.try_coboundary_norm()
        if isinstance(res, Err):
            raise ValueError(f"{res.error.code}: {res.error.message}")
        return res.value

    def h1_obstruction(self) -> float:
        """Return normalized obstruction in [0, 1] using trace-distance ceiling 1.0 per edge."""
        res = self.try_h1_obstruction()
        if isinstance(res, Err):
            raise ValueError(f"{res.error.code}: {res.error.message}")
        return res.value

    def is_classical(self, threshold: float = 0.05) -> bool:
        res = self.try_is_classical(threshold=threshold)
        if isinstance(res, Err):
            raise ValueError(f"{res.error.code}: {res.error.message}")
        return res.value

    def decoherence_parameter(self) -> float:
        res = self.try_decoherence_parameter()
        if isinstance(res, Err):
            raise ValueError(f"{res.error.code}: {res.error.message}")
        return res.value


__all__ = ["CechCohomology", "QuantumPresheaf"]
