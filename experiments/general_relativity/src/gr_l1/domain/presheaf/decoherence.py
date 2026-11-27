"""Sorkin decoherence functional and Born-rule diagonal restriction.

AuthorityEffect: None.
"""

from __future__ import annotations

import cmath
import math
from collections.abc import Sequence
from dataclasses import dataclass

import numpy as np

from gr_l1.domain.presheaf.causal_set import CausalEvent
from gr_l1.domain.presheaf.density_matrix import DensityMatrix
from gr_l1.domain.presheaf.quantum_presheaf import QuantumPresheaf
from gr_l1.domain.result import DomainError, Err, Ok, Result


def _density_state_error(state: DensityMatrix, label: str) -> DomainError | None:
    if not state.is_positive_semidefinite():
        return DomainError(
            "INVALID_DENSITY_MATRIX",
            f"{label} must be finite, Hermitian, and positive semidefinite",
        )
    if abs(state.trace() - 1.0) > 1e-9:
        return DomainError("UNNORMALIZED_STATE", f"{label} trace must equal 1")
    return None


def _finite_result(value: complex) -> Result[complex, DomainError]:
    if not (math.isfinite(value.real) and math.isfinite(value.imag)):
        return Err(
            DomainError("NON_FINITE_RESULT", "Decoherence calculation produced a nonfinite value"),
            refusal=True,
        )
    return Ok(value)


@dataclass(frozen=True, slots=True)
class DecoherenceFunctional:
    """Bilinear Sorkin decoherence functional D(alpha, beta) coupled to initial_state."""

    quantum_presheaf: QuantumPresheaf
    initial_state: DensityMatrix

    def __eq__(self, other: object) -> bool:
        if type(self) is not type(other) or not isinstance(other, DecoherenceFunctional):
            return False
        return (self.quantum_presheaf, self.initial_state) == (
            other.quantum_presheaf,
            other.initial_state,
        )

    def _amplitude_value(self, chain: Sequence[CausalEvent]) -> complex:
        if len(chain) < 2:
            return complex(1.0, 0.0)
        amplitude = complex(1.0, 0.0)
        cs = self.quantum_presheaf.causal_set
        for k in range(len(chain) - 1):
            a, b = chain[k], chain[k + 1]
            if not cs.precedes(a, b):
                return complex(0.0, 0.0)
            rho_a = self.quantum_presheaf.get_state(a)
            rho_b = self.quantum_presheaf.get_state(b)
            if rho_a is not None and rho_b is not None:
                d = min(rho_a.dim, rho_b.dim)
                overlap = complex(0.0, 0.0)
                for i in range(d):
                    for j in range(d):
                        overlap += rho_a.entry(i, j) * rho_b.entry(j, i)
                phase = (
                    cmath.exp(1j * (b.coords[0] - a.coords[0]))
                    if a.coords and b.coords
                    else complex(1.0, 0.0)
                )
                amplitude *= overlap * phase
            else:
                amplitude *= complex(1.0 / math.sqrt(2.0), 0.0)
        return amplitude

    def _compute_amplitude(
        self, chain: Sequence[CausalEvent]
    ) -> Result[complex, DomainError]:
        for event in chain:
            state = self.quantum_presheaf.get_state(event)
            if state is not None:
                err = _density_state_error(state, f"local state at event {event.label}")
                if err is not None:
                    return Err(err, refusal=True)
        try:
            return _finite_result(self._amplitude_value(chain))
        except (ValueError, OverflowError) as exc:
            return Err(DomainError("NON_FINITE_RESULT", str(exc)), refusal=True)

    def amplitude(self, chain: Sequence[CausalEvent]) -> complex:
        """Compute T(chain), raising ValueError on invalid local states or nonfinite output."""
        result = self._compute_amplitude(chain)
        if isinstance(result, Err):
            raise ValueError(result.error.message)
        return result.value

    def _validate_initial_state(self) -> DomainError | None:
        return _density_state_error(self.initial_state, "initial_state")

    def evaluate(
        self,
        chain_a: Sequence[CausalEvent],
        chain_b: Sequence[CausalEvent],
    ) -> Result[complex, DomainError]:
        """Evaluate basis-invariant D(alpha, beta) = T(alpha)* * Tr(rho^2) * T(beta)."""
        err = self._validate_initial_state()
        if err is not None:
            return Err(err, refusal=True)
        t_a = self._compute_amplitude(chain_a)
        if isinstance(t_a, Err):
            return t_a
        t_b = self._compute_amplitude(chain_b)
        if isinstance(t_b, Err):
            return t_b
        state_weight = self.initial_state.purity()
        return _finite_result(t_a.value.conjugate() * state_weight * t_b.value)

    def evaluate_operators(
        self,
        c_a: np.ndarray,
        c_b: np.ndarray,
    ) -> Result[complex, DomainError]:
        """Evaluate exact bilinear Sorkin functional Tr(C_a rho C_b^dagger)."""
        err = self._validate_initial_state()
        if err is not None:
            return Err(err, refusal=True)
        op_a = np.asarray(c_a, dtype=complex)
        op_b = np.asarray(c_b, dtype=complex)
        d = self.initial_state.dim
        if op_a.shape != (d, d) or op_b.shape != (d, d):
            return Err(
                DomainError(
                    "SHAPE_MISMATCH",
                    f"Operators must have shape ({d}, {d}), got {op_a.shape} and {op_b.shape}",
                ),
                refusal=True,
            )
        if not (
            np.all(np.isfinite(op_a.real))
            and np.all(np.isfinite(op_a.imag))
            and np.all(np.isfinite(op_b.real))
            and np.all(np.isfinite(op_b.imag))
        ):
            return Err(
                DomainError("NON_FINITE_INPUT", "Class operators must have finite entries"),
                refusal=True,
            )
        rho = self.initial_state.to_array()
        with np.errstate(over="ignore", invalid="ignore"):
            return _finite_result(complex(np.trace(op_a @ rho @ op_b.conj().T)))

    def born_probability(self, chain: Sequence[CausalEvent]) -> float:
        """Diagonal Born weight |T(chain)|^2 * Tr(rho_init^2)."""
        result = self.evaluate(chain, chain)
        if isinstance(result, Err):
            raise ValueError(result.error.message)
        return float(result.value.real)

    def interference(
        self, chain_a: Sequence[CausalEvent], chain_b: Sequence[CausalEvent]
    ) -> float:
        """Return Re(D(alpha, beta)) after validating initial_state."""
        res = self.evaluate(chain_a, chain_b)
        if isinstance(res, Err):
            raise ValueError(res.error.message)
        return float(res.value.real)

    def sorkin_third_order(
        self,
        chain_a: Sequence[CausalEvent],
        chain_b: Sequence[CausalEvent],
        chain_c: Sequence[CausalEvent],
    ) -> float:
        """Evaluate Sorkin third-order interference I_3(A, B, C)."""
        err = self._validate_initial_state()
        if err is not None:
            raise ValueError(err.message)
        weight = self.initial_state.purity()
        t_a = self.amplitude(chain_a)
        t_b = self.amplitude(chain_b)
        t_c = self.amplitude(chain_c)

        p_a = (abs(t_a) ** 2) * weight
        p_b = (abs(t_b) ** 2) * weight
        p_c = (abs(t_c) ** 2) * weight
        p_ab = (abs(t_a + t_b) ** 2) * weight
        p_ac = (abs(t_a + t_c) ** 2) * weight
        p_bc = (abs(t_b + t_c) ** 2) * weight
        p_abc = (abs(t_a + t_b + t_c) ** 2) * weight
        return float(p_abc - p_ab - p_ac - p_bc + p_a + p_b + p_c)


__all__ = ["DecoherenceFunctional"]
