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


def _validate_density_state(rho: DensityMatrix, label: str) -> DomainError | None:
    try:
        is_psd = rho.is_positive_semidefinite()
        tr = rho.trace()
        pur = rho.purity()
    except (np.linalg.LinAlgError, ArithmeticError, ValueError) as exc:
        return DomainError(
            "INVALID_DENSITY_MATRIX",
            f"{label} failed numerical density validation: {exc}",
        )
    if not is_psd or not math.isfinite(pur):
        return DomainError(
            "INVALID_DENSITY_MATRIX",
            f"{label} must be finite, Hermitian, and positive semidefinite",
        )
    if not math.isfinite(tr) or abs(tr - 1.0) > 1e-9:
        return DomainError("UNNORMALIZED_STATE", f"{label} trace must equal 1")
    return None


def _is_finite_complex(val: complex) -> bool:
    return math.isfinite(val.real) and math.isfinite(val.imag)


def _edge_step_amplitude(
    a: CausalEvent,
    b: CausalEvent,
    rho_a: DensityMatrix | None,
    rho_b: DensityMatrix | None,
) -> Result[complex, DomainError]:
    if any(not math.isfinite(float(c)) for c in a.coords) or any(
        not math.isfinite(float(c)) for c in b.coords
    ):
        return Err(
            DomainError("NON_FINITE_INPUT", "Event coordinates must be finite"),
            refusal=True,
        )
    if rho_a is None or rho_b is None:
        return Ok(complex(1.0 / math.sqrt(2.0), 0.0))
    d = min(rho_a.dim, rho_b.dim)
    with np.errstate(over="ignore", invalid="ignore"):
        overlap = complex(
            np.trace(rho_a.to_array()[:d, :d] @ rho_b.to_array()[:d, :d])
        )
    phase = (
        cmath.exp(1j * (b.coords[0] - a.coords[0]))
        if a.coords and b.coords
        else complex(1.0, 0.0)
    )
    step = overlap * phase
    if not _is_finite_complex(step):
        return Err(
            DomainError("NON_FINITE_RESULT", "Nonfinite transition step amplitude"),
            refusal=True,
        )
    return Ok(step)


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

    def _validate_chain_states(self, chain: Sequence[CausalEvent]) -> DomainError | None:
        for ev in chain:
            rho = self.quantum_presheaf.get_state(ev)
            if rho is not None:
                err = _validate_density_state(rho, f"local state at event {ev.label}")
                if err is not None:
                    return err
        return None

    def try_amplitude(self, chain: Sequence[CausalEvent]) -> Result[complex, DomainError]:
        """Validate assigned local states along chain and return transition amplitude."""
        chain_err = self._validate_chain_states(chain)
        if chain_err is not None:
            return Err(chain_err, refusal=True)
        if len(chain) < 2:
            return Ok(complex(1.0, 0.0))
        amplitude = complex(1.0, 0.0)
        cs = self.quantum_presheaf.causal_set
        for k in range(len(chain) - 1):
            a, b = chain[k], chain[k + 1]
            if not cs.precedes(a, b):
                return Ok(complex(0.0, 0.0))
            step_res = _edge_step_amplitude(
                a, b, self.quantum_presheaf.get_state(a), self.quantum_presheaf.get_state(b)
            )
            if isinstance(step_res, Err):
                return step_res
            amplitude *= step_res.value
            if not _is_finite_complex(amplitude):
                return Err(
                    DomainError("NON_FINITE_RESULT", "Nonfinite chain transition amplitude"),
                    refusal=True,
                )
        return Ok(amplitude)

    def amplitude(self, chain: Sequence[CausalEvent]) -> complex:
        """Compute transition amplitude T(chain), raising ValueError on invalid local states."""
        res = self.try_amplitude(chain)
        if isinstance(res, Err):
            raise ValueError(f"{res.error.code}: {res.error.message}")
        return res.value

    def _validate_initial_state(self) -> DomainError | None:
        return _validate_density_state(self.initial_state, "initial_state")

    def evaluate(
        self,
        chain_a: Sequence[CausalEvent],
        chain_b: Sequence[CausalEvent],
    ) -> Result[complex, DomainError]:
        """Evaluate basis-invariant D(alpha, beta) = T(alpha)* * Tr(rho^2) * T(beta)."""
        err = self._validate_initial_state()
        if err is not None:
            return Err(err, refusal=True)
        amp_a = self.try_amplitude(chain_a)
        if isinstance(amp_a, Err):
            return amp_a
        amp_b = self.try_amplitude(chain_b)
        if isinstance(amp_b, Err):
            return amp_b
        state_weight = self.initial_state.purity()
        val = amp_a.value.conjugate() * state_weight * amp_b.value
        if not _is_finite_complex(val):
            return Err(
                DomainError("NON_FINITE_RESULT", "Decoherence evaluation produced nonfinite value"),
                refusal=True,
            )
        return Ok(val)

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
            tr_val = complex(np.trace(op_a @ rho @ op_b.conj().T))
        if not _is_finite_complex(tr_val):
            return Err(
                DomainError(
                    "NON_FINITE_RESULT",
                    "Operator decoherence trace overflowed to nonfinite value",
                ),
                refusal=True,
            )
        return Ok(tr_val)

    def try_born_probability(self, chain: Sequence[CausalEvent]) -> Result[float, DomainError]:
        """Checked diagonal Born weight |T(chain)|^2 * Tr(rho_init^2)."""
        err = self._validate_initial_state()
        if err is not None:
            return Err(err, refusal=True)
        amp_res = self.try_amplitude(chain)
        if isinstance(amp_res, Err):
            return amp_res
        prob = float((abs(amp_res.value) ** 2) * self.initial_state.purity())
        if not math.isfinite(prob):
            return Err(
                DomainError("NON_FINITE_RESULT", "Born probability is nonfinite"),
                refusal=True,
            )
        return Ok(prob)

    def born_probability(self, chain: Sequence[CausalEvent]) -> float:
        """Diagonal Born weight |T(chain)|^2 * Tr(rho_init^2)."""
        res = self.try_born_probability(chain)
        if isinstance(res, Err):
            raise ValueError(f"{res.error.code}: {res.error.message}")
        return res.value

    def interference(
        self, chain_a: Sequence[CausalEvent], chain_b: Sequence[CausalEvent]
    ) -> float:
        """Return Re(D(alpha, beta)) after validating initial_state and local states."""
        res = self.evaluate(chain_a, chain_b)
        if isinstance(res, Err):
            raise ValueError(f"{res.error.code}: {res.error.message}")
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
            raise ValueError(f"{err.code}: {err.message}")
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
