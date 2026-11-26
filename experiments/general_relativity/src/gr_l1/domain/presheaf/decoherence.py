"""Sorkin decoherence functional and Born-rule diagonal restriction.

AuthorityEffect: None.
"""

from __future__ import annotations

import cmath
import math
from collections.abc import Sequence
from dataclasses import dataclass

from gr_l1.domain.presheaf.causal_set import CausalEvent
from gr_l1.domain.presheaf.density_matrix import DensityMatrix
from gr_l1.domain.presheaf.quantum_presheaf import QuantumPresheaf
from gr_l1.domain.result import DomainError, Err, Ok, Result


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

    def _compute_amplitude(self, chain: Sequence[CausalEvent]) -> complex:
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

    def amplitude(self, chain: Sequence[CausalEvent]) -> complex:
        """Compute transition amplitude T(chain)."""
        return self._compute_amplitude(chain)

    def evaluate(
        self,
        chain_a: Sequence[CausalEvent],
        chain_b: Sequence[CausalEvent],
    ) -> Result[complex, DomainError]:
        """Evaluate D(alpha, beta) = T(alpha)* * rho_init[0, 0] * T(beta)."""
        if abs(self.initial_state.trace() - 1.0) > 1e-9:
            return Err(
                DomainError("UNNORMALIZED_STATE", "initial_state trace must equal 1"),
                refusal=True,
            )
        t_a = self._compute_amplitude(chain_a)
        t_b = self._compute_amplitude(chain_b)
        rho_weight = self.initial_state.entry(0, 0)
        return Ok(t_a.conjugate() * rho_weight * t_b)

    def born_probability(self, chain: Sequence[CausalEvent]) -> float:
        """Diagonal Born weight |T(chain)|^2 * Re(rho_init[0, 0])."""
        t = self._compute_amplitude(chain)
        return float((abs(t) ** 2) * self.initial_state.entry(0, 0).real)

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
        weight = self.initial_state.entry(0, 0).real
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
