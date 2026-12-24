"""Density matrix diagnostics snapshot with strict L1 invariants.

Faithful port of ``crates/omega_engines/src/quantum/density_diagnostics.rs``.

Tracks observables (purity, von Neumann entropy in bits, spectrum, coherence)
and validates internal consistency. ``validate()`` raises on violation;
``try_validate()`` returns the violation (or ``None`` on success).
"""

from __future__ import annotations

import math
from dataclasses import dataclass, field
from typing import List, Optional, Tuple


class DensityDiagnosticViolation(Exception):
    pass


class ZeroDimensionV(DensityDiagnosticViolation):
    pass


class EigenvaluesLengthMismatch(DensityDiagnosticViolation):
    pass


class DiagonalProbsLengthMismatch(DensityDiagnosticViolation):
    pass


class NonFinite(DensityDiagnosticViolation):
    pass


class NegativeProbability(DensityDiagnosticViolation):
    pass


class TraceMismatch(DensityDiagnosticViolation):
    pass


class NonPSD(DensityDiagnosticViolation):
    pass


class EntropyMismatch(DensityDiagnosticViolation):
    pass


class CoherenceViolation(DensityDiagnosticViolation):
    pass


class PurityMismatch(DensityDiagnosticViolation):
    pass


@dataclass
class DensityDiagnostics:
    dim: int
    total_trace: float
    purity: float
    entropy_bits: float
    l1_coherence: float
    diagonal_probs: List[Tuple[str, float]] = field(default_factory=list)
    eigenvalues: List[float] = field(default_factory=list)

    def try_validate(self) -> Optional[DensityDiagnosticViolation]:
        if self.dim == 0:
            return ZeroDimensionV()
        if len(self.eigenvalues) != self.dim:
            return EigenvaluesLengthMismatch()
        if len(self.diagonal_probs) != self.dim:
            return DiagonalProbsLengthMismatch()

        if not all(math.isfinite(x) for x in self.eigenvalues):
            return NonFinite()
        if not all(math.isfinite(p) for _, p in self.diagonal_probs):
            return NonFinite()
        if not all(p >= -1e-10 for _, p in self.diagonal_probs):
            return NegativeProbability()

        if not (
            math.isfinite(self.total_trace)
            and math.isfinite(self.purity)
            and math.isfinite(self.entropy_bits)
            and math.isfinite(self.l1_coherence)
        ):
            return NonFinite()

        sum_ev = sum(self.eigenvalues)
        if abs(sum_ev - self.total_trace) > 1e-10:
            return TraceMismatch()

        min_ev = min(self.eigenvalues)
        if min_ev < -1e-10:
            return NonPSD()

        sum_diag = sum(p for _, p in self.diagonal_probs)
        if abs(sum_diag - self.total_trace) > 1e-10:
            return TraceMismatch()

        entropy = sum(
            -lamb * math.log2(lamb) for lamb in self.eigenvalues if lamb > 0.0
        )
        if abs(entropy - self.entropy_bits) > 1e-8:
            return EntropyMismatch()

        if self.l1_coherence < -1e-10 or self.l1_coherence > (self.dim - 1.0) + 1e-10:
            return CoherenceViolation()

        if (
            self.entropy_bits < -1e-12
            or self.entropy_bits > math.log2(self.dim) + 1e-12
        ):
            return EntropyMismatch()

        purity_min = 1.0 / self.dim
        if self.purity < purity_min - 1e-10 or self.purity > 1.0 + 1e-10:
            return PurityMismatch()

        spectral_purity = sum(lamb * lamb for lamb in self.eigenvalues)
        if abs(spectral_purity - self.purity) > 1e-8:
            return PurityMismatch()

        return None

    def validate(self) -> None:
        violation = self.try_validate()
        if violation is not None:
            raise violation
