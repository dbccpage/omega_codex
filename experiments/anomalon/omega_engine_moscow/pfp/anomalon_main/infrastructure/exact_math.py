"""PFP exact solver: a thin adapter over the native exact owners.

AuthorityEffect: None.

Every number this module returns comes from the Rust host:
``functional_evaluate`` (omega_functional) for Phi1, Gamma2 and the primal
residual, and ``math_rational_matrix`` (omega_linear_algebra) for the
nilpotency product and the repair potential. Python only checks shapes and
maps native failures to typed refusals. There is no Python fallback: a missing
host is ``HOST_VERIFIER_UNAVAILABLE``.
"""

from __future__ import annotations

from fractions import Fraction
from typing import Any, Tuple

from ..domain.exact.errors import ExactError
from ..domain.homology.cochain import BoundaryMatrix, Cochain
from ..domain.ports.pfp_ports import PfpSolverPort
from ..domain.shared_kernel.result import DomainError, RefusalCode, Result

_NATIVE_FAILURES = (ExactError, RuntimeError, ValueError)


def _unavailable(exc: Exception) -> Result[Any, DomainError]:
    return Result.err(DomainError(RefusalCode.HOST_VERIFIER_UNAVAILABLE, str(exc)))


class ExactRationalSolver(PfpSolverPort):
    """Exact rational solver for discrete simplicial complexes, owned in Rust."""

    @staticmethod
    def _functional() -> Any:
        from .adapters.exact_rust_adapter import RustExactEngineAdapter

        return RustExactEngineAdapter()

    def verify_nilpotency(
        self, d0: BoundaryMatrix, d1: BoundaryMatrix
    ) -> Result[bool, DomainError]:
        """Refuse unless the native product ``d1 @ d0`` is exactly zero."""
        if d1.cols != d0.rows:
            return Result.err(
                DomainError(
                    RefusalCode.NILPOTENCY_BROKEN,
                    f"Dimension mismatch for nilpotency: d1 cols ({d1.cols}) != d0 rows ({d0.rows})",
                )
            )
        if d1.rows == 0 or d0.cols == 0:
            return Result.ok(True)
        try:
            product = self._functional().multiply(d1.data, d0.data)
        except _NATIVE_FAILURES as exc:
            return _unavailable(exc)
        for r_idx, row in enumerate(product):
            for c_idx, value in enumerate(row):
                if value != 0:
                    return Result.err(
                        DomainError(
                            RefusalCode.NILPOTENCY_BROKEN,
                            f"Nonzero nilpotency product (d1 @ d0)[{r_idx}, {c_idx}] = {value}",
                        )
                    )
        return Result.ok(True)

    def compute_gamma2(self, d1: BoundaryMatrix, omega: Cochain) -> Result[Fraction, DomainError]:
        if len(omega.values) != d1.cols:
            return Result.err(
                DomainError(
                    RefusalCode.MAP_UNDEFINED,
                    f"Cochain length {len(omega.values)} != d1 cols {d1.cols}",
                )
            )
        try:
            receipt = self._functional().evaluate(
                [[Fraction(0)] for _ in omega.values],
                d1.data or [[Fraction(0)] * len(omega.values)],
                omega.values,
            )
            return Result.ok(receipt.gamma2)
        except _NATIVE_FAILURES as exc:
            return _unavailable(exc)

    def compute_phi1(
        self, d0: BoundaryMatrix, omega: Cochain
    ) -> Result[Tuple[Fraction, Tuple[Fraction, ...]], DomainError]:
        """Obtain the quotient minimum and its repair potential from Rust."""
        if len(omega.values) != d0.rows:
            return Result.err(
                DomainError(RefusalCode.MAP_UNDEFINED, "cochain length differs from d0 rows")
            )
        try:
            native = self._functional()
            receipt = native.evaluate(d0.data, [[Fraction(0)] * d0.rows], omega.values)
            repaired = tuple(
                w - r for w, r in zip(omega.values, receipt.primal_residual, strict=True)
            )
            if d0.cols:
                alpha = native.solve(d0.data, repaired)
            else:
                alpha = () if all(value == 0 for value in repaired) else None
        except _NATIVE_FAILURES as exc:
            return _unavailable(exc)
        if alpha is None:
            return Result.err(
                DomainError(
                    RefusalCode.POLICY_VIOLATION, "native repair has no reconstructing potential"
                )
            )
        return Result.ok((receipt.phi1, alpha))


__all__ = ["ExactRationalSolver"]
