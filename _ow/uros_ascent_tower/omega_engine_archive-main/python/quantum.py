"""QM density-matrix and channel validation for the hot path.

Reuses the verified omega_linear_algebra density/channel math but reports
validity as data (QuantumReport) rather than raising, and NEVER silently
renormalizes -- an invalid packet stays invalid (renormalization is an explicit
operator decision, not a side effect).
"""

from __future__ import annotations

from typing import List, Optional

import numpy as np

from omega_mvp.models import QuantumReport


def validate_density(rho, tol: float = 1e-9) -> QuantumReport:
    """Check Hermitian, trace = 1, PSD. Report violations; do not modify rho."""
    rho = np.asarray(rho, dtype=complex)
    violations: List[str] = []
    if rho.ndim != 2 or rho.shape[0] != rho.shape[1]:
        return QuantumReport(density_matrix_valid=False, violations=["not_square"])

    herm_defect = float(np.linalg.norm(rho - rho.conj().T))
    if herm_defect > tol:
        violations.append(f"non_hermitian(defect={herm_defect:.2e})")

    tr = complex(np.trace(rho))
    if abs(tr - 1.0) > tol:
        violations.append(f"trace_not_one(trace={tr.real:.4f})")

    eig = np.linalg.eigvalsh((rho + rho.conj().T) / 2)
    min_eig = float(eig.min())
    if min_eig < -tol:
        violations.append(f"negative_eigenvalue(min={min_eig:.2e})")

    valid = not violations
    purity = float(np.trace(rho @ rho).real)
    return QuantumReport(
        density_matrix_valid=valid,
        violations=violations,
        metrics={
            "trace": tr.real,
            "min_eigenvalue": min_eig,
            "hermitian_defect": herm_defect,
            "purity": purity,
        },
    )


def validate_channel(
    kraus: List, dim: Optional[int] = None, tol: float = 1e-9
) -> QuantumReport:
    """Check CPTP: sum_i K_i^dag K_i = I. Report completeness defect."""
    ops = [np.asarray(k, dtype=complex) for k in kraus]
    violations: List[str] = []
    if not ops:
        return QuantumReport(channel_valid=False, violations=["no_kraus_operators"])
    d = dim or ops[0].shape[0]
    for i, k in enumerate(ops):
        if k.shape != (d, d):
            violations.append(f"kraus_{i}_shape{k.shape}!=({d},{d})")
    if violations:
        return QuantumReport(channel_valid=False, violations=violations)

    acc = np.zeros((d, d), dtype=complex)
    for k in ops:
        acc += k.conj().T @ k
    defect = float(np.linalg.norm(acc - np.eye(d)))
    if defect > tol:
        violations.append(f"not_trace_preserving(defect={defect:.2e})")

    valid = not violations
    return QuantumReport(
        channel_valid=valid,
        violations=violations,
        metrics={"completeness_defect": defect, "num_kraus": len(ops), "dim": d},
    )
