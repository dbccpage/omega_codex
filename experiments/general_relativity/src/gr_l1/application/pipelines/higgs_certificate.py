"""Higgs Pure Linear Certificate & Multi-Model Fit via exact quotient LP.

AuthorityEffect: None.
"""

from __future__ import annotations

import hashlib
import json
import os
import tempfile
from collections.abc import Sequence
from fractions import Fraction
from pathlib import Path
from typing import Any

import numpy as np

from gr_l1.domain.result import DomainError, Err, Ok, Result
from gr_l1.domain.solvers.exact_lp import (
    exact_rational_l1_quotient,
    solve_exact_l1_quotient_checked,
)

_DEFAULT_C3_D0: tuple[tuple[Fraction, ...], ...] = (
    (Fraction(-1), Fraction(1), Fraction(0)),
    (Fraction(0), Fraction(-1), Fraction(1)),
    (Fraction(1), Fraction(0), Fraction(-1)),
)
_DEFAULT_OMEGA_UNIT: tuple[Fraction, ...] = (Fraction(1), Fraction(0), Fraction(0))
_RATIONAL_PHI_GRID: tuple[Fraction, ...] = tuple(Fraction(k, 10) for k in range(1, 51))


def _r2_score(actual: np.ndarray, predicted: np.ndarray, denom: float) -> float:
    if denom <= 0.0:
        return 0.0
    return float(1.0 - np.sum((actual - predicted) ** 2) / denom)


def _to_fraction(val: object) -> Fraction:
    if isinstance(val, bool) or not isinstance(val, (int, Fraction)):
        raise ValueError(f"Expected int or Fraction, got {type(val).__name__}")
    return Fraction(val)


def try_compute_higgs_certificate_data(
    d0: Sequence[Sequence[int | Fraction]] | None = None,
    omega_unit: Sequence[int | Fraction] | None = None,
) -> Result[dict[str, Any], DomainError]:
    """Compute live exact-LP Higgs quotient ray certificate without writing files."""
    try:
        d0_q = (
            _DEFAULT_C3_D0
            if d0 is None
            else tuple(tuple(_to_fraction(cell) for cell in row) for row in d0)
        )
        unit_q = (
            _DEFAULT_OMEGA_UNIT
            if omega_unit is None
            else tuple(_to_fraction(val) for val in omega_unit)
        )
    except ValueError as exc:
        return Err(DomainError("INVALID_HIGGS_INPUT", str(exc)), refusal=True)

    unit_res = solve_exact_l1_quotient_checked(unit_q, d0_q)
    if isinstance(unit_res, Err):
        return unit_res
    exact_unit_obj = unit_res.value.primal_obj
    is_zero_ray = exact_unit_obj == 0

    energies_q: list[Fraction] = []
    for phi in _RATIONAL_PHI_GRID:
        step_res = solve_exact_l1_quotient_checked([phi * w for w in unit_q], d0_q)
        if isinstance(step_res, Err):
            return step_res
        energies_q.append(step_res.value.primal_obj)

    phi_vals = np.array([float(phi) for phi in _RATIONAL_PHI_GRID], dtype=float)
    energies_pure = np.array([float(val) for val in energies_q], dtype=float)
    denom = float(np.sum((energies_pure - np.mean(energies_pure)) ** 2))

    if is_zero_ray:
        fit_lin = np.zeros(2, dtype=float)
        fit_quad = np.zeros(3, dtype=float)
        fit_quartic = np.zeros(3, dtype=float)
        r2_lin = 0.0
        r2_quad = 0.0
        r2_quartic = 0.0
    else:
        phi_sq = phi_vals**2
        if denom > 0.0:
            fit_lin = np.polyfit(phi_vals, energies_pure, 1)
            fit_quad = np.polyfit(phi_vals, energies_pure, 2)
            fit_quartic = np.polyfit(phi_sq, energies_pure, 2)
            r2_lin = _r2_score(energies_pure, np.poly1d(fit_lin)(phi_vals), denom)
            r2_quad = _r2_score(energies_pure, np.poly1d(fit_quad)(phi_vals), denom)
            r2_quartic = _r2_score(energies_pure, np.poly1d(fit_quartic)(phi_sq), denom)
        else:
            normed = np.array([float(val / exact_unit_obj) for val in energies_q], dtype=float)
            norm_denom = float(np.sum((normed - np.mean(normed)) ** 2))
            fit_lin = np.polyfit(phi_vals, normed, 1)
            fit_quad = np.polyfit(phi_vals, normed, 2)
            fit_quartic = np.polyfit(phi_sq, normed, 2)
            r2_lin = _r2_score(normed, np.poly1d(fit_lin)(phi_vals), norm_denom)
            r2_quad = _r2_score(normed, np.poly1d(fit_quad)(phi_vals), norm_denom)
            r2_quartic = _r2_score(normed, np.poly1d(fit_quartic)(phi_sq), norm_denom)

    if is_zero_ray:
        ray_classification = "exact_coboundary_zero_ray"
        verdict = (
            "The supplied omega_unit is an exact coboundary in im(d0), so the sampled "
            "quotient energy E(phi) = Phi_D(phi * omega_unit) is identically zero across the ray "
            f"(zero variance; R2_linear = {r2_lin:.6f} by convention). Homogeneity holds trivially "
            "at zero without producing a double-well potential."
        )
    else:
        ray_classification = "nontrivial_homogeneous_ray"
        verdict = (
            "Along a fixed ray on a fixed-carrier complex with linear correction space, "
            "the sampled residual energy E(phi) obeys fixed-carrier quotient "
            f"homogeneity Phi_D(t*omega) = |t|*Phi_D(omega) (R2_linear = {r2_lin:.6f}). "
            "This V-shaped profile cannot produce a Mexican-hat double well without "
            "manual polynomial injection."
        )

    cert_data: dict[str, Any] = {
        "certificate_name": "higgs_pure_linear_certificate",
        "authority_effect": "None",
        "claim_ledger_ref": "HELL-C8",
        "claim_status": "FAILED",
        "live_quotient_evaluated": True,
        "ray_grid_basis": "exact_rational_tenths_0_1_to_5_0",
        "exact_unit_quotient": str(exact_unit_obj),
        "ray_classification": ray_classification,
        "verdict": verdict,
        "r2_scores": {
            "r2_linear": round(r2_lin, 6),
            "r2_quadratic": round(r2_quad, 6),
            "r2_quartic": round(r2_quartic, 6),
        },
        "fits": {
            "linear_coeffs": [float(c) for c in fit_lin],
            "quadratic_coeffs": [float(c) for c in fit_quad],
            "quartic_coeffs": [float(c) for c in fit_quartic],
            "scaled_by_exact_unit_quotient": (not is_zero_ray) and denom <= 0.0,
        },
    }

    cert_json = json.dumps(cert_data, indent=2, sort_keys=True)
    cert_data["sha256_fingerprint"] = hashlib.sha256(cert_json.encode("utf-8")).hexdigest()
    return Ok(cert_data)


def compute_higgs_certificate_data(
    d0: Sequence[Sequence[int | Fraction]] | None = None,
    omega_unit: Sequence[int | Fraction] | None = None,
) -> dict[str, Any]:
    """Compute live Higgs linear certificate payload or raise ValueError on refusal."""
    res = try_compute_higgs_certificate_data(d0=d0, omega_unit=omega_unit)
    if isinstance(res, Err):
        raise ValueError(res.error.message)
    return res.value


def generate_certificate(
    output_path: str | os.PathLike[str] | None = None,
    d0: Sequence[Sequence[int | Fraction]] | None = None,
    omega_unit: Sequence[int | Fraction] | None = None,
) -> dict[str, Any]:
    """Compute linear, quadratic, and quartic fits of live exact-LP L1 quotient scaling."""
    cert_data = compute_higgs_certificate_data(d0=d0, omega_unit=omega_unit)

    json_path = (
        Path(output_path)
        if output_path is not None
        else Path(tempfile.gettempdir()) / "higgs_pure_linear_certificate.json"
    )
    json_path.parent.mkdir(parents=True, exist_ok=True)
    json_path.write_text(json.dumps(cert_data, indent=2, sort_keys=True), encoding="utf-8")
    return cert_data


if __name__ == "__main__":
    generate_certificate()

__all__ = [
    "compute_higgs_certificate_data",
    "exact_rational_l1_quotient",
    "generate_certificate",
    "try_compute_higgs_certificate_data",
]
