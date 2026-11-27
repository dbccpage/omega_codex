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

from gr_l1.domain.solvers.exact_lp import exact_rational_l1_quotient

_DEFAULT_C3_D0: tuple[tuple[Fraction, ...], ...] = (
    (Fraction(-1), Fraction(1), Fraction(0)),
    (Fraction(0), Fraction(-1), Fraction(1)),
    (Fraction(1), Fraction(0), Fraction(-1)),
)
_DEFAULT_OMEGA_UNIT: tuple[Fraction, ...] = (Fraction(1), Fraction(0), Fraction(0))


def _r2_score(actual: np.ndarray, predicted: np.ndarray, denom: float) -> float:
    if denom <= 0.0:
        return 0.0
    return float(1.0 - np.sum((actual - predicted) ** 2) / denom)


def generate_certificate(
    output_path: str | os.PathLike[str] | None = None,
    d0: Sequence[Sequence[int | Fraction]] | None = None,
    omega_unit: Sequence[int | Fraction] | None = None,
) -> dict[str, Any]:
    """Compute linear, quadratic, and quartic fits of live exact-LP L1 quotient scaling."""
    d0_q = (
        _DEFAULT_C3_D0
        if d0 is None
        else tuple(tuple(Fraction(cell) for cell in row) for row in d0)
    )
    unit_q = (
        _DEFAULT_OMEGA_UNIT
        if omega_unit is None
        else tuple(Fraction(val) for val in omega_unit)
    )
    unit_objective = exact_rational_l1_quotient(unit_q, d0_q).primal_obj
    is_zero_ray = unit_objective == 0

    phi_vals = np.linspace(0.1, 5.0, 50)
    energies_pure = np.array(
        [
            float(
                exact_rational_l1_quotient(
                    [Fraction(str(round(float(phi), 10))) * w for w in unit_q],
                    d0_q,
                ).primal_obj
            )
            for phi in phi_vals
        ],
        dtype=float,
    )
    denom = float(np.sum((energies_pure - np.mean(energies_pure)) ** 2))

    fit_lin = np.polyfit(phi_vals, energies_pure, 1)
    pred_lin = np.poly1d(fit_lin)(phi_vals)
    r2_lin = _r2_score(energies_pure, pred_lin, denom)

    fit_quad = np.polyfit(phi_vals, energies_pure, 2)
    pred_quad = np.poly1d(fit_quad)(phi_vals)
    r2_quad = _r2_score(energies_pure, pred_quad, denom)

    phi_sq = phi_vals**2
    fit_quartic = np.polyfit(phi_sq, energies_pure, 2)
    pred_quartic = np.poly1d(fit_quartic)(phi_sq)
    r2_quartic = _r2_score(energies_pure, pred_quartic, denom)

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
        "unit_quotient_exact": str(unit_objective),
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
        },
    }

    cert_json = json.dumps(cert_data, indent=2, sort_keys=True)
    cert_data["sha256_fingerprint"] = hashlib.sha256(cert_json.encode("utf-8")).hexdigest()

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

__all__ = ["generate_certificate"]
