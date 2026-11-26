"""Higgs Pure Linear Certificate & Multi-Model Fit.

AuthorityEffect: None.
"""

from __future__ import annotations

import hashlib
import json
import os
import tempfile
from pathlib import Path
from typing import Any

import numpy as np


def generate_certificate(
    output_path: str | os.PathLike[str] | None = None,
) -> dict[str, Any]:
    """Compute linear, quadratic, and quartic fits of pure L1 energy scaling."""
    phi_vals = np.linspace(0.1, 5.0, 50)
    energies_pure = np.abs(phi_vals)
    denom = float(np.sum((energies_pure - np.mean(energies_pure)) ** 2))

    fit_lin = np.polyfit(phi_vals, energies_pure, 1)
    pred_lin = np.poly1d(fit_lin)(phi_vals)
    r2_lin = float(1.0 - np.sum((energies_pure - pred_lin) ** 2) / denom)

    fit_quad = np.polyfit(phi_vals, energies_pure, 2)
    pred_quad = np.poly1d(fit_quad)(phi_vals)
    r2_quad = float(1.0 - np.sum((energies_pure - pred_quad) ** 2) / denom)

    phi_sq = phi_vals**2
    fit_quartic = np.polyfit(phi_sq, energies_pure, 2)
    pred_quartic = np.poly1d(fit_quartic)(phi_sq)
    r2_quartic = float(1.0 - np.sum((energies_pure - pred_quartic) ** 2) / denom)

    cert_data: dict[str, Any] = {
        "certificate_name": "higgs_pure_linear_certificate",
        "authority_effect": "None",
        "claim_ledger_ref": "HELL-C8",
        "claim_status": "FAILED",
        "verdict": (
            "Along a fixed ray on a fixed-carrier complex with linear correction space, "
            "the sampled residual energy E(phi) = |phi| obeys fixed-carrier quotient "
            "homogeneity Phi_D(t*omega) = |t|*Phi_D(omega) (R2_linear = 1.000000). "
            "This V-shaped profile cannot produce a Mexican-hat double well without "
            "manual polynomial injection."
        ),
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

    cert_json = json.dumps(cert_data, indent=2)
    cert_data["sha256_fingerprint"] = hashlib.sha256(cert_json.encode("utf-8")).hexdigest()

    json_path = (
        Path(output_path)
        if output_path is not None
        else Path(tempfile.gettempdir()) / "higgs_pure_linear_certificate.json"
    )
    json_path.parent.mkdir(parents=True, exist_ok=True)
    json_path.write_text(json.dumps(cert_data, indent=2), encoding="utf-8")
    return cert_data


if __name__ == "__main__":
    generate_certificate()

__all__ = ["generate_certificate"]
