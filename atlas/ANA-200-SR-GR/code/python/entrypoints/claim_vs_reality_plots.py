"""Claim vs Reality Visual Diagnostic Plotting Module (GR-002 / PO-012).

AuthorityEffect: None.
"""

from __future__ import annotations

from collections.abc import Mapping, Sequence
from typing import Any, cast

import numpy as np

from gr_l1.application.pipelines.higgs_certificate import compute_higgs_certificate_data
from gr_l1.application.pipelines.pure_diagnostics import main as run_pure_diagnostics
from gr_l1.domain.fences.high_energy import (
    FalsificationReceipt,
    HighEnergyQuarantineRegister,
)


def _as_mapping(val: object, name: str) -> Mapping[str, Any]:
    """Narrow an opaque diagnostic payload entry to a string-keyed Mapping."""
    if not isinstance(val, Mapping):
        raise TypeError(f"{name} must be a Mapping")
    return cast(Mapping[str, Any], val)


def plot_higgs_potential_comparison(
    ax: Any,
    higgs_cert: Mapping[str, Any] | None = None,
) -> None:
    """Plot Higgs potential energy landscape fit comparison from live certificate data."""
    cert = compute_higgs_certificate_data() if higgs_cert is None else higgs_cert
    r2_scores = cert["r2_scores"]
    reality = [
        float(r2_scores["r2_linear"]),
        float(r2_scores["r2_quadratic"]),
        float(r2_scores["r2_quartic"]),
    ]
    claimed = [0.0, 0.0, 1.0]
    ray_class = str(cert.get("ray_classification", "nontrivial_homogeneous_ray"))

    ax.set_title("Test 1: Higgs Potential Energy Landscape", fontsize=14, fontweight="bold")
    categories = ["Linear\nFit", "Quadratic\nFit", "Quartic\nFit\n(Mexican Hat)"]

    x = np.arange(len(categories))
    width = 0.35
    ax.bar(
        x - width / 2,
        claimed,
        width,
        label="Claimed",
        color="lightgreen",
        alpha=0.7,
        edgecolor="green",
        linewidth=2,
    )
    bars2 = ax.bar(
        x + width / 2,
        reality,
        width,
        label="Measured R^2",
        color="lightcoral",
        alpha=0.7,
        edgecolor="red",
        linewidth=2,
    )

    ax.set_ylabel("R^2 Score (1.0 = fit match)", fontsize=12)
    ax.set_xticks(x)
    ax.set_xticklabels(categories)
    ax.set_ylim([0, 1.1])
    ax.axhline(1.0, color="black", linestyle="--", alpha=0.3, linewidth=1)
    ax.legend(fontsize=11)
    ax.grid(axis="y", alpha=0.3)

    for bar, val in zip(bars2, reality, strict=True):
        ax.text(
            bar.get_x() + bar.get_width() / 2.0,
            bar.get_height() + 0.02,
            f"{val:.4f}",
            ha="center",
            va="bottom",
            fontsize=10,
            fontweight="bold",
        )

    verdict_msg = (
        f"VERDICT ({ray_class}): R^2_linear={reality[0]:.4f}, R^2_quartic={reality[2]:.4f}\n"
        "Quartic double-well requires manual polynomial injection"
    )
    ax.text(
        0.5,
        0.05,
        verdict_msg,
        transform=ax.transAxes,
        fontsize=10,
        ha="center",
        bbox=dict(boxstyle="round", facecolor="yellow", alpha=0.5),
    )


def plot_ewsb_scale_comparison(
    ax: Any,
    diagnostics: Mapping[str, Any] | None = None,
) -> None:
    """Plot EWSB energy scale comparison from live diagnostics."""
    diag = run_pure_diagnostics() if diagnostics is None else diagnostics
    ewsb = _as_mapping(diag["ewsb"], "diag['ewsb']")
    natural_scale = float(ewsb["natural_scale_gev"])
    sm_scale = float(ewsb["sm_scale_gev"])
    injected_scale = float(ewsb.get("injected_vev_gev") or sm_scale)

    ax.set_title("Test 2: Electroweak Symmetry Breaking Scale", fontsize=14, fontweight="bold")
    scales = ["Claimed VEV\n(Target)", "Lattice Unit\n(Dimensionless)", "Injected\n(In Code)"]
    values = [sm_scale, natural_scale, injected_scale]
    colors = ["lightgreen", "lightcoral", "yellow"]
    edge_colors = ["green", "red", "orange"]

    bars = ax.bar(scales, values, color=colors, alpha=0.7, edgecolor=edge_colors, linewidth=2)
    ax.set_ylabel("Scale (arbitrary unit / GeV)", fontsize=12)
    ax.set_yscale("log")
    upper = max(500.0, max(values) * 2.0)
    lower = min(0.5, min(values) * 0.5)
    ax.set_ylim([lower, upper])
    ax.axhline(
        sm_scale,
        color="red",
        linestyle="--",
        alpha=0.5,
        linewidth=2,
        label=f"SM VEV ({sm_scale:.1f} GeV)",
    )
    ax.legend(fontsize=11)
    ax.grid(axis="y", alpha=0.3, which="both")

    labels = (
        f"{sm_scale:.1f} GeV",
        f"{natural_scale:.1f} (dimensionless)",
        f"{injected_scale:.1f} GeV",
    )
    for bar, lbl in zip(bars, labels, strict=True):
        ax.text(
            bar.get_x() + bar.get_width() / 2.0,
            bar.get_height() * 1.15,
            lbl,
            ha="center",
            va="bottom",
            fontsize=11,
            fontweight="bold",
        )

    ax.text(
        0.5,
        0.05,
        f"VERDICT ({ewsb.get('status', 'KILLED')}): deviation={float(ewsb['deviation_pct']):.2f}%\n"
        f"{sm_scale:.1f} GeV threshold manually injected "
        f"({ewsb.get('quarantine_verdict', 'QUARANTINED')})",
        transform=ax.transAxes,
        fontsize=10,
        ha="center",
        bbox=dict(boxstyle="round", facecolor="yellow", alpha=0.5),
    )


def plot_free_parameters_comparison(
    ax: Any,
    diagnostics: Mapping[str, Any] | None = None,
    quarantine_receipts: Sequence[FalsificationReceipt] | None = None,
) -> None:
    """Plot free parameter and quarantined claim counts from live diagnostics."""
    diag = run_pure_diagnostics() if diagnostics is None else diagnostics
    receipts = (
        HighEnergyQuarantineRegister.get_all_receipts()
        if quarantine_receipts is None
        else list(quarantine_receipts)
    )
    fermion = _as_mapping(diag["fermion"], "diag['fermion']")
    ewsb = _as_mapping(diag["ewsb"], "diag['ewsb']")
    raw_gaps = fermion.get("raw_residual_mass_gaps", ())
    n_modes = len(raw_gaps)
    n_quarantined = sum(1 for r in receipts if r.verdict == "QUARANTINED_FALSIFIED")
    claimed_free = 0 if not fermion.get("is_pure_topological_derivation", False) else n_modes
    measured_free = n_modes + n_quarantined + (1 if ewsb.get("injected_vev_gev") else 0)

    ax.set_title("Test 3: Free Parameters & Quarantined Claims", fontsize=14, fontweight="bold")
    param_categories = [
        "Claimed\n(Derived)",
        "LGGR\nModes",
        "Quarantined\nReceipts",
        "Measured\nInputs",
    ]
    param_counts = [claimed_free, n_modes, n_quarantined, measured_free]
    colors = ["lightgreen", "lightcoral", "orange", "lightblue"]
    edge_colors = ["green", "red", "darkorange", "blue"]

    bars = ax.bar(
        param_categories, param_counts, color=colors, alpha=0.7, edgecolor=edge_colors, linewidth=2
    )
    ax.set_ylabel("Count (Live Diagnostics)", fontsize=12)
    ax.set_ylim([0, max(12, max(param_counts) + 3)])
    ax.grid(axis="y", alpha=0.3)

    for bar, val in zip(bars, param_counts, strict=True):
        ax.text(
            bar.get_x() + bar.get_width() / 2.0,
            bar.get_height() + 0.5,
            f"{val}",
            ha="center",
            va="bottom",
            fontsize=14,
            fontweight="bold",
        )

    ax.text(
        0.5,
        0.05,
        f"VERDICT: {measured_free} live un-derived inputs/claims "
        f"({n_quarantined} quarantined, {n_modes} LGGR modes)",
        transform=ax.transAxes,
        fontsize=10,
        ha="center",
        bbox=dict(boxstyle="round", facecolor="yellow", alpha=0.5),
    )


def plot_quantum_numbers_comparison(
    ax: Any,
    diagnostics: Mapping[str, Any] | None = None,
    quarantine_receipts: Sequence[FalsificationReceipt] | None = None,
) -> None:
    """Plot fermion quantum numbers & high-energy quarantine status from live receipts."""
    diag = run_pure_diagnostics() if diagnostics is None else diagnostics
    receipts = (
        HighEnergyQuarantineRegister.get_all_receipts()
        if quarantine_receipts is None
        else list(quarantine_receipts)
    )
    fermion = _as_mapping(diag["fermion"], "diag['fermion']")
    derived_flag = 1 if fermion.get("is_pure_topological_derivation", False) else 0

    quantum_aspects = [r.claim_name.replace(" ", "\n", 1) for r in receipts]
    if not quantum_aspects:
        quantum_aspects = ["Hypercharge\nExtraction"]
    claimed_vals = [1 for _ in quantum_aspects]
    reality_vals = (
        [
            0 if r.verdict == "QUARANTINED_FALSIFIED" else derived_flag
            for r in receipts
        ]
        if receipts
        else [derived_flag]
    )

    ax.set_title("Test 4: Quarantined High-Energy Claims Status", fontsize=14, fontweight="bold")
    x = np.arange(len(quantum_aspects))
    width = 0.35

    bars1 = ax.bar(
        x - width / 2,
        claimed_vals,
        width,
        label="Claimed (Emergent)",
        color="lightgreen",
        alpha=0.7,
        edgecolor="green",
        linewidth=2,
    )
    bars2 = ax.bar(
        x + width / 2,
        reality_vals,
        width,
        label="Reality (Quarantined=0)",
        color="lightcoral",
        alpha=0.7,
        edgecolor="red",
        linewidth=2,
    )

    ax.set_ylabel("Status (1=Derived, 0=Quarantined/Injected)", fontsize=12)
    ax.set_xticks(x)
    ax.set_xticklabels(quantum_aspects, fontsize=9)
    ax.set_ylim([-0.2, 1.5])
    ax.set_yticks([0, 1])
    ax.set_yticklabels(["Quarantined\n(Injected)", "Emergent\n(Derived)"])
    ax.legend(fontsize=11, loc="upper right")
    ax.grid(axis="y", alpha=0.3)

    for bar, val in zip(bars1, claimed_vals, strict=True):
        ax.text(
            bar.get_x() + bar.get_width() / 2.0,
            val + 0.05,
            "Claimed",
            ha="center",
            va="bottom",
            fontsize=9,
            color="green",
            fontweight="bold",
        )
    for bar, val in zip(bars2, reality_vals, strict=True):
        ax.text(
            bar.get_x() + bar.get_width() / 2.0,
            val - 0.05 if val == 0 else val + 0.05,
            "Quarantined" if val == 0 else "Derived",
            ha="center",
            va="top" if val == 0 else "bottom",
            fontsize=9,
            color="red",
            fontweight="bold",
        )

    ax.text(
        0.5,
        0.25,
        f"VERDICT: {sum(1 for v in reality_vals if v == 0)}/{len(reality_vals)} claims "
        f"quarantined; hypercharge={fermion.get('extracted_hypercharge', 0.0)}",
        transform=ax.transAxes,
        fontsize=10,
        ha="center",
        bbox=dict(boxstyle="round", facecolor="yellow", alpha=0.5),
    )


__all__ = [
    "plot_ewsb_scale_comparison",
    "plot_free_parameters_comparison",
    "plot_higgs_potential_comparison",
    "plot_quantum_numbers_comparison",
]
