"""Claim vs Reality Visualization Engine (GR-002 / PO-012).

AuthorityEffect: None.
"""

from __future__ import annotations

import tempfile
from pathlib import Path

import matplotlib.pyplot as plt

from gr_l1.application.pipelines.higgs_certificate import compute_higgs_certificate_data
from gr_l1.application.pipelines.pure_diagnostics import main as run_pure_diagnostics
from gr_l1.domain.fences.high_energy import HighEnergyQuarantineRegister
from gr_l1.entrypoints.claim_vs_reality_plots import (
    plot_ewsb_scale_comparison,
    plot_free_parameters_comparison,
    plot_higgs_potential_comparison,
    plot_quantum_numbers_comparison,
)


def generate_claim_vs_reality_plots(
    output_path: str | Path | None = None,
) -> Path:
    """Generate diagnostic comparison plot and save it to output_path."""
    higgs_cert = compute_higgs_certificate_data()
    diagnostics = run_pure_diagnostics()
    receipts = HighEnergyQuarantineRegister.get_all_receipts()

    fig, axes = plt.subplots(2, 2, figsize=(16, 12))
    fig.suptitle(
        "Standard Model Derivation Claims vs Reality - Diagnostic Results",
        fontsize=18,
        fontweight="bold",
        y=0.98,
    )

    plot_higgs_potential_comparison(axes[0, 0], higgs_cert=higgs_cert)
    plot_ewsb_scale_comparison(axes[0, 1], diagnostics=diagnostics)
    plot_free_parameters_comparison(
        axes[1, 0], diagnostics=diagnostics, quarantine_receipts=receipts
    )
    plot_quantum_numbers_comparison(
        axes[1, 1], diagnostics=diagnostics, quarantine_receipts=receipts
    )

    plt.tight_layout(rect=(0.0, 0.0, 1.0, 0.96))
    fig.text(
        0.5,
        0.01,
        "DOCUMENTED ASSESSMENT: Standard Model parameters and scales are manually injected",
        ha="center",
        fontsize=13,
        fontweight="bold",
        bbox=dict(
            boxstyle="round", facecolor="red", alpha=0.3, edgecolor="darkred", linewidth=3
        ),
    )

    target = (
        Path(output_path)
        if output_path is not None
        else Path(tempfile.gettempdir()) / "claim_vs_reality_comparison.png"
    )
    plt.savefig(target, dpi=150, bbox_inches="tight")
    plt.close(fig)
    return target


if __name__ == "__main__":
    generate_claim_vs_reality_plots()

__all__ = ["generate_claim_vs_reality_plots"]
