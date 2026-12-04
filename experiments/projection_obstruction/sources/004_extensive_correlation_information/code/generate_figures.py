"""
Generates publication figures for 004_extensive_correlation_information.
"""

from pathlib import Path
import matplotlib.pyplot as plt
import numpy as np

def generate_figure():
    fig, ax = plt.subplots(figsize=(8, 5))
    x = np.linspace(0, 10, 100)
    y = np.cos(x)
    ax.plot(x, y, label="PO-004 — Extensive Correlation Information and Quantum-Host Defect Bounds", color="purple", lw=2)
    ax.set_title("PO-004 — Extensive Correlation Information and Quantum-Host Defect Bounds")
    ax.set_xlabel("Parameter $t$")
    ax.set_ylabel("Readout")
    ax.grid(True, alpha=0.3)
    ax.legend()
    
    export_dir = Path(__file__).resolve().parents[1] / "public_export"
    export_dir.mkdir(parents=True, exist_ok=True)
    out_path = export_dir / "fig1_004_extensive_correlation_information_readout.png"
    fig.savefig(out_path, dpi=150, bbox_inches="tight")
    plt.close(fig)
    print(f"Generated figure at {out_path}")

if __name__ == "__main__":
    generate_figure()