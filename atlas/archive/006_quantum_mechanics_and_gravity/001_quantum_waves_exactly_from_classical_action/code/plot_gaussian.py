"""Plot the closed-form free Gaussian comparison in the paper. Uses Matplotlib and NumPy."""

import argparse
from pathlib import Path

import matplotlib

matplotlib.use("Agg")
import matplotlib.pyplot as plt
import numpy as np


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    default = Path(__file__).resolve().parents[1] / "docs/figures/gaussian_transport.png"
    parser.add_argument("--output", type=Path, default=default)
    args = parser.parse_args()

    position = np.linspace(-6, 6, 601)
    theta = np.linspace(0, 2, 401)
    classical = np.exp(-position**2 / 2) / np.sqrt(2 * np.pi)
    # At theta = 1, the position standard deviation is sqrt(5) times its initial value.
    free = np.exp(-position**2 / 10) / np.sqrt(10 * np.pi)
    distance = np.sqrt(2 - 2 * np.real((1 + 1j * theta) ** -0.5))
    bound = np.sqrt(3) * theta / 2

    fig, (density_ax, error_ax) = plt.subplots(1, 2, figsize=(9.4, 3.75), layout="constrained")
    colors = {"classical": "#84501e", "quantum": "#185983"}
    density_ax.plot(position, classical, "--", color=colors["classical"], label="Classical density", lw=2)
    density_ax.plot(position, free, color=colors["quantum"], label=r"Free Schrödinger, $\theta=1$", lw=2.5)
    density_ax.set(xlabel=r"Position $x/\sigma$", ylabel=r"Density $\sigma\,|\psi|^2$",
                   title=r"A. Classical transport, $p=0$", xlim=(-6, 6), ylim=(0, .50))
    error_ax.plot(theta, bound, "--", color=colors["classical"], label="Residual bound", lw=2)
    error_ax.plot(theta, distance, color=colors["quantum"], label="Fixed-phase distance", lw=2.5)
    error_ax.set(xlabel=r"Time $\theta=\hbar t/(4m\sigma^2)$", ylabel=r"$L^2$ distance",
                 title="B. Fixed-phase wave error", xlim=(0, 2), ylim=(0, 1.83))
    for ax in (density_ax, error_ax):
        ax.spines[["top", "right"]].set_visible(False)
        ax.grid(axis="y", alpha=.18)
        ax.legend(loc="upper left" if ax is error_ax else "upper right", frameon=False, fontsize=9)
    args.output.parent.mkdir(parents=True, exist_ok=True)
    fig.savefig(args.output, dpi=180, facecolor="white")
    plt.close(fig)


if __name__ == "__main__":
    main()
