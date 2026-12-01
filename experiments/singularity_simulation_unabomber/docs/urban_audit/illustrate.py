"""Check the collector's mathematical illustrations and draw coordinate changes."""
import json
from pathlib import Path

import matplotlib

matplotlib.use("Agg")
import matplotlib.pyplot as plt
import numpy as np
import sympy as sp

ROOT = Path(__file__).resolve().parent


def require(condition, label):
    if not condition:
        raise ValueError(label)


def main():
    t = sp.symbols("t", nonnegative=True)
    curves = [sp.exp(t), t, 1 - sp.exp(-t)]
    require(all(sp.diff(y, t).is_positive for y in curves), "Ordering not preserved")
    require([sp.simplify(sp.diff(y, t, 2)) for y in curves] ==
            [sp.exp(t), sp.Integer(0), -sp.exp(-t)], "Curvature mismatch")
    ode_examples = [
        ("p=1/2", (1 + t/2)**2, lambda y: sp.sqrt(y)),
        ("p=1", sp.exp(t), lambda y: y),
        ("p=2", 1/(1-t), lambda y: y**2),
        ("logistic, K=10", 10/(1+9*sp.exp(-t)), lambda y: y*(1-y/10)),
    ]
    residuals = {}
    for name, y, rhs in ode_examples:
        residual = sp.simplify(sp.diff(y, t) - rhs(y))
        require(residual == 0 and sp.simplify(y.subs(t, 0)) == 1, name)
        residuals[name] = str(residual)
    require(sp.limit(ode_examples[3][1], t, sp.oo) == 10, "Saturation limit")
    state_matrix = sp.zeros(2, 2)
    actuator = sp.Matrix([1, 0])
    reachable = actuator.row_join(state_matrix * actuator)
    require(reachable.rank() == 1, "Control example rank")
    w = sp.symbols("w", real=True)
    advantage = sp.expand((10*w + 1-w) - (w + 10*(1-w)))
    require(advantage == 18*w - 9, "Weight comparison")
    checks = {
        "scope": "Own idealized examples; no empirical AI fit, original controller replay, survey replication, or Lean kernel check.",
        "sympy_version": sp.__version__,
        "coordinate_order_preserved": True,
        "second_derivatives": [str(sp.diff(y, t, 2)) for y in curves],
        "threshold_crossings": {"A": 1, "B": 2},
        "ode_residuals": residuals,
        "ode_domains": {"p=2": "0 <= t < 1", "others": "t >= 0"},
        "control_example": {"A": [[0, 0], [0, 0]], "B": [1, 0], "initial_state": [0, 0],
                            "reachable_rank": 1, "unreachable_target_second_coordinate": 1},
        "weighted_A_minus_B": str(advantage),
        "survey_table_arithmetic": {"responses": 43+72+26+29, "invitations": 88+111+250+100,
                                    "reported_rate_percent_rounded": round(170/549*100)},
        "survey_status": "Published summary values transcribed; individual responses not reconstructed. Group overlap noted.",
    }
    (ROOT / "math_checks.json").write_text(json.dumps(checks, indent=2) + "\n", encoding="utf-8")

    matplotlib.rcParams.update({"font.size": 10, "svg.hashsalt": "htc-urban-2026-11-30",
                                "svg.fonttype": "none"})
    times = np.linspace(0, 3, 301)
    values = [np.exp(times), times, 1-np.exp(-times)]
    titles = [r"$I=e^t$: steepening", r"$\log I=t$: straight",
              r"$1-1/I=1-e^{-t}$: flattening"]
    labels = ["I", "log I", "1 - 1/I"]
    fig, axes = plt.subplots(1, 3, figsize=(12, 4.2))
    for ax, vals, title, label in zip(axes, values, titles, labels):
        ax.plot(times, vals, color="#243b53", lw=2.6)
        ax.set_title(title, pad=10)
        ax.set_xlabel("Normalized time t")
        ax.set_ylabel(label)
        ax.set_xlim(0, 3)
        ax.set_xticks([0, 1, 2, 3])
        ax.grid(alpha=0.15)
        ax.spines[["top", "right"]].set_visible(False)
        for time, name, color in [(1, "A", "#007f86"), (2, "B", "#b95112")]:
            point = vals[100*time]
            ax.axvline(time, color=color, ls="--", alpha=0.7, lw=1)
            ax.plot(time, point, "o", color=color, markersize=6)
            ax.annotate(name, (time, point), xytext=(6, 7),
                        textcoords="offset points", color=color, weight="bold")
    fig.suptitle("Same ordering and threshold times; different curvature", fontsize=15, y=0.98)
    fig.text(0.5, 0.025, "A is crossed at t = 1 and B at t = 2 in every panel.  "
             "These are mathematical examples, not measured AI intelligence.",
             ha="center", fontsize=9, color="#374151")
    fig.tight_layout(rect=(0, 0.08, 1, 0.92), w_pad=2)
    fig.savefig(ROOT/"coordinate_transforms.png", dpi=160,
                metadata={"Software": "HTC mathematical illustration"})
    fig.savefig(ROOT/"coordinate_transforms.svg", metadata={"Date": None})
    plt.close(fig)
    print(json.dumps(checks, indent=2))


if __name__ == "__main__":
    main()
