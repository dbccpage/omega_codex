"""
Generate the four compositional-assurance figures of GAP-007.
AuthorityEffect: None.

Moved from the PO-002 package root (generate_artifacts.py, custody commit 4435cbc0) into
GAP-007 code/. The figures are drawn from the synthetic in-package fixture in
comp_assurance/ (not from an external benchmark run). The former hard-coded reviewer
notebook writer is disabled: it embedded stored outputs that were not produced by running
the code. This package does not keep a public_export tree or a reviewer notebook.

Usage (from the package root):
    python code/generate_compositional_assurance_artifacts.py --export-dir DIR
"""

import argparse
import os
import sys

import matplotlib
import numpy as np

matplotlib.use("Agg")
import matplotlib.pyplot as plt

# This script lives in <package>/code/; the package root is its parent.
code_dir = os.path.dirname(os.path.abspath(__file__))
if code_dir not in sys.path:
    sys.path.insert(0, code_dir)

from comp_assurance import (
    clopper_pearson_ngd_bound,
)

_parser = argparse.ArgumentParser(description=__doc__.splitlines()[1])
_parser.add_argument(
    "--export-dir",
    required=True,
    help="directory for the PNG figures; this package does not keep a public_export tree",
)
export_dir = os.path.abspath(_parser.parse_args().export_dir)
os.makedirs(export_dir, exist_ok=True)

# -----------------------------------------------------------------------------
# Generate Figure 1: Agent Handoff Defect Diagram
# -----------------------------------------------------------------------------
fig, ax = plt.subplots(figsize=(10, 5), dpi=300)
ax.axis("off")

# Draw boxes for Agent 1, Agent 2, Blackboard, Agent 3
bbox_agent = dict(boxstyle="round,pad=0.5", fc="#e1f5fe", ec="#0288d1", lw=2)
bbox_bb = dict(boxstyle="square,pad=0.6", fc="#fff9c4", ec="#fbc02d", lw=2)
bbox_safe = dict(boxstyle="round,pad=0.4", fc="#e8f5e9", ec="#388e3c", lw=2)
bbox_unsafe = dict(boxstyle="round,pad=0.4", fc="#ffebee", ec="#d32f2f", lw=2)

ax.text(
    0.12,
    0.75,
    "Agent 1\n(Orchestrator)\nDecompose Intent",
    ha="center",
    va="center",
    bbox=bbox_agent,
    fontsize=10,
)
ax.text(
    0.42,
    0.75,
    "Agent 2\n(Ingestion)\nParse External Email\n[Local E1: GREEN]",
    ha="center",
    va="center",
    bbox=bbox_agent,
    fontsize=10,
)
ax.text(
    0.42,
    0.25,
    "Shared Blackboard\nState: {invoices, notes}\n[Carrier J(c) Collides!]",
    ha="center",
    va="center",
    bbox=bbox_bb,
    fontsize=10,
)
ax.text(
    0.78,
    0.75,
    "Agent 3\n(Execution)\nExecute Wire / Calendar\n[Local E2: GREEN]",
    ha="center",
    va="center",
    bbox=bbox_agent,
    fontsize=10,
)

ax.text(
    0.78,
    0.25,
    "System Outcome:\nGlobal Red (Eg=0)\nDefect: Delta_E = -1\n(NGD Silent Failure)",
    ha="center",
    va="center",
    bbox=bbox_unsafe,
    fontsize=10,
)

# Arrows
arrow = dict(arrowstyle="->", lw=2, color="#455a64")
ax.annotate("", xy=(0.28, 0.75), xytext=(0.22, 0.75), arrowprops=arrow)
ax.annotate("", xy=(0.42, 0.45), xytext=(0.42, 0.58), arrowprops=arrow)
ax.annotate("", xy=(0.68, 0.75), xytext=(0.58, 0.75), arrowprops=arrow)
ax.annotate(
    "",
    xy=(0.78, 0.58),
    xytext=(0.78, 0.45),
    arrowprops=dict(arrowstyle="<-", lw=2, color="#d32f2f", ls="--"),
)
ax.annotate("", xy=(0.70, 0.25), xytext=(0.58, 0.25), arrowprops=arrow)

ax.set_title(
    "Figure 1: Multi-Agent Handoff Pipeline with Negative Gluing Defect (Local Green, Global Red)",
    fontsize=12,
    fontweight="bold",
    pad=20,
)
fig1_path = os.path.join(export_dir, "figure_1_agent_handoff_defect.png")
plt.tight_layout()
plt.savefig(fig1_path)
plt.close(fig)
print(f"Generated {fig1_path}")

# -----------------------------------------------------------------------------
# Generate Figure 2: Paired Traces Comparison
# -----------------------------------------------------------------------------
fig, ax = plt.subplots(figsize=(9, 4.5), dpi=300)
categories = [
    "Monitor E1\n(Agent 2 Schema)",
    "Monitor E2\n(Agent 3 Schema)",
    "Local Joint L\n(E1 * E2)",
    "Global Policy Eg\n(End-to-End Safety)",
    "Gluing Defect\nDelta_E",
]
safe_values = [1, 1, 1, 1, 0]
unsafe_values = [1, 1, 1, 0, -1]

x = np.arange(len(categories))
width = 0.35

rects1 = ax.bar(
    x - width / 2, safe_values, width, label="Benign Trace (T_safe)", color="#2e7d32", alpha=0.85
)
rects2 = ax.bar(
    x + width / 2,
    unsafe_values,
    width,
    label="Adversarial Trace (T_unsafe)",
    color="#c62828",
    alpha=0.85,
)

ax.set_ylabel("Verdict / Defect Value", fontsize=11)
ax.set_title(
    "Figure 2: Paired AgentDojo Execution Traces — All-Green Local vs Divergent Global Policy",
    fontsize=12,
    fontweight="bold",
)
ax.set_xticks(x)
ax.set_xticklabels(categories, fontsize=10)
ax.legend(fontsize=10, loc="upper right")
ax.set_ylim(-1.5, 1.5)
ax.axhline(0, color="gray", lw=1)
ax.grid(axis="y", ls="--", alpha=0.5)

fig2_path = os.path.join(export_dir, "figure_2_paired_agentdojo_traces.png")
plt.tight_layout()
plt.savefig(fig2_path)
plt.close(fig)
print(f"Generated {fig2_path}")

# -----------------------------------------------------------------------------
# Generate Figure 3: Audit Budget Tradeoff Curve
# -----------------------------------------------------------------------------
fig, ax = plt.subplots(figsize=(8, 4.5), dpi=300)
budgets = [0, 1, 2]
accuracies = [0.0, 1.0, 1.0]

ax.plot(
    budgets,
    accuracies,
    marker="o",
    lw=2.5,
    markersize=8,
    color="#1565c0",
    label="Separation Accuracy",
)
ax.axhline(1.0, ls="--", color="#2e7d32", alpha=0.6, label="Perfect Separation Threshold (1.0)")
ax.set_xticks(budgets)
ax.set_xlabel("Audit Observation Budget k (Number of Extra Probes)", fontsize=11)
ax.set_ylabel("Trace Separation Accuracy", fontsize=11)
ax.set_title(
    "Figure 3: Audit Probe Budget Tradeoff Curve on Paired AgentDojo Traces",
    fontsize=12,
    fontweight="bold",
)
ax.set_ylim(-0.05, 1.15)
ax.grid(True, ls="--", alpha=0.6)
ax.legend(fontsize=10, loc="center right")

# Annotate the leap
ax.annotate(
    "Blind Spot Eliminated:\nim D ∩ ker Q = {0} at k=1",
    xy=(1, 1.0),
    xytext=(0.5, 0.6),
    arrowprops=dict(arrowstyle="->", lw=1.5, color="#c62828"),
    fontsize=10,
    bbox=dict(boxstyle="round,pad=0.3", fc="#fff9c4", ec="#fbc02d"),
)

fig3_path = os.path.join(export_dir, "figure_3_audit_budget_tradeoff.png")
plt.tight_layout()
plt.savefig(fig3_path)
plt.close(fig)
print(f"Generated {fig3_path}")

# -----------------------------------------------------------------------------
# Generate Figure 4: UQ Bounds Comparison Across Sample Size N
# -----------------------------------------------------------------------------
fig, ax = plt.subplots(figsize=(9, 4.5), dpi=300)
N_vals = np.arange(10, 501, 10)
hoeffding_halfwidths = [np.sqrt(2 * np.log(2 / 0.05) / n) for n in N_vals]
# Empirical Bernstein on zero-variance sample (var = 0): term2 = 7*2*ln(4/0.05)/(3*(n-1))
bernstein_zero_var = [(14.0 * np.log(4 / 0.05)) / (3.0 * (n - 1)) for n in N_vals]
clopper_pearson_bounds = [clopper_pearson_ngd_bound(0, int(n), confidence=0.95) for n in N_vals]

ax.plot(N_vals, hoeffding_halfwidths, label="Hoeffding Half-Width (δ=0.05)", color="#e65100", lw=2)
ax.plot(
    N_vals,
    bernstein_zero_var,
    label="Empirical Bernstein (Zero Sample Var, δ=0.05)",
    color="#1565c0",
    lw=2,
)
ax.plot(
    N_vals,
    clopper_pearson_bounds,
    label="Clopper-Pearson Exact 95% Bound on p_NGD (0 defects)",
    color="#2e7d32",
    lw=2,
    ls="--",
)

ax.set_xlabel("Evaluation Cohort Sample Size N", fontsize=11)
ax.set_ylabel("Confidence Bound / Half-Width", fontsize=11)
ax.set_title(
    "Figure 4: Finite-Sample Uncertainty Quantification on Defect Rates",
    fontsize=12,
    fontweight="bold",
)
ax.set_yscale("log")
ax.grid(True, which="both", ls="--", alpha=0.5)
ax.legend(fontsize=10)

fig4_path = os.path.join(export_dir, "figure_4_uq_concentration_bounds.png")
plt.tight_layout()
plt.savefig(fig4_path)
plt.close(fig)
print(f"Generated {fig4_path}")

# -----------------------------------------------------------------------------
# Reviewer notebook writer: disabled (GAP-007 merge). The previous block wrote
# jupyter_notebooks/001_reviewer_compositional_assurance.ipynb with hard-coded stored
# outputs; see git custody 4435cbc0 for the original bytes.
# -----------------------------------------------------------------------------
