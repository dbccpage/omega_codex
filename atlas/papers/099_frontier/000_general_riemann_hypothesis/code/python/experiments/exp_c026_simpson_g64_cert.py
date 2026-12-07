#!/usr/bin/env python3
"""
Cycle 26 (QA-19): Scale Simpson+c* Simpson replay stack to Recipe A G_64 (M=3).

AuthorityEffect: None
Re-checks C14/C15 residual-floor under exact poles+F+Simpson. Not continuum RH.
"""
from __future__ import annotations

# Command-line execution must pass the disk-authorized SPOE before any body.
if __name__ == "__main__":
    import sys as _rh_sys
    from pathlib import Path as _RHPath

    _rh_sys.path.insert(0, str(_RHPath(__file__).resolve().parents[1]))
    from omega_integrity.experiment_entrypoint import route_direct_entrypoint

    route_direct_entrypoint(__file__)

import json
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "src"))
sys.path.insert(0, str(ROOT / "experiments"))

import exp_c025_simpson_g32_cert as c025  # noqa: E402


def main() -> None:
    # C15 ultra trap float was residual-floor ~ -1e-7; re-check exact stack.
    r = c025.run_config(64, 3, T0=200.0)
    verdict = r["verdict"]
    # Normalize packet-facing labels to G64
    verdict = verdict.replace("G32", "G64")
    if r["replay_positive_under_declared_m4_at_5e5"] or r["replay_positive_under_declared_m4_at_2e6"]:
        if "SIMPSON_REPLAY_WITH_SAMPLED_M4_G64" not in verdict:
            verdict = "SIMPSON_REPLAY_WITH_SAMPLED_M4_G64"
    if r["lambda_min_5e5"] <= 0:
        verdict = "FLOAT_LMIN_NONPOSITIVE"
    elif (
        r["nt_star"] is not None
        and r["nt_star"] > 2_000_000
        and not r["replay_positive_under_declared_m4_at_2e6"]
    ):
        verdict = f"NT_STAR_EXCEEDS_2E6_NT_STAR_{r['nt_star']}"

    c14_lmin = -6.1e-7  # C14 trap residual-floor diagnostic
    c15_lmin = -1.3e-7  # C15 ultra residual-floor diagnostic

    out_result = {
        "id": "EXP-C026-SIMPSON-G64-REPLAY_CONDITIONAL_M4",
        "cycle": 26,
        "type": "numerical_replay_assembly_scale_conditional_m4",
        "hypothesis": (
            "Exact poles+F+Simpson+c* stack either tests a positive conditional margin under declared M4 for G_64 PSD or "
            "reproduces residual-floor nonpositivity under controlled budget"
        ),
        "method": (
            "Reuse C025 run_config(N=64,M=3): M4 measure, Simpson assemble, c* Weyl"
        ),
        "result": {
            "config": r,
            "compare_c14_trap_lmin": c14_lmin,
            "compare_c15_ultra_lmin": c15_lmin,
            "delta_vs_c15": r["lambda_min_5e5"] - c15_lmin,
            "primary_summary": {
                "N": r["N"],
                "M": r["M"],
                "d": r["d"],
                "c_star": r["c_star"],
                "M4_declared": r["majorant"]["M4_declared"],
                "M2_declared": r["majorant"]["M2_declared"],
                "lambda_min": r["lambda_min_5e5"],
                "nt_star": r["nt_star"],
                "replay_positive_under_declared_m4_at_1e5": r["replay_positive_under_declared_m4_at_1e5"],
                "replay_positive_under_declared_m4_at_5e5": r["replay_positive_under_declared_m4_at_5e5"],
                "replay_positive_under_declared_m4_at_2e6": r["replay_positive_under_declared_m4_at_2e6"],
                "evals_5e5": r["assemblies"]["500000"]["eigenvalues"],
                "lower_5e5": r["assemblies"]["500000"]["lower"],
                "eps_5e5": r["assemblies"]["500000"]["eps_weyl"],
                "lower_1e5": r["assemblies"]["100000"]["lower"],
            },
            "verdict": verdict,
        },
        "exactness": "exact_poles_F_simpson_declared_M4_cstar",
        "authority": "None",
        "notes": (
            "Finite G_64 only. Not RH. C14/C15 negatives were trap residual-floor."
        ),
    }
    out = Path(__file__).resolve().parent / "exp_c026_simpson_g64_cert_result.json"
    out.write_text(json.dumps(out_result, indent=2), encoding="utf-8")
    print(
        json.dumps(
            {
                "verdict": verdict,
                "summary": out_result["result"]["primary_summary"],
                "delta_vs_c15": out_result["result"]["delta_vs_c15"],
                "out": str(out),
            },
            indent=2,
        ),
        flush=True,
    )


if __name__ == "__main__":
    main()
