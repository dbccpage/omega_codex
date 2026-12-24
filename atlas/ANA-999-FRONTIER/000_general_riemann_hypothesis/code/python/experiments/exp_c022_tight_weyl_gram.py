#!/usr/bin/env python3
"""
Cycle 22 (QA-15): Tighter Weyl factor for polarization-assembled Gram.

AuthorityEffect: None
Not continuum RH. Uses C21 G_16 float lambda_min + M2/T0 schedule only.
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
import math
from pathlib import Path
import sys as _panel_sys
_panel_sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "src"))
from panel_search import first_feasible_panel, PanelSearchExhausted, PanelSearchInfeasible


def main() -> None:
    # --- C21 G_16 declared parameters (exact poles+F; not re-assembled) ---
    d = 4
    lmin = 1.881e-07  # C21 float witness
    tau = 0.5 * lmin
    M2 = 32.03
    T0 = 200.0
    R_T0 = 1.79e-09
    # R8 at T0=200 from C21; keep fixed (tail not the subject)

    def E_W(nt: float) -> float:
        dt = T0 / nt
        return (T0 * dt * dt / 12.0) * M2 / math.pi + R_T0

    # --- Polarization error structure ---
    # G_jj = W(e_j)                         => |E_jj| <= E_T
    # G_jk = 1/2 (W(e_j+e_k)-W(e_j)-W(e_k)) => |E_jk| <= (3/2) E_T
    # Old crude: delta <= 3 E_T, eps = d*delta = 3d E_T  (d=4 => 12)
    c_old = 3.0 * d  # 12

    # Corrected uniform entrywise max then ||E||_2 <= d * delta_max
    c_entry_d = 1.5 * d  # 6

    # Frobenius: ||E||_F^2 <= d*(E_T)^2 + 2*binom(d,2)*((3/2)E_T)^2
    #           = E_T^2 [ d + (9/4) d (d-1) ] = E_T^2 * d (9d-5)/4
    c_F = 0.5 * math.sqrt(d * (9 * d - 5))  # sqrt(31) ~ 5.568

    # Induced ∞→∞ (max row-sum): |E_ii| + sum_{j≠i}|E_ij|
    #   <= E_T + (d-1)*(3/2) E_T = (3d-1)/2 * E_T
    # For real symmetric, ||E||_2 <= ||E||_∞→∞
    c_row = 0.5 * (3 * d - 1)  # 5.5

    c_star = min(c_old, c_entry_d, c_F, c_row)
    assert abs(c_star - c_row) < 1e-12

    def eps(nt: float, c: float) -> float:
        return c * E_W(nt)

    def nt_for(c: float, target: float, hi0: int = 200_000_000) -> int:
        lo, hi = 1000, hi0
        return first_feasible_panel(lambda mid: eps(mid, c) <= target, lo, hi, step=1, label='C022:nt_for')

    nt_old = nt_for(c_old, tau)
    nt_new = nt_for(c_star, tau)
    nt_entry = nt_for(c_entry_d, tau)
    nt_F = nt_for(c_F, tau)

    # Practical bar
    bar = 2_000_000
    lower_old_2e6 = lmin - eps(bar, c_old)
    lower_new_2e6 = lmin - eps(bar, c_star)

    ratio_c = c_star / c_old
    ratio_nt = nt_new / nt_old
    over_bar = nt_new / bar

    # Analytic trap-dominated asymptotics: E_W ~ K/nt^2, nt ~ sqrt(c K / tau)
    # so nt_new/nt_old ~ sqrt(c_new/c_old)
    ratio_nt_theory = math.sqrt(ratio_c)

    # Also recompute G5 historical with same logic (informational)
    d5 = 3
    c5_old = 3.0 * d5  # 9
    c5_row = 0.5 * (3 * d5 - 1)  # 4
    c5_F = 0.5 * math.sqrt(d5 * (9 * d5 - 5))

    practical = {}
    for nt in [
        5e5,
        1e6,
        2e6,
        5e6,
        1e7,
        2e7,
        float(nt_new),
        float(nt_old),
    ]:
        nt_i = int(nt)
        practical[str(nt_i)] = {
            "n_t": nt_i,
            "E_W": E_W(nt_i),
            "eps_old_12": eps(nt_i, c_old),
            "eps_new_cstar": eps(nt_i, c_star),
            "lower_old": lmin - eps(nt_i, c_old),
            "lower_new": lmin - eps(nt_i, c_star),
            "cert_old": (lmin - eps(nt_i, c_old)) > 0,
            "cert_new": (lmin - eps(nt_i, c_star)) > 0,
        }

    if nt_new <= bar:
        verdict = "NT_STAR_LE_2E6_AFTER_TIGHT_WEYL"
    else:
        verdict = f"TIGHT_WEYL_C_{c_star:g}_NT_STAR_{nt_new}_STILL_OVER_2E6_BY_{over_bar:.2f}X"

    result = {
        "id": "EXP-C022-TIGHT-WEYL-GRAM",
        "cycle": 22,
        "type": "proof_bound_and_reschedule",
        "N": 16,
        "M": 3,
        "d": d,
        "hypothesis": (
            "Polarization structure gives |E_diag|<=E_T, |E_off|<=(3/2)E_T; "
            "row-sum => ||E||_2 <= ((3d-1)/2) E_T with c<3d=12"
        ),
        "method": (
            "Lemma: Gram from Q via pol.; entrywise; max-row-sum / Frobenius / "
            "d*delta; recompute nt* for C21 (M2,T0,lmin)"
        ),
        "result": {
            "bounds": {
                "c_old_crude_3d": c_old,
                "c_entry_d_times_1p5": c_entry_d,
                "c_frobenius": c_F,
                "c_row_sum": c_row,
                "c_star": c_star,
                "c_star_closed_form": "(3d-1)/2",
                "ratio_c_star_over_old": ratio_c,
            },
            "C21_inputs": {
                "lambda_min": lmin,
                "tau": tau,
                "M2": M2,
                "T0": T0,
                "R_T0": R_T0,
            },
            "nt_star_old_c12": nt_old,
            "nt_star_entry_c6": nt_entry,
            "nt_star_F": nt_F,
            "nt_star_new_cstar": nt_new,
            "ratio_nt_new_over_old": ratio_nt,
            "ratio_nt_theory_sqrt_c": ratio_nt_theory,
            "over_2e6_factor_new": over_bar,
            "lower_at_2e6_old": lower_old_2e6,
            "lower_at_2e6_new": lower_new_2e6,
            "replay_positive_under_declared_m4_at_2e6_new": lower_new_2e6 > 0,
            "practical_table": practical,
            "G5_informational": {
                "d": d5,
                "c_old": c5_old,
                "c_row": c5_row,
                "c_F": c5_F,
                "note": "would replace 9 E_W by 4 E_W on G5 stack",
            },
            "verdict": verdict,
        },
        "exactness": "proved_under_E_T_bound_on_polarization_W; C21_M2_declared",
        "authority": "None",
        "notes": (
            "Finite Gram enclosure only. c*=5.5 < 12 is proved structure; "
            "nt* still >> 2e6 at residual-floor lmin. Not RH."
        ),
    }

    out = Path(__file__).resolve().parent / "exp_c022_tight_weyl_gram_result.json"
    out.write_text(json.dumps(result, indent=2), encoding="utf-8")
    print(json.dumps(result["result"] | {"out": str(out)}, indent=2), flush=True)


if __name__ == "__main__":
    main()
