#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""Scale W_10 up the precision ladder (for fun): how many digits can Python hold?

Warm-starts the Riemannian-Newton maximizer (d10_phase_a.mp_newton) at each dps,
reusing the previous solution as the seed (Newton converges quadratically, so a
handful of iters per level). Reports residual + wall-clock per level so we can see
where mpmath/Python tops out. Pure mpmath + numpy; imports d10_phase_a.
"""
import sys
import time
sys.path.insert(0, '.')
import d10_phase_a as m
import mpmath as mp

LADDER = [120, 250, 500, 1000, 2000, 4000, 8000, 16000]
TIME_BUDGET = 600.0   # seconds total; stop escalating if exceeded


def main():
    # seed from float64 + a low-precision mp ascent
    mp.mp.dps = 60
    bases = m.build_bases()
    cols = m.flat_cols(bases)
    Call = m.all_cols_np(bases)
    v0, f0 = m.best_float64(Call, restarts=200)
    print(f"float64 seed f = {f0:.15f}", flush=True)
    v = [mp.mpc(complex(z).real, complex(z).imag) for z in v0]
    v = m.mp_ascend(cols, v, iters=150)

    t_start = time.time()
    W = None
    for dps in LADDER:
        mp.mp.dps = dps + 25                      # guard digits
        bases = m.build_bases()
        cols = m.flat_cols(bases)
        t0 = time.time()
        v = m.mp_newton(cols, v, iters=16)        # quadratic; warm-started
        mu, resid = m.stationarity_resid(cols, v)
        W = m.mp_feas(cols, v)
        dt = time.time() - t0
        good = -int(mp.floor(mp.log10(resid))) if resid > 0 else dps
        print(f"dps={dps:6d}:  residual={mp.nstr(resid, 3):>12}  "
              f"(~{good} good digits)  time={dt:6.1f}s", flush=True)
        print(f"   W10[:90] = {mp.nstr(W, 90)}", flush=True)
        if time.time() - t_start > TIME_BUDGET:
            print(f"\n[stopped escalating: total time budget {TIME_BUDGET}s exceeded]",
                  flush=True)
            break

    # dump the full high-precision value
    print("\n=== FULL W_10 (all reliable digits at top level) ===", flush=True)
    print(mp.nstr(W, mp.mp.dps - 30), flush=True)


if __name__ == "__main__":
    main()
