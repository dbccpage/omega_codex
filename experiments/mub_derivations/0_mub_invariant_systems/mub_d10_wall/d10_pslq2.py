#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""d=10 wall: aggressive PSLQ strike #2.

Phase-A run missed because (a) coeff bounds were tiny at high degree and
(b) the radical menu lacked the PENTAGON radicals sqrt(10 +- 2 sqrt5) that the
C^5 / zeta_5 structure forces. This regenerates the maximizer to high precision
and runs minpoly PSLQ to degree 16 with precision-scaled coeff bounds, plus
field-linear and quadratic-over-field fits over a pentagon-aware radical basis.
Every hit is plug-back verified.
"""
import sys
sys.path.insert(0, '.')
import d10_phase_a as m
import mpmath as mp

mp.mp.dps = 430
D = 10


def regenerate():
    b = m.build_bases()
    cols = m.flat_cols(b)
    Call = m.all_cols_np(b)
    v0, _ = m.best_float64(Call, restarts=60)
    v = [mp.mpc(complex(z).real, complex(z).imag) for z in v0]
    v = m.mp_ascend(cols, v, iters=150)
    v = m.mp_newton(cols, v, iters=12)
    mu, r = m.stationarity_resid(cols, v)
    W = m.mp_feas(cols, v)
    # Schmidt 2x2 reduced density of the 2x5 reshape
    G = mp.zeros(2, 2)
    for a in range(2):
        for bb in range(2):
            G[a, bb] = sum((v[a * 5 + c] * v[bb * 5 + c].conjugate()
                            for c in range(5)), mp.mpc(0))
    tr = (G[0, 0] + G[1, 1]).real
    det = (G[0, 0] * G[1, 1] - G[0, 1] * G[1, 0]).real
    disc = tr * tr - 4 * det
    lam_plus = (tr + mp.sqrt(disc)) / 2
    return W, mu, det, disc, lam_plus, r


def verify(rel, basis):
    s = sum((mp.mpf(int(c)) * b for c, b in zip(rel, basis)), mp.mpf(0))
    return abs(s)


def minpoly(x, degs):
    for d in degs:
        mc = 10 ** min((mp.mp.dps - 40) // (d + 1), 95)
        basis = [x ** k for k in range(d + 1)]
        rel = mp.pslq(basis, tol=mp.mpf(10) ** (-(mp.mp.dps - 50)),
                      maxcoeff=mc, maxsteps=10 ** 6)
        if rel and rel[-1] != 0:
            res = verify(rel, basis)
            if res < mp.mpf(10) ** (-(mp.mp.dps - 60)):
                print(f"  HIT minpoly deg{d} (maxcoeff 1e{len(str(mc))-1}, "
                      f"plugback {mp.nstr(res,3)}): {rel}")
                return ("minpoly", d, [int(c) for c in rel])
    return None


def linfit(x, names, vals, mc):
    basis = [x] + vals
    rel = mp.pslq(basis, tol=mp.mpf(10) ** (-(mp.mp.dps - 50)),
                  maxcoeff=mc, maxsteps=10 ** 6)
    if rel and rel[0] != 0:
        res = verify(rel, basis)
        if res < mp.mpf(10) ** (-(mp.mp.dps - 60)):
            terms = list(zip(["x"] + names, [int(c) for c in rel]))
            print(f"  HIT linear (plugback {mp.nstr(res,3)}): {terms}")
            return ("linear", terms)
    return None


def quadfit(x, fname, fval, mc):
    basis = [x * x, x, mp.mpf(1), fval * x * x, fval * x, fval]
    rel = mp.pslq(basis, tol=mp.mpf(10) ** (-(mp.mp.dps - 50)),
                  maxcoeff=mc, maxsteps=10 ** 6)
    if rel and (rel[0] != 0 or rel[3] != 0):
        res = verify(rel, basis)
        if res < mp.mpf(10) ** (-(mp.mp.dps - 60)):
            print(f"  HIT quad over {fname} (plugback {mp.nstr(res,3)}): "
                  f"{[int(c) for c in rel]}")
            return ("quad_over", fname, [int(c) for c in rel])
    return None


def main():
    W, mu, det, disc, lam_plus, r = regenerate()
    print(f"=== PSLQ strike #2 (dps={mp.mp.dps}) ===")
    print(f"stationarity residual = {mp.nstr(r, 3)}")
    print(f"W   = {mp.nstr(W, 55)}")
    print(f"det rho (lam+ lam-) = {mp.nstr(det, 55)}")
    print(f"schmidt disc (1-4det) = {mp.nstr(disc, 55)}")

    r5 = mp.sqrt(5)
    rad_names = ["1", "s2", "s5", "s10",
                 "s(10+2s5)", "s(10-2s5)", "s(5+2s5)", "s(5-2s5)",
                 "phi", "s2*s5", "s2*s(10+2s5)"]
    rad_vals = [mp.mpf(1), mp.sqrt(2), r5, mp.sqrt(10),
                mp.sqrt(10 + 2 * r5), mp.sqrt(10 - 2 * r5),
                mp.sqrt(5 + 2 * r5), mp.sqrt(5 - 2 * r5),
                (1 + r5) / 2, mp.sqrt(2) * r5, mp.sqrt(2) * mp.sqrt(10 + 2 * r5)]
    fields = [("sqrt5", r5), ("sqrt2", mp.sqrt(2)), ("sqrt10", mp.sqrt(10)),
              ("s(10+2s5)", mp.sqrt(10 + 2 * r5)),
              ("s(10-2s5)", mp.sqrt(10 - 2 * r5))]

    targets = {"W": W, "one_minus_W": 1 - W, "mu": mu,
               "schmidt_det": det, "schmidt_disc": disc, "lam_plus": lam_plus}
    found = {}
    for nm, x in targets.items():
        print(f"\n--- {nm} = {mp.nstr(x, 45)}")
        hit = (minpoly(x, [2, 3, 4, 5, 6, 8, 10, 12, 16])
               or linfit(x, rad_names, rad_vals, 10 ** 30)
               or next((q for f, fv in fields
                        if (q := quadfit(x, f, fv, 10 ** 25))), None))
        found[nm] = hit
        if not hit:
            print("  (no relation on this menu)")
    print("\n=== HITS ===")
    for nm, h in found.items():
        print(f"  {nm}: {h}")


if __name__ == "__main__":
    main()
