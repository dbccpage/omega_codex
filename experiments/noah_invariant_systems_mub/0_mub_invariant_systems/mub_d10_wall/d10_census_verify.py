#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""Decisive check of the full-Clifford census antiunitary hit, HIGH-PRECISION v*.

The first census located v* with best_float64 only -- the soft Hessian mode
(noted in the original hunt) leaves float64 ascent accurate to ~1e-5..1e-6, so a
fixer test at tol 1e-6 can FALSE-POSITIVE. Here we polish v* with the mp
ascent+Newton pipeline (residual << 1e-40), downcast to float64, and re-test all
72,000 Cl(2)(x)Cl(5) elements (unitary + antiunitary) at tol 1e-9. A genuine
Clifford symmetry aligns to ~1e-15 (float64 floor); a soft near-miss fails 1e-9.
Survivors are identified and their alignment printed exactly.
"""
import sys
sys.path.insert(0, '.')
import d10_phase_a as m
import mpmath as mp
import numpy as np

mp.mp.dps = 60          # override the import's 400 for speed; ~60-digit v* is ample
ROUND = 1e-5


def canon_key(U):
    flat = U.reshape(-1)
    ref = 1.0 + 0.0j
    for z in flat:
        if abs(z) > 0.1:
            ref = z / abs(z)
            break
    V = U / ref
    return (np.round(V.real / ROUND).astype(np.int64).tobytes(),
            np.round(V.imag / ROUND).astype(np.int64).tobytes())


def close_group(gens, dim, max_order, label):
    I = np.eye(dim, dtype=complex)
    seen = {canon_key(I): I}
    frontier = [I]
    while frontier:
        nf = []
        for A in frontier:
            for g in gens:
                B = A @ g
                k = canon_key(B)
                if k not in seen:
                    seen[k] = B
                    nf.append(B)
                    if len(seen) > max_order:
                        raise RuntimeError(f"{label}: exceeded {max_order}")
        frontier = nf
    return list(seen.values())


def qubit_clifford():
    s2 = 1 / np.sqrt(2)
    H = np.array([[s2, s2], [s2, -s2]], complex)
    S = np.array([[1, 0], [0, 1j]], complex)
    X = np.array([[0, 1], [1, 0]], complex)
    Z = np.array([[1, 0], [0, -1]], complex)
    return close_group([H, S, X, Z], 2, 200, "Cl(2)")


def quint_clifford():
    p = 5
    w = np.exp(2j * np.pi / p)
    X5 = np.zeros((p, p), complex)
    for j in range(p):
        X5[(j + 1) % p, j] = 1
    Z5 = np.diag([w ** j for j in range(p)])
    F5 = np.array([[w ** ((j * k) % p) for k in range(p)]
                   for j in range(p)], complex) / np.sqrt(p)
    S5 = np.diag([w ** ((j * j) % p) for j in range(p)])
    return close_group([X5, Z5, F5, S5], p, 8000, "Cl(5)")


def hi_prec_vstar():
    bases = m.build_bases()
    cols = m.flat_cols(bases)
    Call = m.all_cols_np(bases)
    v0, f0 = m.best_float64(Call, restarts=200)
    v = [mp.mpc(complex(z).real, complex(z).imag) for z in v0]
    v = m.mp_ascend(cols, v, iters=150)
    v = m.mp_newton(cols, v, iters=10)
    mu, resid = m.stationarity_resid(cols, v)
    vnp = np.array([complex(z) for z in v], dtype=complex)
    return vnp / np.linalg.norm(vnp), float(m.mp_feas(cols, v)), resid


def main():
    v, f0, resid = hi_prec_vstar()
    print(f"hi-prec maximizer f = {f0:.15f}", flush=True)
    print(f"stationarity residual = {mp.nstr(resid, 4)}  (v* now exact to ~dps)", flush=True)
    vc = v.conj()

    Cq = qubit_clifford()
    Cv = quint_clifford()
    print(f"|Cl(2)|={len(Cq)} |Cl(5)|={len(Cv)} total={len(Cq) * len(Cv)}", flush=True)

    TOL = 1e-9
    uni, anti = [], []
    for iq, Q in enumerate(Cq):
        for iv, V in enumerate(Cv):
            U = np.kron(Q, V)
            au = abs(np.vdot(v, U @ v))
            if abs(au - 1) < TOL and abs(abs(np.trace(U)) / 10 - 1) >= 1e-6:
                uni.append((iq, iv, au))
            aa = abs(np.vdot(v, U @ vc))
            if abs(aa - 1) < TOL:
                anti.append((iq, iv, aa))

    print(f"\nnontrivial unitary fixers (tol {TOL}): {len(uni)}", flush=True)
    print(f"antiunitary fixers (tol {TOL}): {len(anti)}", flush=True)
    for iq, iv, aa in anti[:12]:
        U = np.kron(Cq[iq], Cv[iv])
        scalar = abs(abs(np.trace(U)) / 10 - 1) < 1e-6
        print(f"  Cl(2)[{iq}] (x) Cl(5)[{iv}]: |<v,U conj v>| = {aa:.15f}"
              f"   {'(U ~ scalar I => plain conjugation)' if scalar else '(genuine nonscalar Clifford)'}",
              flush=True)

    if len(anti) == 0:
        print("\nDECISIVE: with a high-precision v*, NO antiunitary fixer survives at 1e-9.\n"
              "  => the census's '1 antiunitary' was a float64-v* tolerance artifact;\n"
              "     the email's trivial-stabilizer claim STANDS at full single-qudit Clifford.",
              flush=True)
    else:
        print("\nDECISIVE: an antiunitary fixer SURVIVES at high precision (~1e-15 floor).\n"
              "  => REAL symmetry. The trivial-stabilizer claim is INCOMPLETE; this\n"
              "     antiunitary real-structure symmetry is an exact-elimination lead,\n"
              "     not by itself a closed-form proof.",
              flush=True)


if __name__ == "__main__":
    main()

