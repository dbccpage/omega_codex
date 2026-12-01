#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""Characterize the antiunitary Clifford symmetry that fixes the d=10 maximizer.

The full-Clifford census + high-precision verify found ONE antiunitary fixer
K = conj o U, U in Cl(2)(x)Cl(5), with |<v*, U conj v*>| = 1 to float64 floor.
This script captures that U and reports:
  * the unitary order of M = U conj(U)  (so K has antiunitary order 2*ord or ord);
  * the qubit factor Q (identified among the 24 Cl(2) elements) and quint factor V;
  * the REAL fixed-locus dimension of K (nullity of (T - I) over R^20, where
    T(w) = ph^{-1} U conj(w), ph the eigenphase on v*). After the global-phase
    gauge (-1) this is the number of real DOF the maximizer is pinned to; the
    generic value is 2D-2 = 18, so a small number = a strong reduction = a real
    route to the closed form.
Pure numpy; imports d10_phase_a for the SAME construction + maximizer.
"""
import sys
sys.path.insert(0, '.')
import d10_phase_a as m
import mpmath as mp
import numpy as np

mp.mp.dps = 60
ROUND = 1e-5
D = 10


def canon_key(U):
    flat = U.reshape(-1)
    ref = 1.0 + 0.0j
    for z in flat:
        if abs(z) > 0.1:
            ref = z / abs(z); break
    V = U / ref
    return (np.round(V.real / ROUND).astype(np.int64).tobytes(),
            np.round(V.imag / ROUND).astype(np.int64).tobytes())


def close_group(gens, dim, max_order):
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
                    seen[k] = B; nf.append(B)
                    if len(seen) > max_order:
                        raise RuntimeError("group too big")
        frontier = nf
    return list(seen.values())


def qubit_clifford():
    s2 = 1 / np.sqrt(2)
    H = np.array([[s2, s2], [s2, -s2]], complex)
    S = np.array([[1, 0], [0, 1j]], complex)
    X = np.array([[0, 1], [1, 0]], complex)
    Z = np.array([[1, 0], [0, -1]], complex)
    g = {"H": H, "S": S, "X": X, "Z": Z}
    grp = close_group([H, S, X, Z], 2, 200)
    return grp, g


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
    return close_group([X5, Z5, F5, S5], p, 8000)


def hi_prec_vstar():
    bases = m.build_bases()
    cols = m.flat_cols(bases)
    Call = m.all_cols_np(bases)
    v0, _ = m.best_float64(Call, restarts=200)
    v = [mp.mpc(complex(z).real, complex(z).imag) for z in v0]
    v = m.mp_ascend(cols, v, iters=150)
    v = m.mp_newton(cols, v, iters=10)
    return np.array([complex(z) for z in v], dtype=complex)


def unitary_order(M, maxk=200):
    P = np.eye(M.shape[0], dtype=complex)
    for k in range(1, maxk + 1):
        P = P @ M
        # P proportional to I ?
        if abs(abs(np.trace(P)) / M.shape[0] - 1) < 1e-7:
            return k
    return None


def real_locus_dim(U, v):
    """nullity over R of (T - I), T(w) = ph^{-1} U conj(w), ph = K's eigenphase."""
    Ucv = U @ v.conj()
    ph = np.vdot(v, Ucv)
    ph = ph / abs(ph)
    M = np.zeros((2 * D, 2 * D))
    for k in range(D):
        e = np.zeros(D, complex); e[k] = 1
        t = (1 / ph) * (U @ e.conj())
        M[:D, k] = t.real; M[D:, k] = t.imag
        e2 = np.zeros(D, complex); e2[k] = 1j
        t2 = (1 / ph) * (U @ e2.conj())
        M[:D, D + k] = t2.real; M[D:, D + k] = t2.imag
    w = np.linalg.eigvals(M - np.eye(2 * D))
    return int(np.sum(np.abs(w) < 1e-7))


def identify_qubit(Q, gens):
    """Best-effort: name Q as a short word in {H,S,X,Z} by matching the group."""
    names = {}
    I = np.eye(2, dtype=complex)
    base = {"I": I, **gens}
    # search words up to length 3
    import itertools
    keys = list(base)
    for L in range(0, 4):
        for combo in itertools.product(keys, repeat=L):
            M2 = I.copy()
            for c in combo:
                M2 = M2 @ base[c]
            if abs(abs(np.vdot(Q.reshape(-1), M2.reshape(-1))) / 2 - 1) < 1e-6:
                return "".join(combo) if combo else "I"
    return "(len>3 word)"


def main():
    v = hi_prec_vstar()
    v = v / np.linalg.norm(v)
    vc = v.conj()
    Cq, qgens = qubit_clifford()
    Cv = quint_clifford()
    print(f"|Cl(2)|={len(Cq)} |Cl(5)|={len(Cv)}", flush=True)

    found = []
    for Q in Cq:
        for V in Cv:
            U = np.kron(Q, V)
            if abs(abs(np.vdot(v, U @ vc)) - 1) < 1e-9:
                found.append((Q, V, U))
    print(f"antiunitary fixers: {len(found)}\n", flush=True)

    for idx, (Q, V, U) in enumerate(found):
        align = abs(np.vdot(v, U @ vc))
        M = U @ U.conj()                 # K^2 = U conj(U)
        ordM = unitary_order(M)
        rdim = real_locus_dim(U, v)
        qname = identify_qubit(Q, qgens)
        scalarV = abs(abs(np.trace(V)) / 5 - 1) < 1e-6
        print(f"fixer #{idx}: |<v,U conj v>| = {align:.15f}", flush=True)
        print(f"  qubit factor Q = {qname}", flush=True)
        print(f"  quint factor V: scalar? {scalarV};  |tr V| = {abs(np.trace(V)):.6f}", flush=True)
        print(f"  K^2 = U conj(U) unitary order = {ordM}"
              f"  (=> antiunitary symmetry of order ~{2*ordM if ordM else '?'})", flush=True)
        print(f"  REAL fixed-locus dimension = {rdim} of {2*D}"
              f"  (generic max for a maximizer ray = {2*D-2}=18;"
              f" minus 1 phase gauge => v* pinned to ~{rdim-1} real DOF)", flush=True)
        if rdim - 1 <= 10:
            print(f"  => REAL-STRUCTURE reduction: v* lives in a {rdim-1}-real-DOF locus."
                  f" This is a concrete route for exact elimination, not by itself"
                  f" a proof of a low-degree closed form.", flush=True)
        else:
            print(f"  => WEAK reduction: locus nearly generic; symmetry real but"
                  f" not obviously enough to crack the closed form alone.", flush=True)


if __name__ == "__main__":
    main()

