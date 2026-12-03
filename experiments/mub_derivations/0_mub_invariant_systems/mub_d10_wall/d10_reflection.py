#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""Historical broad stabilizer search for the d=10 maximizer.

Superseded for the current d=10 status by `d10_full_clifford_census.py` and
`d10_census_verify.py`, which close the full projective `Cl(2) x Cl(5)` census
at 72,000 elements and find one antiunitary Clifford fixer. This script used a
broad quint subset and should not be cited as the current full-stabilizer
authority.

It searches the FULL single-qubit Clifford group (24) tensor a
broad quint Clifford set, unitary AND antiunitary, testing which elements both
(a) are symmetries of f and (b) fix the maximizer ray v*. Settles whether the
2+1 profile symmetry is realized by ANY Clifford fixing v* (a real-locus
reduction = a path to the value) inside this historical search set.
"""
import sys
sys.path.insert(0, '.')
import d10_phase_a as m
import numpy as np

D = 10
Z5 = np.exp(2j * np.pi / 5)


def qubit_cliffords():
    H = np.array([[1, 1], [1, -1]], complex) / np.sqrt(2)
    S = np.array([[1, 0], [0, 1j]], complex)
    gens = [H, S]
    seen = {}
    frontier = [np.eye(2, dtype=complex)]

    def key(U):                          # canonical key mod global phase
        v = U.reshape(-1)
        i = int(np.argmax(np.abs(v)))
        v = v / (v[i] / abs(v[i]))
        return tuple(np.round(v, 6))
    seen[key(np.eye(2, dtype=complex))] = np.eye(2, dtype=complex)
    while frontier:
        U = frontier.pop()
        for g in gens:
            for W in (g @ U, U @ g):
                k = key(W)
                if k not in seen:
                    seen[k] = W
                    frontier.append(W)
        if len(seen) > 50:
            break
    return list(seen.values())


def quint_set():
    X5 = np.zeros((5, 5), complex)
    for j in range(5):
        X5[(j + 1) % 5, j] = 1
    Z5d = np.diag([Z5 ** j for j in range(5)])
    F5 = np.array([[Z5 ** ((j * k) % 5) for k in range(5)] for j in range(5)],
                  complex) / np.sqrt(5)
    S5 = np.diag([Z5 ** ((j * j) % 5) for j in range(5)])
    base = []
    for a in range(5):
        for b in range(5):
            base.append(np.linalg.matrix_power(X5, a) @ np.linalg.matrix_power(Z5d, b))
    words = [np.eye(5, dtype=complex), F5, F5 @ F5, F5 @ F5 @ F5, S5, S5 @ S5,
             F5 @ S5, S5 @ F5, F5 @ S5 @ F5, S5 @ F5 @ S5, S5 @ S5 @ F5,
             F5 @ S5 @ S5]
    out = []
    for w in words:
        for b in base:
            out.append(w @ b)
    return out


def main():
    bases = m.build_bases()
    Call = m.all_cols_np(bases)
    vstar, f0 = m.best_float64(Call, restarts=150)
    print(f"maximizer f = {f0:.12f}")
    n = np.linalg.norm(vstar)
    vc = vstar.conj()

    QC = qubit_cliffords()
    QV = quint_set()
    print(f"searching {len(QC)} qubit Cliffords x {len(QV)} quint elements "
          f"x 2 (uni/anti) = {len(QC)*len(QV)*2} candidates")

    uni_fix, anti_fix = [], []
    for C in QC:
        for V in QV:
            U = np.kron(C, V)
            if not np.allclose(U @ U.conj().T, np.eye(D), atol=1e-9):
                continue
            if abs(m.feas_np(Call, U @ vstar) - f0) > 1e-7:
                continue                              # not a symmetry
            Uv = U @ vstar
            if abs(abs(np.vdot(vstar, Uv)) / (n * np.linalg.norm(Uv)) - 1) < 1e-5:
                if not np.allclose(U, np.eye(D), atol=1e-6):
                    uni_fix.append(U)
            Ucv = U @ vc
            if abs(abs(np.vdot(vstar, Ucv)) / (n * np.linalg.norm(Ucv)) - 1) < 1e-5:
                anti_fix.append(U)

    print(f"\nnontrivial UNITARY symmetries fixing v*: {len(uni_fix)}")
    print(f"ANTIUNITARY symmetries fixing v*: {len(anti_fix)}")

    if anti_fix:
        U = anti_fix[0]
        Ucv = U @ vc
        ph = np.vdot(vstar, Ucv) / abs(np.vdot(vstar, Ucv))
        # real fixed-locus dimension of K = conj o U scaled by phase
        M = np.zeros((2 * D, 2 * D))
        for k in range(D):
            for re in (1, 1j):
                e = np.zeros(D, complex); e[k] = re
                t = (1 / ph) * (U @ e.conj())
                col = 0 if re == 1 else D
                M[:D, col + k] = t.real
                M[D:, col + k] = t.imag
        w = np.linalg.eigvals(M - np.eye(2 * D))
        nullity = int(np.sum(np.abs(w) < 1e-7))
        print(f"  antiunitary fixer found -> real fixed-locus dim {nullity} "
              f"(of {2*D}); v* pinned to ~{nullity-1} real DOF after phase.")
        print("  => RE-PSLQ on this real locus is the next strike (degree should drop).")
    elif uni_fix:
        print("  nontrivial unitary stabilizer exists; build its joint eigenspace.")
    else:
        print("\n  HISTORICAL VERDICT ONLY: no fixer found in this broad subset.")
        print("  This is superseded by d10_full_clifford_census.py, which closes")
        print("  Cl(2) x Cl(5) and finds one antiunitary Clifford fixer.")


if __name__ == "__main__":
    main()
