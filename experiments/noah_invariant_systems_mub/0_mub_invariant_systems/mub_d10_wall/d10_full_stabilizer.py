#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""Full stabilizer of the d=10 maximizer: unitary AND antiunitary.

The maximizer profile shows bases 0,2 sharing one profile (a 2+1 democracy),
which forces an order-2 symmetry of v* swapping bases 0<->2 and fixing basis 1.
The unitary Weyl-Heisenberg stabilizer is trivial, so this symmetry is most
likely ANTIUNITARY (conjugation o U). We search:
  unitary fix:      U v* prop v*
  antiunitary fix:  U conj(v*) prop v*   (K = conj o U)
over Weyl-Heisenberg x {cycler powers}. If an antiunitary fixes v*, v* lives in
its real (fixed) locus -> a real-structure reduction = the route to the value.
"""
import sys
sys.path.insert(0, '.')
import d10_phase_a as m
import numpy as np

D = 10
Z5 = np.exp(2j * np.pi / 5)


def weyl_and_cyclers():
    I2 = np.eye(2, dtype=complex)
    X2 = np.array([[0, 1], [1, 0]], complex)
    Y2 = np.array([[0, -1j], [1j, 0]], complex)
    Z2 = np.array([[1, 0], [0, -1]], complex)
    C = 0.5 * np.eye(2) - 0.5j * (X2 + Y2 + Z2)        # 120-cycler
    qub = {"I": I2, "X": X2, "Y": Y2, "Z": Z2, "C": C, "Ci": C.conj().T}
    X5 = np.zeros((5, 5), complex)
    for j in range(5):
        X5[(j + 1) % 5, j] = 1
    Z5d = np.diag([Z5 ** j for j in range(5)])
    F5 = np.array([[Z5 ** ((j * k) % 5) for k in range(5)] for j in range(5)],
                  complex) / np.sqrt(5)
    S5 = np.diag([Z5 ** ((j * j) % 5) for j in range(5)])
    quint = {}
    for a in range(5):
        for b in range(5):
            quint[f"X^{a}Z^{b}"] = (np.linalg.matrix_power(X5, a)
                                    @ np.linalg.matrix_power(Z5d, b))
    quint["F5"] = F5
    quint["S5"] = S5
    quint["S5F5"] = S5 @ F5
    quint["F5S5"] = F5 @ S5
    out = {}
    for qn, Q in qub.items():
        for vn, V in quint.items():
            out[f"{qn}(x){vn}"] = np.kron(Q, V)
    return out


def main():
    bases = m.build_bases()
    Call = m.all_cols_np(bases)
    vstar, f0 = m.best_float64(Call, restarts=150)
    print(f"maximizer f = {f0:.12f}\n")
    n = np.linalg.norm(vstar)
    vc = vstar.conj()

    elems = weyl_and_cyclers()
    uni, anti = [], []
    for name, U in elems.items():
        if not np.allclose(U @ U.conj().T, np.eye(D), atol=1e-9):
            continue
        sym = abs(m.feas_np(Call, U @ vstar) - f0) < 1e-7
        if not sym:
            continue
        Uv = U @ vstar
        if abs(abs(np.vdot(vstar, Uv)) / (n * np.linalg.norm(Uv)) - 1) < 1e-5:
            uni.append(name)
        Ucv = U @ vc
        if abs(abs(np.vdot(vstar, Ucv)) / (n * np.linalg.norm(Ucv)) - 1) < 1e-5:
            anti.append(name)
    print(f"f-symmetries that FIX v* (unitary): {uni}")
    print(f"f-symmetries that FIX v* (antiunitary conj o U): {anti}")

    if anti:
        # take an antiunitary fixer K = conj o U: K v* = phase * v*.
        name = anti[0]
        U = elems[name]
        Ucv = U @ vc
        phase = np.vdot(vstar, Ucv) / abs(np.vdot(vstar, Ucv))
        # real locus of K: vectors w with U conj(w) = phase * w.  Gauge w by a
        # global phase so that the fixed locus is a real-linear subspace; its
        # real dimension is the number of free real parameters of the maximizer.
        # Build the real-linear operator T(w) = phase^{-1} U conj(w); fixed space
        # = ker(T - I) over R. Represent on R^{2D}.
        def realmat():
            M = np.zeros((2 * D, 2 * D))
            for k in range(D):
                e = np.zeros(D, complex); e[k] = 1
                t = (1 / phase) * (U @ e.conj())
                M[:D, k] = t.real; M[D:, k] = t.imag
                e2 = np.zeros(D, complex); e2[k] = 1j
                t2 = (1 / phase) * (U @ e2.conj())
                M[:D, D + k] = t2.real; M[D:, D + k] = t2.imag
            return M
        T = realmat()
        w = np.linalg.eigvals(T - np.eye(2 * D))
        nullity = int(np.sum(np.abs(w) < 1e-7))
        print(f"\n  antiunitary fixer {name}: real fixed-locus dimension = {nullity}"
              f"  (of {2*D} real dims; phase gauge removes 1)")
        print(f"  => maximizer pinned to ~{nullity-1} real DOF after phase gauge.")
        print("  Combined with the cycler 3-orbit + sphere, this is the exact"
              " system size for the value (structural, not PSLQ).")
    else:
        print("\n  no antiunitary fixer in this set either -> the maximizer's only"
              " symmetry may be a stabilizer outside the searched group.")


if __name__ == "__main__":
    main()
