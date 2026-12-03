#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""Historical Weyl-Heisenberg stabilizer probe for the d=10 maximizer.

Superseded for the current d=10 status by `d10_full_clifford_census.py`,
`d10_census_verify.py`, and `d10_symmetry_characterize.py`. This script only
searches the Weyl-Heisenberg subgroup, so a "trivial" result here is a local
subgroup statement, not the full stabilizer of v*.

In d=6 the witness was pinned not by the cycler but by a Weyl element
g = I2 (x) X3Z3 (clock-shift) that stabilizes every basis ray-wise; the witness
is a joint eigenvector of that stabilizer, which is what makes the value low
degree. We search the Weyl-Heisenberg group  {I,X,Y,Z}_qubit (x) X5^a Z5^b  for
the elements fixing the maximizer ray v* (W v* prop v*), then compute the joint
eigenspace of that stabilizer containing v*. Its dimension is the size of the
exact stationarity system -> the structural route to the closed form.
"""
import sys
sys.path.insert(0, '.')
import d10_phase_a as m
import numpy as np

D = 10
Z5 = np.exp(2j * np.pi / 5)


def weyl_elements():
    I2 = np.eye(2, dtype=complex)
    X2 = np.array([[0, 1], [1, 0]], complex)
    Y2 = np.array([[0, -1j], [1j, 0]], complex)
    Z2 = np.array([[1, 0], [0, -1]], complex)
    qub = {"I": I2, "X": X2, "Y": Y2, "Z": Z2}
    X5 = np.zeros((5, 5), complex)
    for j in range(5):
        X5[(j + 1) % 5, j] = 1
    Z5d = np.diag([Z5 ** j for j in range(5)])
    out = {}
    for qn, Q in qub.items():
        for a in range(5):
            for b in range(5):
                V = np.linalg.matrix_power(X5, a) @ np.linalg.matrix_power(Z5d, b)
                out[f"{qn}(x)X^{a}Z^{b}"] = np.kron(Q, V)
    return out


def main():
    bases = m.build_bases()
    Call = m.all_cols_np(bases)
    vstar, f0 = m.best_float64(Call, restarts=120)
    print(f"maximizer f = {f0:.12f}\n")

    W = weyl_elements()
    stab = []
    for name, U in W.items():
        if not np.allclose(U @ U.conj().T, np.eye(D), atol=1e-9):
            continue
        sym = abs(m.feas_np(Call, U @ vstar) - f0) < 1e-7
        Uv = U @ vstar
        ip = np.vdot(vstar, Uv)
        aligned = abs(abs(ip) / (np.linalg.norm(vstar) * np.linalg.norm(Uv)) - 1) < 1e-5
        if aligned:
            stab.append((name, U, ip / abs(ip) if abs(ip) > 1e-12 else 0, sym))
    print(f"Weyl-Heisenberg stabilizer of v* (W v* prop v*): {len(stab)} elements")
    for name, U, phase, sym in stab:
        print(f"  {name:14s}  eigenphase {np.angle(phase):+.5f}  f-symmetry={sym}")

    if len(stab) <= 1:
        print("\n  -> Weyl-Heisenberg subgroup stabilizer is trivial only in this"
              " historical probe. This is NOT the current full stabilizer result;"
              " use d10_full_clifford_census.py / d10_census_verify.py.")
        return

    # joint eigenspace of the stabilizer containing v*:
    # intersect the eigenspaces (for v*'s eigenphase) of the stabilizer generators.
    # Practically: build projector onto span where each stab elt acts as its phase on v*.
    basis = np.eye(D, dtype=complex)
    space = basis
    for name, U, phase, sym in stab:
        if np.allclose(U, np.eye(D), atol=1e-9):
            continue
        # keep the eigenspace of U with eigenvalue = phase
        w, V = np.linalg.eig(U)
        keep = [V[:, i] for i in range(D) if abs(w[i] - phase) < 1e-6]
        if not keep:
            continue
        Ek = np.array(keep).T
        Qk, _ = np.linalg.qr(Ek)
        # intersect current space with span(Qk): project space cols, re-orthonormalize
        proj = Qk @ (Qk.conj().T @ space)
        # columns of proj that survive
        u, s, vh = np.linalg.svd(proj)
        r = int(np.sum(s > 1 - 1e-6))
        space = u[:, :r]
    dim = space.shape[1]
    frac = (np.linalg.norm(space.conj().T @ vstar)) ** 2 / np.linalg.norm(vstar) ** 2
    print(f"\n  joint eigenspace of stabilizer (v*'s phases): dim {dim}, "
          f"contains {frac:.10f} of v*")
    if dim <= 4:
        print("  -> SMALL: the exact stationarity restricted here is a closed-form"
              " candidate (the structural route, no PSLQ).")


if __name__ == "__main__":
    main()
