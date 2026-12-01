#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""Step 9 (operator/operad/symmetry) for the d=10 wall, done structurally.

NOT a PSLQ rig. We find the actual symmetry group of the canonical triple's
feasibility functional f -- the Clifford operators U with f(U v) = f(v) -- by
searching the natural Clifford candidate set: qubit 120-degree cyclers (C) tensor
quint metaplectic quadratic-phase kernels (V[x,y] = zeta5^{a x^2 + b x y + c y^2}
and diagonal shears). Then we eigendecompose each symmetry, project the numeric
maximizer v* onto its eigenspaces, and report the eigenspace that carries v*.
That eigenspace is where the EXACT stationarity system lives -- the structural
route to the closed form (cf. Noah's d=6 cycler eigenspace E).
"""
import sys
sys.path.insert(0, '.')
import d10_phase_a as m
import numpy as np

D = 10
Z5 = np.exp(2j * np.pi / 5)


def qubit_cyclers():
    """120-degree rotation about (1,1,1) on the Bloch sphere: cycles Z->X->Y."""
    sx = np.array([[0, 1], [1, 0]], complex)
    sy = np.array([[0, -1j], [1j, 0]], complex)
    sz = np.array([[1, 0], [0, -1]], complex)
    C = 0.5 * np.eye(2) - 0.5j * (sx + sy + sz)      # cos60 I - i sin60 (n.sigma)
    return {"C120": C, "C120inv": C.conj().T}


def quint_kernels():
    """Metaplectic quadratic-phase kernels V[x,y] = zeta5^{a x^2+b xy+c y^2}/sqrt5
    plus diagonal shears diag(zeta5^{d j^2 + e j}). Finite Clifford candidate set."""
    out = {}
    s5 = 1 / np.sqrt(5)
    for a in range(5):
        for b in range(5):
            for c in range(5):
                V = np.array([[Z5 ** ((a * x * x + b * x * y + c * y * y) % 5) * s5
                               for y in range(5)] for x in range(5)], complex)
                out[f"K[{a},{b},{c}]"] = V
    for d in range(5):
        for e in range(5):
            out[f"D[{d},{e}]"] = np.diag(
                [Z5 ** ((d * j * j + e * j) % 5) for j in range(5)])
    return out


def is_symmetry(Call, U, trials=6, tol=1e-9):
    rng = np.random.default_rng(7)
    for _ in range(trials):
        v = rng.standard_normal(D) + 1j * rng.standard_normal(D)
        if abs(m.feas_np(Call, U @ v) - m.feas_np(Call, v)) > tol:
            return False
    return True


def eigenspaces(U, tol=1e-7):
    w, V = np.linalg.eig(U)
    order = np.argsort(np.angle(w))
    w, V = w[order], V[:, order]
    groups = []
    for i in range(len(w)):
        placed = False
        for g in groups:
            if abs(w[i] - g["eig"]) < tol:
                g["cols"].append(V[:, i])
                placed = True
                break
        if not placed:
            groups.append({"eig": w[i], "cols": [V[:, i]]})
    return groups


def main():
    bases = m.build_bases()
    Call = m.all_cols_np(bases)
    vstar, f0 = m.best_float64(Call, restarts=80)
    print(f"maximizer f = {f0:.12f}")

    Cs, Vs = qubit_cyclers(), quint_kernels()
    syms = []
    for cn, C in Cs.items():
        for vn, V in Vs.items():
            U = np.kron(C, V)
            # must be (projectively) unitary
            if not np.allclose(U @ U.conj().T, np.eye(D), atol=1e-9):
                continue
            if is_symmetry(Call, U):
                # order of U (up to global phase) and whether v* is an eigenvector
                Uv = U @ vstar
                ov = abs(np.vdot(vstar, Uv)) / (np.linalg.norm(vstar) * np.linalg.norm(Uv))
                syms.append((f"{cn} (x) {vn}", U, ov))
    print(f"\nfound {len(syms)} Clifford symmetries U with f(Uv)=f(v)")
    # report the orders + v* alignment
    fixed = [s for s in syms if s[2] > 1 - 1e-6]
    print(f"of these, {len(fixed)} fix the maximizer ray (U v* prop v*)")

    # pick a symmetry that fixes v* and is non-trivial; analyze its eigenspaces
    best = None
    for name, U, ov in syms:
        if ov > 1 - 1e-6 and not np.allclose(U, np.eye(D), atol=1e-6):
            best = (name, U, ov)
            break
    if best is None and syms:
        best = max(syms, key=lambda s: s[2])
    if best is None:
        print("no nontrivial Clifford symmetry found in this candidate set")
        return
    name, U, ov = best
    print(f"\nanalyzing symmetry: {name}  (|<v*,Uv*>|={ov:.10f})")
    # order
    P = U.copy()
    order = 1
    while order < 60 and not np.allclose(P / P[np.unravel_index(np.argmax(np.abs(P)), P.shape)],
                                          np.eye(D) / 1, atol=1e-6):
        # compare P to a scalar multiple of I
        scal = P[0, 0]
        if abs(scal) > 1e-9 and np.allclose(P, scal * np.eye(D), atol=1e-7):
            break
        P = P @ U
        order += 1
    print(f"  U^{order} ~ scalar*I  (projective order ~ {order})")
    groups = eigenspaces(U)
    print(f"  eigenspaces ({len(groups)} distinct eigenvalues):")
    for g in groups:
        B = np.array(g["cols"]).T            # D x dim
        Q, _ = np.linalg.qr(B)
        proj = Q @ (Q.conj().T @ vstar)
        frac = (np.linalg.norm(proj) / np.linalg.norm(vstar)) ** 2
        ang = np.angle(g["eig"])
        print(f"    eig e^(i*{ang:+.5f})  dim {len(g['cols'])}  "
              f"|P_E v*|^2 = {frac:.10f}")


if __name__ == "__main__":
    main()
