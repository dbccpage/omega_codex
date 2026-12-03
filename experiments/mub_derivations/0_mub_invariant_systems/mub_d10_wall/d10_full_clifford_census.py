#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""Full single-qudit Clifford stabilizer census of the d=10 maximizer.

Upgrades the closed-form no-go from "Weyl-Heisenberg complete + Clifford broad
(30,600)" to the FULL single-qudit Clifford group. Enumerates the projective
group Cl(2) (x) Cl(5) by group closure from generators
  Cl(2) = <H, S, X, Z>            (projective order 24)
  Cl(5) = <X5, Z5, F5, S5>        (projective order 3000)
=> 24 * 3000 = 72,000 elements. For each U it tests
  unitary  fixer:  U v*       prop v*    (|<v*,Uv*>| = 1)
  antiunitary fix: U conj(v*) prop v*    (|<v*,U conj v*>| = 1)
on the maximizer v* of the d=10 canonical product triple.

The output is evidence about the stabilizer only. A nontrivial fixer corrects the
earlier trivial-stabilizer mechanism; a trivial result would still be a finite
Clifford census, not a proof that no closed form exists. Pure numpy; imports
d10_phase_a for the SAME construction + maximizer. Run:
python d10_full_clifford_census.py
"""
import sys
sys.path.insert(0, '.')
import d10_phase_a as m
import numpy as np

ROUND = 1e-5          # dedup grid; distinct Clifford elements differ by O(0.1)


def canon_key(U):
    """Canonicalize a unitary modulo global phase -> hashable rounded key.
    Phase reference = first entry (fixed scan order) with |.| > 0.1, so it is
    robust to magnitude ties (argmax is not)."""
    flat = U.reshape(-1)
    ref = 1.0 + 0.0j
    for z in flat:
        if abs(z) > 0.1:
            ref = z / abs(z)
            break
    V = U / ref
    re = np.round(V.real / ROUND).astype(np.int64)
    im = np.round(V.imag / ROUND).astype(np.int64)
    return (re.tobytes(), im.tobytes())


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
                        raise RuntimeError(
                            f"{label}: exceeded {max_order} (generators/dedup wrong)")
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
    S5 = np.diag([w ** ((j * j) % p) for j in range(p)])   # quadratic-phase shear
    return close_group([X5, Z5, F5, S5], p, 8000, "Cl(5)")


def ray_fixed(v, w):
    """unit v, w: w prop v iff |<v,w>| = 1."""
    return abs(abs(np.vdot(v, w)) - 1.0) < 1e-6


def main():
    bases = m.build_bases()
    Call = m.all_cols_np(bases)
    vstar, f0 = m.best_float64(Call, restarts=200)
    v = vstar / np.linalg.norm(vstar)
    vc = v.conj()
    print(f"maximizer f = {f0:.12f}  (expect 0.977554318...)", flush=True)

    Cq = qubit_clifford()
    Cv = quint_clifford()
    print(f"|Cl(2)| projective = {len(Cq)}  (expect 24)", flush=True)
    print(f"|Cl(5)| projective = {len(Cv)}  (expect 3000)", flush=True)
    total = len(Cq) * len(Cv)
    print(f"full single-qudit census = {total} elements (x2 unitary/antiunitary)",
          flush=True)

    uni_nontrivial = 0
    anti = 0
    for Q in Cq:
        for V in Cv:
            U = np.kron(Q, V)
            if ray_fixed(v, U @ v):
                if abs(abs(np.trace(U)) / 10.0 - 1.0) >= 1e-6:   # exclude scalar*I
                    uni_nontrivial += 1
            if ray_fixed(v, U @ vc):
                anti += 1

    print(f"\nNONTRIVIAL unitary fixers of v*:  {uni_nontrivial}", flush=True)
    print(f"antiunitary fixers of v*:         {anti}", flush=True)
    if uni_nontrivial == 0 and anti == 0:
        print("\nVERDICT: no nonscalar fixer found in the FULL single-qudit Clifford "
              "group Cl(2)(x)Cl(5) (72,000 elements, unitary + antiunitary). This "
              "would rule out this symmetry-reduction route only; it would still "
              "not prove that no closed form exists.",
              flush=True)
    else:
        print("\nVERDICT: NONTRIVIAL stabilizer FOUND -> the trivial-stabilizer "
              "claim FAILS at full-Clifford; this symmetry is a route to a closed "
              "form. The no-go must be re-scoped.", flush=True)


if __name__ == "__main__":
    main()


