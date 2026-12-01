#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""Phase A of the d=10 MUB wall closed-form attack.

Reproduces Noah Erlwein's d=10 canonical-triple maximizer
(Z2(x)Z5, X2(x)Q0, Y2(x)Q1), lifts it to high precision by self-consistent-field
(SCF) iteration on the stationarity map  v <- top eigenvector of A_v,
A_v = sum_j (p_j - 1/10) P_j, then runs PSLQ with a LARGER / predicted menu than
the original hunt (which capped at degree 8, tiny coeffs, 60 digits, field
{sqrt2,sqrt5,sqrt10} -- a documented clean miss).

New angles here:
  * 400-digit precision by default (vs his 60; override with
    D10_PHASE_A_DPS) -> PSLQ reaches higher degree;
  * minpoly degree up to 16 (the construction field Q(zeta_40) has degree 16);
  * the Schmidt discriminant (lam+ - lam-)^2 = 1 - 4 lam+ lam- as a low-degree
    foothold he never isolated;
  * field-linear fits over a wider radical menu.

Pure mpmath + numpy. No repo code. Run: python d10_phase_a.py
"""

import json
import os
from pathlib import Path
import numpy as np
import mpmath as mp

D = 10
DPS = int(os.environ.get("D10_PHASE_A_DPS", "400"))
OUT_PATH = Path(os.environ.get("D10_PHASE_A_OUT", "out/d10_phase_a.json"))
mp.mp.dps = DPS

# Noah's 50-digit anchors (d10-wall-closed-form-hunt-2026-06-11.json) for sanity.
NOAH = {
    "W": "0.977554318518754902764547046932516478532498129172",
    "one_minus_W": "0.022445681481245097235452953067483521467501870827998",
    "mu": "0.020201113333120587511907657760735169320751683745198",
    "lam_plus": "0.60467883175566703560017752773725510572955992452264",
    "lam_minus": "0.39532116824433296439982247226274489427044007547736",
}


# --------------------------------------------------------------------------
# Construction (verbatim port of build_bases_mp from the original hunt)
# --------------------------------------------------------------------------
def build_bases():
    one, zero = mp.mpf(1), mp.mpf(0)
    s2 = 1 / mp.sqrt(2)
    s5 = 1 / mp.sqrt(5)
    i1 = mp.mpc(0, 1)
    z2 = [[one, zero], [zero, one]]
    x2 = [[s2, s2], [s2, -s2]]
    y2 = [[s2, s2], [i1 * s2, -i1 * s2]]
    z5 = [[one if j == m else zero for m in range(5)] for j in range(5)]

    def quad_basis(a):
        return [[mp.expjpi(mp.mpf(2 * ((a * j * j + m * j) % 5)) / 5) * s5
                 for m in range(5)] for j in range(5)]

    q0, q1 = quad_basis(0), quad_basis(1)
    bases = []
    for b2, b5 in ((z2, z5), (x2, q0), (y2, q1)):
        cols = []
        for m2 in range(2):
            for m5 in range(5):
                cols.append([b2[j2][m2] * b5[j5][m5]
                             for j2 in range(2) for j5 in range(5)])
        bases.append(cols)          # bases[b] = list of 10 column vectors
    return bases


def flat_cols(bases):
    return [col for b in bases for col in b]   # 30 columns


# --------------------------------------------------------------------------
# float64 ascent to locate the basin, then mp SCF refine
# --------------------------------------------------------------------------
def all_cols_np(bases):
    """D x 30 complex matrix; column j = the j-th basis vector c_j."""
    cols = []
    for b in bases:
        for m in range(D):
            cols.append(np.array([complex(b[m][j]) for j in range(D)]))
    return np.array(cols).T


def feas_np(Call, v):
    v = v / np.linalg.norm(v)
    p = np.abs(Call.conj().T @ v) ** 2
    t = p - 1.0 / D
    return 1.0 - float(np.sum(t ** 2)) / (1.0 - 1.0 / D)


def A_np(Call, v):
    v = v / np.linalg.norm(v)
    p = np.abs(Call.conj().T @ v) ** 2
    t = p - 1.0 / D
    return (Call * t) @ Call.conj().T          # sum_j t_j c_j c_j^H


def ascend_np(Call, v, iters=2500, eta=4.0):
    """Projected gradient ASCENT on f (= descent on Sum p^2) + backtracking."""
    v = v / np.linalg.norm(v)
    fprev = feas_np(Call, v)
    for _ in range(iters):
        Av = A_np(Call, v) @ v
        g = -Av
        g = g - np.vdot(v, g) * v               # tangent projection
        if np.linalg.norm(g) < 1e-15:
            break
        step = eta
        improved = False
        for _bt in range(45):
            cand = v + step * g
            cand = cand / np.linalg.norm(cand)
            fc = feas_np(Call, cand)
            if fc >= fprev - 1e-18:
                v, fprev, improved = cand, fc, True
                break
            step *= 0.5
        if not improved:
            break
    return v, fprev


def best_float64(Call, restarts=400, seed=10061126):
    rng = np.random.default_rng(seed)
    best_v, best_f = None, -1.0
    for _ in range(restarts):
        v0 = rng.standard_normal(D) + 1j * rng.standard_normal(D)
        v, f = ascend_np(Call, v0, iters=1500)
        if f > best_f:
            best_f, best_v = f, v
    return best_v, best_f


# --------------------------------------------------------------------------
# mp SCF refinement (Hermitian eigenproblem each step)
# --------------------------------------------------------------------------
def mp_norm(v):
    return mp.sqrt(sum((z.real ** 2 + z.imag ** 2 for z in v), mp.mpf(0)))


def mp_normalize(v):
    n = mp_norm(v)
    return [z / n for z in v]


def mp_A(cols, v):
    tenth = mp.mpf(1) / D
    nv2 = sum((z.real ** 2 + z.imag ** 2 for z in v), mp.mpf(0))
    A = mp.zeros(D, D)
    for col in cols:
        ip = sum((c.conjugate() * z for c, z in zip(col, v)), mp.mpc(0))
        p = (ip.real ** 2 + ip.imag ** 2) / nv2
        t = p - tenth
        for a in range(D):
            for b in range(D):
                A[a, b] += t * col[a] * col[b].conjugate()
    return A


def mp_feas(cols, v):
    tenth = mp.mpf(1) / D
    nv2 = sum((z.real ** 2 + z.imag ** 2 for z in v), mp.mpf(0))
    s = mp.mpf(0)
    for col in cols:
        ip = sum((c.conjugate() * z for c, z in zip(col, v)), mp.mpc(0))
        p = (ip.real ** 2 + ip.imag ** 2) / nv2
        s += (p - tenth) ** 2
    return 1 - s / (1 - tenth)


def mp_scf(cols, v, iters=120):
    v = mp_normalize(v)
    for _ in range(iters):
        A = mp_A(cols, v)
        E, Q = mp.eig(A)
        # smallest eigenvalue index (A Hermitian -> real eigenvalues)
        reE = [e.real for e in E]
        k = min(range(D), key=lambda i: reE[i])
        v = mp_normalize([Q[a, k] for a in range(D)])
    return v


def stationarity_resid(cols, v):
    A = mp_A(cols, v)
    Av = [sum((A[a, b] * v[b] for b in range(D)), mp.mpc(0)) for a in range(D)]
    mu = sum((v[a].conjugate() * Av[a] for a in range(D)), mp.mpc(0)).real
    r = mp.mpf(0)
    for a in range(D):
        r = max(r, abs(Av[a] - mu * v[a]))
    return mu, r


def mp_ascend(cols, v, iters, eta=mp.mpf(4)):
    """Projected gradient ascent on f in mpmath (linear; gets near the max)."""
    v = mp_normalize(v)
    fprev = mp_feas(cols, v)
    for _ in range(iters):
        A = mp_A(cols, v)
        Av = [sum((A[a, b] * v[b] for b in range(D)), mp.mpc(0)) for a in range(D)]
        mu = sum((v[a].conjugate() * Av[a] for a in range(D)), mp.mpc(0))
        g = [-Av[a] + mu * v[a] for a in range(D)]      # tangent of -A_v v
        step, cur = eta, v
        for _bt in range(80):
            cand = mp_normalize([v[a] + step * g[a] for a in range(D)])
            fc = mp_feas(cols, cand)
            if fc >= fprev:
                cur, fprev = cand, fc
                break
            step /= 2
        v = cur
    return v


def _tangent_basis(v):
    """Real-orthonormal basis (2D-2 complex vectors) of {h : v^* h = 0}.
    For a complex ON basis {u} of v-perp, {u, i*u} is real-orthonormal."""
    cb = []                                  # complex ON basis of v-perp
    for e in range(D):
        u = [mp.mpc(1 if k == e else 0, 0) for k in range(D)]
        # remove v component, then previous cb vectors (complex Gram-Schmidt)
        for w in [v] + cb:
            ip = sum((w[k].conjugate() * u[k] for k in range(D)), mp.mpc(0))
            u = [u[k] - ip * w[k] for k in range(D)]
        nrm = mp.sqrt(sum((z.real ** 2 + z.imag ** 2 for z in u), mp.mpf(0)))
        if nrm > mp.mpf(10) ** (-(mp.mp.dps // 2)):
            cb.append([z / nrm for z in u])
    basis = []
    i1 = mp.mpc(0, 1)
    for u in cb:                              # 2 real directions per complex u
        basis.append(u)
        basis.append([i1 * z for z in u])
    return basis                             # length 2D-2


def mp_newton(cols, v, iters=8):
    """Riemannian Newton minimizing S(v)=sum p_j^2 on the unit sphere.
    Hess_R[h1,h2] = sum_j [8 Re(a_j^* b1)Re(a_j^* b2) + 4 p_j Re(b1^* b2)] - 4S<h1,h2>,
    G = 4(B_v v - S v). Solve Hess_R eta = -G on the physical tangent."""
    M = len(cols)
    v = mp_normalize(v)
    for _ in range(iters):
        a = [sum((c[k].conjugate() * v[k] for k in range(D)), mp.mpc(0))
             for c in cols]
        p = [aj.real ** 2 + aj.imag ** 2 for aj in a]
        S = sum((pj * pj for pj in p), mp.mpf(0))
        Geu = [sum((4 * p[j] * a[j] * cols[j][k] for j in range(M)), mp.mpc(0))
               for k in range(D)]
        G = [Geu[k] - 4 * S * v[k] for k in range(D)]
        B = _tangent_basis(v)
        n = len(B)
        # b[j][k] = c_j^* e_k
        bb = [[sum((cols[j][t].conjugate() * B[k][t] for t in range(D)), mp.mpc(0))
               for k in range(n)] for j in range(M)]
        gc = mp.matrix(n, 1)
        for k in range(n):
            gc[k] = sum((B[k][t].conjugate() * G[t] for t in range(D)),
                        mp.mpc(0)).real
        H = mp.matrix(n, n)
        for k in range(n):
            for l in range(k, n):
                s = mp.mpf(0)
                for j in range(M):
                    re1 = (a[j].conjugate() * bb[j][k]).real
                    re2 = (a[j].conjugate() * bb[j][l]).real
                    cross = (bb[j][k].conjugate() * bb[j][l]).real
                    s += 8 * re1 * re2 + 4 * p[j] * cross
                if k == l:
                    s -= 4 * S
                H[k, l] = s
                H[l, k] = s
        eta = mp.lu_solve(H, -gc)
        step = [sum((eta[k] * B[k][t] for k in range(n)), mp.mpc(0))
                for t in range(D)]
        v = mp_normalize([v[t] + step[t] for t in range(D)])
    return v


# --------------------------------------------------------------------------
# PSLQ menus
# --------------------------------------------------------------------------
def try_minpoly(x, deg, maxcoeff):
    vec = [x ** k for k in range(deg + 1)]
    rel = mp.pslq(vec, tol=mp.mpf(10) ** (-(DPS - 30)), maxcoeff=maxcoeff,
                  maxsteps=100000)
    return rel


def try_linear(x, radicands, maxcoeff):
    basis = [x, mp.mpf(1)] + [mp.sqrt(r) for r in radicands]
    rel = mp.pslq(basis, tol=mp.mpf(10) ** (-(DPS - 30)), maxcoeff=maxcoeff,
                  maxsteps=100000)
    return rel


def try_quadratic_over(x, r, maxcoeff):
    s = mp.sqrt(r)
    basis = [x * x, x, mp.mpf(1), s * x * x, s * x, s]
    rel = mp.pslq(basis, tol=mp.mpf(10) ** (-(DPS - 30)), maxcoeff=maxcoeff,
                  maxsteps=100000)
    return rel


def hunt(name, x):
    print(f"\n--- target {name} = {mp.nstr(x, 40)}")
    results = {}
    for deg, mc in [(2, 10**14), (4, 10**10), (8, 10**6), (16, 10**4)]:
        rel = try_minpoly(x, deg, mc)
        results[f"minpoly_deg{deg}"] = rel
        if rel:
            print(f"  HIT minpoly deg{deg}: {rel}")
    for rads, mc in [([2, 5, 10], 10**12), ([2, 5, 10, 6, 15, 30], 10**10),
                     ([5], 10**14), ([2], 10**14)]:
        rel = try_linear(x, rads, mc)
        results[f"linear_sqrt{rads}"] = rel
        if rel:
            print(f"  HIT linear {rads}: {rel}")
    for r in [2, 5, 10]:
        rel = try_quadratic_over(x, r, 10**8)
        results[f"quad_over_sqrt{r}"] = rel
        if rel:
            print(f"  HIT quad over sqrt{r}: {rel}")
    return {k: (v if v is None else list(v)) for k, v in results.items()}


def main():
    print(f"=== d=10 MUB wall closed-form attack (Phase A, dps={DPS}) ===")
    bases = build_bases()
    cols = flat_cols(bases)
    Call = all_cols_np(bases)

    print("float64 basin search...")
    v0, f0 = best_float64(Call, restarts=60)
    print(f"  float64 best f = {f0:.15f}  (Noah sampled 0.9775543185...)")

    v = [mp.mpc(complex(z).real, complex(z).imag) for z in v0]
    print("mp gradient ascent (approach the basin)...")
    v = mp_ascend(cols, v, iters=150)
    print("mp Riemannian Newton (quadratic; beats the soft Hessian mode)...")
    v = mp_newton(cols, v, iters=10)
    mu, resid = stationarity_resid(cols, v)
    W = mp_feas(cols, v)
    print(f"  stationarity residual = {mp.nstr(resid, 5)}")
    print(f"  W_10 = {mp.nstr(W, 60)}")
    print(f"  mu   = {mp.nstr(mu, 60)}")

    # sanity vs Noah
    dW = abs(W - mp.mpf(NOAH["W"]))
    print(f"  |W - Noah_W(50dig)| = {mp.nstr(dW, 5)}  (expect ~1e-50)")

    # Schmidt eigenvalues of the 2x5 reshape
    M = mp.matrix(2, 5)
    for a in range(2):
        for b in range(5):
            M[a, b] = v[a * 5 + b]
    # singular values^2 of M = eigenvalues of M M^H (2x2)
    G = mp.zeros(2, 2)
    for a in range(2):
        for b in range(2):
            G[a, b] = sum((M[a, c] * M[b, c].conjugate() for c in range(5)),
                          mp.mpc(0))
    tr = (G[0, 0] + G[1, 1]).real
    det = (G[0, 0] * G[1, 1] - G[0, 1] * G[1, 0]).real
    disc = mp.sqrt(tr * tr - 4 * det)
    lam_plus = (tr + disc) / 2
    lam_minus = (tr - disc) / 2
    schmidt_disc = (lam_plus - lam_minus) ** 2   # = 1 - 4 lam+ lam-  (tr=1)
    print(f"  lam+ = {mp.nstr(lam_plus, 50)}")
    print(f"  lam- = {mp.nstr(lam_minus, 50)}")
    print(f"  lam+*lam- (det rho) = {mp.nstr(det, 50)}")
    print(f"  schmidt_disc = {mp.nstr(schmidt_disc, 50)}")

    targets = {
        "W": W, "one_minus_W": 1 - W, "mu": mu,
        "lam_plus": lam_plus, "lam_minus": lam_minus,
        "schmidt_det": det, "schmidt_disc": schmidt_disc,
    }
    hits = {}
    for name, x in targets.items():
        hits[name] = hunt(name, x)

    out = {
        "dps": DPS,
        "stationarity_residual": mp.nstr(resid, 5),
        "W_120": mp.nstr(W, 120),
        "mu_120": mp.nstr(mu, 120),
        "lam_plus_80": mp.nstr(lam_plus, 80),
        "lam_minus_80": mp.nstr(lam_minus, 80),
        "schmidt_det_80": mp.nstr(det, 80),
        "schmidt_disc_80": mp.nstr(schmidt_disc, 80),
        "abs_err_vs_noah_W": mp.nstr(dW, 5),
        "pslq_hits": hits,
    }
    OUT_PATH.parent.mkdir(parents=True, exist_ok=True)
    with OUT_PATH.open("w", encoding="utf-8") as fh:
        json.dump(out, fh, indent=2)
        fh.write("\n")
    any_hit = any(v is not None for t in hits.values() for v in t.values())
    print(f"\n=== any PSLQ hit: {any_hit} ===")
    print(f"wrote {OUT_PATH}")


if __name__ == "__main__":
    main()
