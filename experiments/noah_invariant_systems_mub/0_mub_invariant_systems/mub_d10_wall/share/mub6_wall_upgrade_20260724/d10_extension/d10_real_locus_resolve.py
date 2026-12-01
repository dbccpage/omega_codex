#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""Real-locus re-solve of the d=10 maximizer via the antiunitary Clifford
involution K = conj o U (K^2 = +I), found by the full-Clifford census.

Stages (each prints a diagnostic):
  1. find the fixer U = Q (x) V WITH generator words (float64), so U is rebuilt
     EXACTLY in mp;
  2. build K's real 20x20 form (real symmetric, since K is an antiunitary
     involution) and its +1 eigenspace basis B (10 complex vectors) via mp.eigsy;
  3. CONFIRM v* (gauged) lies in span(B) and has REAL coordinates x*  =>  the
     real-structure reduction is valid (18 -> 9 real DOF);
  4. reduce feasibility to a real quartic f(x), x in R^10, Newton-maximize ->
     W_10 (must match the complex solve);
  5. PSLQ: the VALUE W_10 (expected SAME no-hit -- the number is unchanged), and
     the REAL COORDINATES x*_k (the new shot at a low-degree closed form).

Pure mpmath + numpy; imports d10_phase_a.
"""
import sys
sys.path.insert(0, '.')
import d10_phase_a as m
import mpmath as mp
import numpy as np

D = 10
WORK_DPS = 400
ROUND = 1e-5


# ---------- float64 fixer search WITH words ------------------------------------
def canon_key(U):
    flat = U.reshape(-1); ref = 1.0 + 0j
    for z in flat:
        if abs(z) > 0.1:
            ref = z / abs(z); break
    V = U / ref
    return (np.round(V.real / ROUND).astype(np.int64).tobytes(),
            np.round(V.imag / ROUND).astype(np.int64).tobytes())


def close_words(gens_named, dim, max_order):
    I = np.eye(dim, dtype=complex)
    seen = {canon_key(I): (I, [])}
    frontier = [(I, [])]
    while frontier:
        nf = []
        for A, wA in frontier:
            for gn, g in gens_named:
                B = A @ g
                k = canon_key(B)
                if k not in seen:
                    seen[k] = (B, wA + [gn]); nf.append((B, wA + [gn]))
                    if len(seen) > max_order:
                        raise RuntimeError("group too big")
        frontier = nf
    return list(seen.values())


def qubit_f64():
    s2 = 1 / np.sqrt(2)
    return [("H", np.array([[s2, s2], [s2, -s2]], complex)),
            ("S", np.array([[1, 0], [0, 1j]], complex)),
            ("X", np.array([[0, 1], [1, 0]], complex)),
            ("Z", np.array([[1, 0], [0, -1]], complex))]


def quint_f64():
    p = 5; w = np.exp(2j * np.pi / p)
    X5 = np.zeros((p, p), complex)
    for j in range(p):
        X5[(j + 1) % p, j] = 1
    Z5 = np.diag([w ** j for j in range(p)])
    F5 = np.array([[w ** ((j * k) % p) for k in range(p)]
                   for j in range(p)], complex) / np.sqrt(p)
    S5 = np.diag([w ** ((j * j) % p) for j in range(p)])
    return [("X5", X5), ("Z5", Z5), ("F5", F5), ("S5", S5)]


# ---------- exact mp generators + word rebuild --------------------------------
def w5(k):
    return mp.expjpi(mp.mpf(2 * (k % 5)) / 5)


def qubit_mp(name):
    s2 = 1 / mp.sqrt(2); i = mp.mpc(0, 1)
    return {"H": mp.matrix([[s2, s2], [s2, -s2]]),
            "S": mp.matrix([[1, 0], [0, i]]),
            "X": mp.matrix([[0, 1], [1, 0]]),
            "Z": mp.matrix([[1, 0], [0, -1]])}[name]


def quint_mp(name):
    p = 5
    X5 = mp.zeros(p, p)
    for j in range(p):
        X5[(j + 1) % p, j] = 1
    Z5 = mp.zeros(p, p)
    for j in range(p):
        Z5[j, j] = w5(j)
    F5 = mp.zeros(p, p)
    for j in range(p):
        for k in range(p):
            F5[j, k] = w5(j * k) / mp.sqrt(p)
    S5 = mp.zeros(p, p)
    for j in range(p):
        S5[j, j] = w5(j * j)
    return {"X5": X5, "Z5": Z5, "F5": F5, "S5": S5}[name]


def word_mp(word, genfn, dim):
    M = mp.eye(dim)
    for gn in word:
        M = M * genfn(gn)
    return M


def kron_mp(A, B):
    ra, ca, rb, cb = A.rows, A.cols, B.rows, B.cols
    out = mp.zeros(ra * rb, ca * cb)
    for i in range(ra):
        for j in range(ca):
            aij = A[i, j]
            for k in range(rb):
                for l in range(cb):
                    out[i * rb + k, j * cb + l] = aij * B[k, l]
    return out


def main():
    mp.mp.dps = WORK_DPS

    # ----- v* high precision (complex solve) -----
    bases = m.build_bases()
    cols = m.flat_cols(bases)
    Call = m.all_cols_np(bases)
    v0, f0 = m.best_float64(Call, restarts=200)
    vmp = [mp.mpc(complex(z).real, complex(z).imag) for z in v0]
    vmp = m.mp_ascend(cols, vmp, iters=150)
    vmp = m.mp_newton(cols, vmp, iters=12)
    W_complex = m.mp_feas(cols, vmp)
    vnp = np.array([complex(z) for z in vmp]); vnp /= np.linalg.norm(vnp)
    print(f"[1] complex-solve W_10 = {mp.nstr(W_complex, 50)}", flush=True)

    # ----- find the antiunitary fixer with words (float64) -----
    Cq = close_words(qubit_f64(), 2, 200)
    Cv = close_words(quint_f64(), 5, 8000)
    print(f"[1] |Cl(2)|={len(Cq)} |Cl(5)|={len(Cv)}", flush=True)
    qword = vword = None
    for Qm, wq in Cq:
        for Vm, wv in Cv:
            U = np.kron(Qm, Vm)
            if abs(abs(np.vdot(vnp, U @ vnp.conj())) - 1) < 1e-9:
                qword, vword = wq, wv
                break
        if qword is not None:
            break
    if qword is None:
        print("[!] no antiunitary fixer found -- abort"); return
    print(f"[1] fixer words: qubit={qword}  quint={vword}", flush=True)

    # ----- rebuild U exactly in mp, build K real form -----
    Qmp = word_mp(qword, qubit_mp, 2)
    Vmp = word_mp(vword, quint_mp, 5)
    U = kron_mp(Qmp, Vmp)
    # unitarity check
    UH = mp.matrix([[mp.conj(U[j, i]) for j in range(D)] for i in range(D)])
    asym = max(abs((U * UH - mp.eye(D))[i, j]) for i in range(D) for j in range(D))
    print(f"[2] U unitary residual = {mp.nstr(asym, 3)}", flush=True)
    # K^2 = U conj(U):
    Uc = mp.matrix([[mp.conj(U[i, j]) for j in range(D)] for i in range(D)])
    UUc = U * Uc
    k2 = max(abs((UUc - mp.eye(D))[i, j]) for i in range(D) for j in range(D))
    print(f"[2] K^2 = U conj(U) vs +I residual = {mp.nstr(k2, 3)}  (small => K^2=+I)",
          flush=True)

    # real 20x20 form of K: w -> U conj(w)
    Kr = mp.zeros(2 * D, 2 * D)
    for k in range(D):
        for r in range(D):
            Kr[r, k] = U[r, k].real
            Kr[D + r, k] = U[r, k].imag
            Kr[r, D + k] = U[r, k].imag
            Kr[D + r, D + k] = -U[r, k].real
    sym = max(abs(Kr[i, j] - Kr[j, i]) for i in range(2 * D) for j in range(2 * D))
    print(f"[2] K real-form symmetry residual = {mp.nstr(sym, 3)}", flush=True)

    # +1 eigenspace via eigsy
    E, Qe = mp.eigsy(Kr)
    plus = [i for i in range(2 * D) if abs(E[i] - 1) < mp.mpf(10) ** (-20)]
    print(f"[2] eigenvalues +1 count = {len(plus)} (expect 10)", flush=True)
    B = []
    for i in plus:
        u = [Qe[r, i] for r in range(2 * D)]
        b = [mp.mpc(u[r], u[D + r]) for r in range(D)]
        B.append(b)
    # complex Gram-Schmidt
    Bon = []
    for b in B:
        for q in Bon:
            ip = sum(mp.conj(q[r]) * b[r] for r in range(D))
            b = [b[r] - ip * q[r] for r in range(D)]
        nb = mp.sqrt(sum((b[r].real ** 2 + b[r].imag ** 2) for r in range(D)))
        Bon.append([b[r] / nb for r in range(D)])
    B = Bon

    # ----- confirm v* gauged lies in span(B) with REAL coords -----
    Ucv = [sum(U[i, j] * mp.conj(vmp[j]) for j in range(D)) for i in range(D)]
    ph = sum(mp.conj(vmp[i]) * Ucv[i] for i in range(D))
    ph = ph / abs(ph)
    alpha = mp.sqrt(ph)
    vg = [alpha * vmp[i] for i in range(D)]               # gauged so K vg = vg
    xstar = [sum(mp.conj(B[k][r]) * vg[r] for r in range(D)) for k in range(D)]
    recon = [sum(xstar[k] * B[k][r] for k in range(D)) for r in range(D)]
    proj_res = mp.sqrt(sum((recon[r] - vg[r]).real ** 2 + (recon[r] - vg[r]).imag ** 2
                           for r in range(D)))
    im_norm = mp.sqrt(sum(xstar[k].imag ** 2 for k in range(D)))
    print(f"[3] v* projection-onto-span(B) residual = {mp.nstr(proj_res, 3)}"
          f"  (small => v* IS in the real locus)", flush=True)
    print(f"[3] imaginary part of coords ||Im(x*)|| = {mp.nstr(im_norm, 3)}"
          f"  (small => coords REAL => reduction valid)", flush=True)

    # ----- real quartic f(x): M_j real 10x10 -----
    # a_j[k] = <c_j, b_k>;  p_j = |a_j . x|^2 = (re.x)^2 + (im.x)^2
    Mlist = []
    for cj in cols:
        a = [sum(mp.conj(cj[r]) * B[k][r] for r in range(D)) for k in range(D)]
        re = [a[k].real for k in range(D)]
        im = [a[k].imag for k in range(D)]
        Mj = mp.zeros(D, D)
        for i in range(D):
            for j in range(D):
                Mj[i, j] = re[i] * re[j] + im[i] * im[j]
        Mlist.append(Mj)
    tenth = mp.mpf(1) / D

    def feas_x(x):
        s = mp.mpf(0)
        for Mj in Mlist:
            q = sum(x[i] * Mj[i, j] * x[j] for i in range(D) for j in range(D)) - tenth
            s += q * q
        return 1 - s / (1 - tenth)

    # Newton (real, sphere) seeded from Re(x*)
    x = [xstar[k].real for k in range(D)]
    nx = mp.sqrt(sum(xi * xi for xi in x))
    x = [xi / nx for xi in x]
    for _ in range(12):
        Mx = []      # M_j x
        q = []
        for Mj in Mlist:
            mxj = [sum(Mj[i, j] * x[j] for j in range(D)) for i in range(D)]
            Mx.append(mxj)
            q.append(sum(x[i] * mxj[i] for i in range(D)) - tenth)
        g = [sum(4 * q[t] * Mx[t][i] for t in range(len(Mlist))) for i in range(D)]
        H = mp.zeros(D, D)
        for i in range(D):
            for j in range(D):
                H[i, j] = sum(8 * Mx[t][i] * Mx[t][j] + 4 * q[t] * Mlist[t][i, j]
                              for t in range(len(Mlist)))
        # tangent projection + regularize along x
        xg = sum(x[i] * g[i] for i in range(D))
        gt = [g[i] - xg * x[i] for i in range(D)]
        Ht = mp.zeros(D, D)
        for i in range(D):
            for j in range(D):
                Ht[i, j] = H[i, j] + x[i] * x[j]      # make x-dir invertible
        eta = mp.lu_solve(Ht, mp.matrix([-gt[i] for i in range(D)]))
        x = [x[i] + eta[i] for i in range(D)]
        nx = mp.sqrt(sum(xi * xi for xi in x))
        x = [xi / nx for xi in x]
    W_real = feas_x(x)
    print(f"[4] real-locus W_10 = {mp.nstr(W_real, 50)}", flush=True)
    print(f"[4] |W_real - W_complex| = {mp.nstr(abs(W_real - W_complex), 3)}"
          f"  (small => reduction reproduces the value)", flush=True)

    # ----- PSLQ: value (same no-hit expected) + coordinates (the new shot) -----
    def minpoly(xv, deg, mc):
        return mp.pslq([xv ** k for k in range(deg + 1)],
                       tol=mp.mpf(10) ** (-(WORK_DPS - 30)), maxcoeff=mc, maxsteps=100000)

    print("\n[5] PSLQ on the VALUE W_10 (expected no-hit; value is unchanged):", flush=True)
    for deg, mc in [(4, 10 ** 10), (8, 10 ** 6), (16, 10 ** 4)]:
        rel = minpoly(W_real, deg, mc)
        print(f"   minpoly deg {deg}: {'HIT '+str(rel) if rel else 'none'}", flush=True)

    print("\n[5] PSLQ on the REAL COORDINATES x*_k / x*_0 (the new shot):", flush=True)
    x0 = x[0]
    any_coord_hit = False
    for k in range(1, D):          # skip the trivial self-ratio x0/x0 = 1
        ratio = x[k] / x0
        hit = None
        for deg, mc in [(2, 10 ** 12), (4, 10 ** 8), (8, 10 ** 5)]:
            rel = minpoly(ratio, deg, mc)
            if rel:
                hit = (deg, rel); any_coord_hit = True; break
        print(f"   x[{k}]/x[0] = {mp.nstr(ratio, 30)}  "
              f"{'-> deg '+str(hit[0])+' '+str(hit[1]) if hit else '(no low-deg minpoly)'}",
              flush=True)
    print(f"\n=== coordinate closed-form found: {any_coord_hit} ===", flush=True)
    if not any_coord_hit:
        print("VERDICT: the real structure HALVES the system (18->9 real DOF, v* "
              "confirmed real) but the coordinates carry no low-degree closed form\n"
              "at this precision -- consistent with W_10 being genuinely high-degree.\n"
              "The email's 'no easy closed form' CONCLUSION survives (mechanism "
              "corrected: Z/2 real structure, not trivial stabilizer). A definitive\n"
              "degree needs exact elimination (Groebner) in the 9 real vars.", flush=True)
    else:
        print("VERDICT: a low-degree coordinate relation EXISTS -> reconstruct v* "
              "exactly from it, then W_10 follows. The closed form is crackable via "
              "the real structure.", flush=True)


if __name__ == "__main__":
    main()
