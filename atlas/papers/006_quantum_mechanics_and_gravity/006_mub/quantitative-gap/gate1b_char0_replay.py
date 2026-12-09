"""Characteristic-zero replay for the named d=4 control and the d=5 ray.

F_jk = i^{jk}. The third matrix is diag(1, i, -1, -i) F_4.
Column products use the col_prod shape. hadamard_ok, transition_ok, and
ray_ok are not the equations evaluated here.

B_a(n, b) = zeta_5^{a n^2 + b n}, T_5 = diag(zeta_5^n).
A normalized square is the unnormalized square divided by 25.
"""

from __future__ import annotations

import sympy as sp

_X = sp.symbols("x")
_PHI5 = sp.cyclotomic_poly(5, _X)


def reduce5(expr):
    return sp.expand(sp.Poly(sp.expand(expr), _X).rem(sp.Poly(_PHI5, _X)).as_expr())


def conj5(expr):
    return reduce5(sp.expand(expr).subs(_X, _X**4))


def zpow(k: int):
    return reduce5(_X ** (int(k) % 5))


def entry_moduli_sq(A):
    return [sp.expand(A[i, j] * sp.conjugate(A[i, j])) for i in range(A.rows) for j in range(A.cols)]


def gram_residual(A, d):
    G = sp.expand(sp.conjugate(A).T * A)
    return [sp.expand(G[i, j] - (d if i == j else 0)) for i in range(d) for j in range(d)]


def col_ip(A, c, B, e):
    return sp.expand(sum(sp.conjugate(A[r, c]) * B[r, e] for r in range(A.rows)))


def ip_sq_residual(A, B, d):
    n = A.rows
    out = []
    for c in range(n):
        for e in range(n):
            s = col_ip(A, c, B, e)
            out.append(sp.expand(s * sp.conjugate(s) - d))
    return out


def col_products(A, z, w):
    n = A.rows
    out = []
    for c in range(n):
        left = sum(sp.conjugate(A[r, c]) * z[r] for r in range(n))
        right = sum(w[r] * A[r, c] for r in range(n))
        out.append(sp.expand(left * right))
    return out


def cofactor_of_unit(residual):
    """Nonzero constant residuals only. The cofactor times the first one must expand to 1."""
    expanded_residuals = [sp.expand(v) for v in residual]
    if not expanded_residuals or any(v == 0 or v.free_symbols for v in expanded_residuals):
        raise RuntimeError("transition residual was zero or not a constant")
    g = expanded_residuals[0]
    cofactor = sp.Integer(1) / g
    expanded = sp.expand(cofactor * g)
    if expanded != 1:
        raise RuntimeError("cofactor replay did not expand to 1")
    return {
        "generator_value": g,
        "cofactor": cofactor,
        "expanded": expanded,
        "n_nonzero_residuals": len(expanded_residuals),
        "degree": sp.degree(g),
    }


def fourier4():
    zeta = sp.I
    return sp.Matrix(4, 4, lambda j, k: zeta ** (j * k))


def d4_named_control():
    """Kill check (I, F_4, diag(1, i, -1, -i) F_4) with F_4 the DFT."""
    F = fourier4()
    diag = sp.diag(1, sp.I, -1, -sp.I)
    M = diag * F
    shifted = sp.Matrix(4, 4, lambda j, k: F[j, (k + 1) % 4])
    if M.shape != shifted.shape or any(
        sp.expand(M[i, j] - shifted[i, j]) != 0 for i in range(M.rows) for j in range(M.cols)
    ):
        raise RuntimeError("diag(1, i, -1, -i) F_4 is not the one-column shift of F_4")
    flat_F = entry_moduli_sq(F)
    flat_M = entry_moduli_sq(M)
    gram_F = gram_residual(F, 4)
    gram_M = gram_residual(M, 4)
    transition = ip_sq_residual(F, M, 4)
    if any(v != 1 for v in flat_F + flat_M):
        raise RuntimeError("flatness failed; unit ideal would be from the wrong block")
    if any(v != 0 for v in gram_F + gram_M):
        raise RuntimeError("gram failed; unit ideal would be from the wrong block")
    cert = cofactor_of_unit(transition)
    return {
        "transition_residuals": transition,
        "cofactor_certificate": cert,
        "verdict": "UNIT_IDEAL",
    }


def d4_tensor_calibration():
    """Calibration pair kron(H2, H2), kron(Y2, Y2). Not the named control."""
    H2 = sp.Matrix([[1, 1], [1, -1]])
    Y2 = sp.Matrix([[1, 1], [sp.I, -sp.I]])
    H = sp.kronecker_product(H2, H2)
    Y = sp.kronecker_product(Y2, Y2)
    z = [sp.Integer(1), sp.I, sp.Integer(1), -sp.I]
    w = [sp.expand(1 / t) for t in z]
    if any(sp.expand(w[i] - sp.conjugate(z[i])) != 0 for i in range(4)):
        raise RuntimeError("entrywise inverse is not the coordinate conjugate")
    flat = entry_moduli_sq(H) + entry_moduli_sq(Y)
    grams = gram_residual(H, 4) + gram_residual(Y, 4)
    ips = [col_ip(H, c, Y, e) for c in range(4) for e in range(4)]
    transition = [sp.expand(s * sp.conjugate(s) - 4) for s in ips]
    prod_H = col_products(H, z, w)
    prod_Y = col_products(Y, z, w)
    D = sp.Integer(1)
    for t in z:
        D *= t
    for s in ips:
        D *= s
    D = sp.expand(D)
    ok = (
        all(v == 1 for v in flat)
        and all(v == 0 for v in grams)
        and all(v == 0 for v in transition)
        and all(v == 4 for v in prod_H)
        and all(v == 4 for v in prod_Y)
        and D != 0
    )
    if not ok:
        raise RuntimeError("tensor calibration did not recompute to a proper zero")
    return {
        "role": "calibration_not_the_named_control",
        "z": z,
        "w": w,
        "D": D,
        "verdict": "PROPER",
    }


def column5(a: int, b: int):
    return [zpow(a * n * n + b * n) for n in range(5)]


def norm_sq_ip(u, v):
    ip = reduce5(sum(conj5(u[n]) * v[n] for n in range(5)))
    return reduce5(ip * conj5(ip))


def d5_ray():
    """Every column of every B_a, as a ray for (I, B_0, B_1)."""
    for a in range(5):
        for b in range(5):
            col = column5(a, b)
            got = [reduce5(zpow(n) * col[n]) for n in range(5)]
            expect = column5(a, (b + 1) % 5)
            if any(sp.expand(got[n] - expect[n]) != 0 for n in range(5)):
                raise RuntimeError("T_5 failed to cycle columns")
    survivors = []
    for src in range(5):
        for b in range(5):
            ray = column5(src, b)
            flat = all(sp.expand(reduce5(ray[n] * conj5(ray[n])) - 1) == 0 for n in range(5))
            unbiased = True
            for basis in (0, 1):
                for c in range(5):
                    nsq = norm_sq_ip(column5(basis, c), ray)
                    if sp.expand(nsq - 5) != 0:
                        unbiased = False
            if flat and unbiased:
                survivors.append({"source_basis": src, "column": b})
    got = {(s["source_basis"], s["column"]) for s in survivors}
    want = {(a, b) for a in (2, 3, 4) for b in range(5)}
    if got != want:
        raise RuntimeError("survivor set is not the five columns of B_2, B_3, and B_4")
    b0 = column5(0, 0)
    if any(sp.expand(b0[n] - 1) != 0 for n in range(5)):
        raise RuntimeError("B_0 column 0 is not identically 1")
    g20 = norm_sq_ip(b0, column5(2, 0))
    normalized = sp.expand(g20 / 25)
    if normalized != sp.Rational(1, 5):
        raise RuntimeError("normalized G(2, 0) square is not 1/5")
    return {
        "survivors": survivors,
        "gauss_2_0_norm_sq": g20,
        "normalized_recomputed": normalized,
    }


def main():
    named = d4_named_control()
    tensor = d4_tensor_calibration()
    ray = d5_ray()
    cert = named["cofactor_certificate"]
    print("d4_named_verdict", named["verdict"])
    print("d4_generator_value", cert["generator_value"])
    print("d4_cofactor", cert["cofactor"])
    print("d4_expanded", cert["expanded"])
    print("d4_n_nonzero_transition", cert["n_nonzero_residuals"])
    print("d4_transition_residuals", named["transition_residuals"])
    print("d4_degree", cert["degree"])
    print("tensor_verdict", tensor["verdict"])
    print("tensor_D", tensor["D"])
    print("tensor_z", tensor["z"])
    print("tensor_w", tensor["w"])
    print("d5_n_survivors", len(ray["survivors"]))
    print("d5_survivor_bases", sorted({s["source_basis"] for s in ray["survivors"]}))
    print("d5_gauss_2_0", ray["gauss_2_0_norm_sq"])
    print("d5_normalized", ray["normalized_recomputed"])


if __name__ == "__main__":
    main()
