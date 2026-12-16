"""Exact integer and rational checks for the containerless-universe frontier.

Zero floating-point arithmetic is used in any check. Every identity or
obstruction tests a claim in `experiments/009_encryption/paper.md` and the companion
records across `005_majorana`, `004_sign_problem_fermions`, and
`010_theory_of_finite_quantum_mechanics`.
"""

from __future__ import annotations

from fractions import Fraction
import math
from itertools import product


def neg_i_pow(exp_mod4: int) -> tuple[int, int]:
    """Return exact Gaussian integer (-i)^k in Z[i]."""
    return [(1, 0), (0, -1), (-1, 0), (0, 1)][exp_mod4 % 4]


def i_pow(exp_mod4: int) -> tuple[int, int]:
    """Return exact Gaussian integer i^k in Z[i]."""
    return [(1, 0), (0, 1), (-1, 0), (0, -1)][exp_mod4 % 4]


def cadd(a: tuple[int, int], b: tuple[int, int]) -> tuple[int, int]:
    return (a[0] + b[0], a[1] + b[1])


def cconj_mul(a: tuple[int, int], b: tuple[int, int]) -> tuple[int, int]:
    """Return conj(a) * b in Z[i]."""
    return (a[0] * b[0] + a[1] * b[1], a[0] * b[1] - a[1] * b[0])


def g_ramp_exact(shift: int, q_size: int) -> tuple[Fraction, Fraction]:
    """OpenAI 279-01 Eq. (2): g((q+t)/4) = (1-t)(-i)^q + t(-i)^(q+1)."""
    scaled = 4 * shift
    quadrant, rem = divmod(scaled, q_size)
    t = Fraction(rem, q_size)
    c0 = neg_i_pow(quadrant)
    c1 = neg_i_pow(quadrant + 1)
    re = (1 - t) * c0[0] + t * c1[0]
    im = (1 - t) * c0[1] + t * c1[1]
    return (re, im)


def verify_279_exact_factoring_kernels() -> None:
    # 1. Lemma 3.2 Eq. (3) and half-period negation g(z + 1/2) = -g(z).
    for q_size in (4, 8, 16, 32, 64):
        chi = [i_pow((4 * y) // q_size) for y in range(q_size)]
        for d in range(q_size):
            acc = (0, 0)
            for y in range(q_size):
                acc = cadd(acc, cconj_mul(chi[(y + d) % q_size], chi[y]))
            overlap = (Fraction(acc[0], q_size), Fraction(acc[1], q_size))
            ramp = g_ramp_exact(d, q_size)
            assert overlap == ramp, f"Q={q_size}, D={d}: {overlap} != {ramp}"
            if d < q_size // 2:
                half = g_ramp_exact(d + q_size // 2, q_size)
                assert half == (-ramp[0], -ramp[1]), f"half-period fail Q={q_size}, D={d}"

    # 2. Lemma 5.1 dyadic completion: C = 2^{-E} floor(2^E z / A), R = z - C*A.
    def retention(w: int, t: int, s: Fraction, z: Fraction) -> tuple[Fraction, Fraction]:
        def dyadic(value: Fraction) -> bool:
            return value.denominator.bit_count() == 1

        if w < 0 or t < 1 or not (dyadic(s) and dyadic(z) and 0 < s <= 1):
            raise ValueError("expected dyadic inputs, W >= 0, t >= 1 and 0 < s <= 1")
        delta = Fraction(1, 2**t)
        a = (1 - delta) * s
        if not 0 < z <= a:
            raise ValueError("target exceeds available mass or is nonpositive")
        scale = 2 ** (w + t + 2)
        ordinary = Fraction((scale * z) // a, scale)
        residual = z - a * ordinary
        guess = residual * 2**w / delta
        assert 0 <= residual < a / scale
        assert dyadic(ordinary) and 0 <= ordinary <= 1
        assert dyadic(guess) and 0 <= guess <= Fraction(1, 4)
        assert a * ordinary + delta * Fraction(1, 2**w) * guess == z
        return ordinary, guess

    assert retention(3, 2, Fraction(1), Fraction(1, 2)) == (Fraction(85, 128), Fraction(1, 16))
    assert retention(0, 1, Fraction(1, 2), Fraction(1, 4)) == (1, 0)
    for z in (Fraction(0), Fraction(3, 4)):
        try:
            retention(3, 1, Fraction(5, 8), z)
        except ValueError:
            continue
        raise AssertionError(f"accepted target {z} outside (0, 5/16]")

    # 3. Lemma 5.3 Eq. (28): quarter-success reflection prepares exact 2*g_*.
    # Over an orthogonal split psi = g_* + b, <g_*, b> = 0, ||psi||^2 = 1:
    # reflection_coeff_on_psi = 1 - 4p, final amplitude on (b, g_*) is (1-4p, 3-4p).
    def reflected_probs(p: Fraction) -> tuple[Fraction, Fraction]:
        b_norm_sq = 1 - p
        b_coeff = 1 - 4 * p
        g_coeff = 3 - 4 * p
        return (b_coeff * b_coeff * b_norm_sq, g_coeff * g_coeff * p)

    b_prob_quarter, g_prob_quarter = reflected_probs(Fraction(1, 4))
    assert (b_prob_quarter, g_prob_quarter) == (Fraction(0, 1), Fraction(1, 1))
    # Negative control: p = 1/3 does not extinguish non-target mass.
    b_prob_third, g_prob_third = reflected_probs(Fraction(1, 3))
    assert b_prob_third > 0 and g_prob_third == Fraction(25, 27) < 1

    assert reflected_probs(Fraction(1)) == (0, 1)  # no bad vector to retain
    # Apply 2|psi><psi| - I directly, independently of the mass formulas.
    psi = (Fraction(1, 2),) * 4
    marked = (-psi[0], *psi[1:])
    overlap = sum(a * b for a, b in zip(psi, marked))
    assert tuple(2 * overlap * a - b for a, b in zip(psi, marked)) == (1, 0, 0, 0)

    # 4. Exact small-N dyadic order checks for N = 15 (r=4, a=2) and N = 21 (r=6, a=2).
    for modulus, base, expected_order in ((15, 2, 4), (21, 2, 6)):
        order = 1
        cur = base % modulus
        while cur != 1:
            cur = (cur * base) % modulus
            order += 1
        assert order == expected_order and order % 2 == 0
        x = pow(base, order // 2, modulus)
        assert x not in (1, modulus - 1)
        f1 = math.gcd(x - 1, modulus)
        f2 = math.gcd(x + 1, modulus)
        assert 1 < f1 < modulus and 1 < f2 < modulus and f1 * f2 == modulus


def verify_142_ring_lifting_and_orientation() -> None:
    # Semiprime ring-lifting splits versus prime negative control.
    for p, q in ((3, 5), (3, 7), (5, 7), (7, 11), (11, 13)):
        n_val = p * q
        # CRT solve r ≡ 1 (mod p), r ≡ -1 (mod q) explicitly over Z/NZ.
        roots = [
            r
            for r in range(2, n_val - 1)
            if (r - 1) % p == 0 and (r + 1) % q == 0
        ]
        assert len(roots) == 1
        r = roots[0]
        assert (r * r) % n_val == 1
        g = math.gcd(r - 1, n_val)
        assert g == p and 1 < g < n_val

    # The proper gcd can survive even when the root is -1 modulo pq.
    assert 5 % 6 == (-1) % 6 and math.gcd(5 - 1, 6) == 2

    # Prime negative control: Z/pZ has no nontrivial square roots of 1.
    for p in (17, 19, 23):
        nontrivial = [r for r in range(2, p - 1) if (r * r) % p == 1]
        assert nontrivial == []

    # OpenAI 142-01 Prop. 2.3: even-N tournament degree sum obstruction.
    for n_val in range(2, 42, 2):
        assert (n_val * (n_val - 1) // 2) % n_val != 0
    for n_val in range(3, 43, 2):
        assert (n_val * (n_val - 1) // 2) % n_val == 0


def p2_378(y: int) -> int:
    return 1 - 3 * y * y + 2 * y * y * y


def h_378(y: int) -> int:
    return y * (y - 1)


def verify_378_beigel_tarui_and_linear_check() -> None:
    # Remark 4.4 linear measurement check: c(zeta) = zeta0 - zeta1 - zeta2 + zeta12.
    def c_form(z0: Fraction, z1: Fraction, z2: Fraction, z12: Fraction) -> Fraction:
        return z0 - z1 - z2 + z12

    def p_eval(t_val: int, z0: Fraction, z1: Fraction, z2: Fraction) -> Fraction:
        return z0 - Fraction(t_val, 2) * z1 - Fraction(t_val, 1) * z2

    for z0, z1, z2, z12 in product((Fraction(-1, 2), Fraction(0), Fraction(1)), repeat=4):
        shared = c_form(z0, z1, z2, z12)
        assert p_eval(0, z0, z1, z2) == z0
        assert p_eval(1, z0, z1, z2) == shared + z1 / 2 - z12
        assert p_eval(2, z0, z1, z2) == shared - z2 - z12
    assert c_form(1, 1, 0, 0) == 0 and p_eval(1, 1, 1, 0) == Fraction(1, 2)

    # Lemma 5.1 & Lemma 5.2 (l = 2) mod 4 and negative control failing mod 8.
    for y1 in range(-6, 7):
        assert (p2_378(y1) % 4) == (1 if y1 % 2 == 0 else 0)
        for y2 in range(-6, 7):
            trunc2 = (
                (1 - y1) * (1 - y2)
                + (1 - y1) * (2 * y2 - 1) * h_378(y2)
                + (2 * y1 - 1) * h_378(y1) * (1 - y2)
            )
            full_prod = p2_378(y1) * p2_378(y2)
            expected = 1 if (y1 % 2 == 0 and y2 % 2 == 0) else 0
            assert trunc2 % 4 == expected
            assert full_prod % 4 == expected
    # Explicit mod-8 truncation failure at (y1=2, y2=2):
    assert (p2_378(2) * p2_378(2)) % 8 == 1
    trunc_22 = (
        (1 - 2) * (1 - 2)
        + (1 - 2) * 3 * h_378(2)
        + 3 * h_378(2) * (1 - 2)
    )
    assert trunc_22 % 8 == 5 != 1


def pfaffian_exact(mat: list[list[int]]) -> int:
    """Exact recursive integer Pfaffian of a 2n x 2n skew-symmetric matrix."""
    n2 = len(mat)
    if n2 == 0:
        return 1
    assert n2 % 2 == 0
    total = 0
    for j in range(1, n2):
        entry = mat[0][j]
        if entry == 0:
            continue
        sign = 1 if (j - 1) % 2 == 0 else -1
        minor = [
            [mat[r][c] for c in range(1, n2) if c != j]
            for r in range(1, n2)
            if r != j
        ]
        total += sign * entry * pfaffian_exact(minor)
    return total


def kitaev_scaled_ring(sites: int, t2: int, d2: int, mu2: int, twist: int) -> list[list[int]]:
    n2 = 2 * sites
    mat = [[0] * n2 for _ in range(n2)]
    for site in range(sites):
        a = 2 * site
        b = 2 * site + 1
        mat[a][b] = -mu2
        mat[b][a] = mu2
        nb = (site + 1) % sites
        na = 2 * nb
        nb_b = 2 * nb + 1
        sgn = twist if site == sites - 1 else 1
        val1 = sgn * (d2 - t2)
        val2 = sgn * (t2 + d2)
        mat[a][nb_b] += val1
        mat[nb_b][a] -= val1
        mat[b][na] += val2
        mat[na][b] -= val2
    return mat


def verify_majorana_and_fsp_witnesses() -> None:
    # Majorana exact Kitaev ring parity products & 3-site gap-closing zero control.
    for sites in (2, 3, 4):
        p_on_p = pfaffian_exact(kitaev_scaled_ring(sites, 0, 0, -2, 1))
        p_on_m = pfaffian_exact(kitaev_scaled_ring(sites, 0, 0, -2, -1))
        p_in_p = pfaffian_exact(kitaev_scaled_ring(sites, 1, 1, 0, 1))
        p_in_m = pfaffian_exact(kitaev_scaled_ring(sites, 1, 1, 0, -1))
        assert p_on_p * p_on_m == 4**sites
        assert p_in_p * p_in_m == -(4**sites)
    assert pfaffian_exact(kitaev_scaled_ring(3, 1, 1, -2, 1)) == 0

    for twist in (-1, 1):
        ring = kitaev_scaled_ring(3, 1, 0, -2, twist)
        assert (ring[0][3], ring[3][0]) == (-1, 1)
        assert (ring[4][1], ring[1][4]) == (-twist, twist)
    assert pfaffian_exact(kitaev_scaled_ring(3, 1, 0, -2, 1)) == 0
    assert pfaffian_exact(kitaev_scaled_ring(3, 0, 1, -2, 1)) == 14

    # FSP / OpenAI 275-01 non-bipartite 9-cycle vs bipartite 8-cycle.
    n_9_valid = sum(
        1
        for mask in range(1 << 9)
        if all(((mask >> i) & 1) != ((mask >> ((i + 1) % 9)) & 1) for i in range(9))
    )
    n_8_valid = sum(
        1
        for mask in range(1 << 8)
        if all(((mask >> i) & 1) != ((mask >> ((i + 1) % 8)) & 1) for i in range(8))
    )
    assert n_9_valid == 0 and n_8_valid == 2

    # Positive unshifted complementary energy alone cannot certify a spectral lower bound.
    # Projected energy on first coordinate is a = 1, but H = [[1,2],[2,1]] has neg energy.
    def rayleigh(a: int, beta: int, c: int, p: int, q: int) -> Fraction:
        num = a * p * p + 2 * beta * p * q + c * q * q
        den = p * p + q * q
        return Fraction(num, den)

    assert rayleigh(1, 2, 1, 1, 0) == 1
    assert rayleigh(1, 2, 1, 1, -1) == -1
    # For H = [[1,2],[2,5]], completion bounds energy by p^2/5.
    # Normalization changes the bound: the direction (5,-2) rules out 1/5.
    assert rayleigh(1, 2, 5, 5, -2) == Fraction(5, 29) < Fraction(1, 5)
    for p, q in product(range(-5, 6), repeat=2):
        energy = p * p + 4 * p * q + 5 * q * q
        assert 5 * energy == p * p + (2 * p + 5 * q) ** 2
        norm_sq = p * p + q * q
        assert 29 * (6 * energy - norm_sq) == p * p + (12 * p + 29 * q) ** 2


def main() -> None:
    verify_279_exact_factoring_kernels()
    verify_142_ring_lifting_and_orientation()
    verify_378_beigel_tarui_and_linear_check()
    verify_majorana_and_fsp_witnesses()
    print(
        "PASS: containerless_frontier_checks "
        "(279-01 Q<=64 & p=1/4, 142-01 semiprime splits, "
        "378-01 mod4/mod8, Majorana L<=4 & FSP Schur bounds)"
    )


if __name__ == "__main__":
    main()
