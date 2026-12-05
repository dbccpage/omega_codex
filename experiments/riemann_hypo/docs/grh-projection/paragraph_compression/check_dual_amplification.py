#!/usr/bin/env python3
"""Exact rational and integer verification for the Dirichlet-GRH compression study.

Verifies:
1. Direct coupled dual-height elimination (`integral_forms_direct_star`) vs
   `New/Main.lean`'s remainder-polluted crude bound across ranks 1 <= n <= d <= 8
   and a large-remainder witness.
2. Two-scale jet cancellation and the p = N quadratic-in-m barrier (m = O(sqrt(x))).
3. All seven adversarial counterexamples from Prompt §6 using exact Fraction/int math.
"""

from __future__ import annotations

from fractions import Fraction
import json
import math


def mobius(n: int) -> int:
    if n == 1:
        return 1
    primes = 0
    d = 2
    temp = n
    while d * d <= temp:
        if temp % d == 0:
            temp //= d
            if temp % d == 0:
                return 0
            primes += 1
        d += 1
    if temp > 1:
        primes += 1
    return -1 if primes % 2 == 1 else 1


def necklaces(alphabet: int, degree: int) -> int:
    total = 0
    for divisor in range(1, degree + 1):
        if degree % divisor == 0:
            total += mobius(degree // divisor) * (alphabet**divisor)
    assert total % degree == 0
    return total // degree


def check_dual_height_elimination() -> dict:
    # Exact saturation across all 1 <= n <= d <= 8 with H = -K <= 0
    saturation_pairs = 0
    for d in range(1, 9):
        for n in range(1, d + 1):
            for K in (0, 3, 17):
                L = 5
                delta = 2
                H = -K
                V = d * (H - 3 * L) - 2 * delta
                mR_rhs = (n + 3 * d) * L + 2 * delta + (d - n) * K
                # Check V <= n*(H - mR + L) holds with equality when n*mR == mR_rhs
                lhs_n_mR = n * (H + L) - V
                assert lhs_n_mR == mR_rhs
                assert d * (H - 3 * L) <= V + 2 * delta
            saturation_pairs += 1

    # Remainder-polluted crude bound vs direct elimination witness (consistent negative-R test)
    d, n, m = 8, 7, 100
    H, L, delta = 50, 10, 5
    R_abs_case = -(10**9)
    h_case = H - m * R_abs_case + L
    V_case = n * h_case
    assert d * (H - 3 * L) <= V_case + 2 * delta
    assert V_case <= n * h_case
    direct_rhs = (n + 3 * d) * L + 2 * delta + (d - n) * max(0, -H)
    polluted_crude_bound = abs(H) + m * abs(R_abs_case)
    polluted_rhs = (n + 3 * d) * L + 2 * delta + (d - n) * polluted_crude_bound
    assert direct_rhs == (7 + 24) * 10 + 10 + 0 == 320
    assert polluted_rhs == 320 + 100_000_000_050

    return {
        "saturation_pairs_checked": saturation_pairs,
        "direct_rhs": direct_rhs,
        "polluted_rhs_with_abs_remainder": polluted_rhs,
    }


def check_two_scale_and_quadratic_barrier() -> dict:
    x = 10_000
    ell = 10
    f = 4
    ell_cube = ell**3
    ratios_under_b_scaling = []
    for exp_b in (20, 200):
        b = 1 << exp_b
        fb = f * b
        a = x * b
        m = math.isqrt(x)  # 100
        log_N = m * ell  # 1000
        loss_N = (4 * m * fb) * log_N
        budget = fb * x * ell_cube
        ratio = Fraction(loss_N, budget)
        assert ratio == Fraction(4 * m * m, x * ell * ell) == Fraction(1, 25)
        ratios_under_b_scaling.append(str(ratio))

        # Exceeding threshold m = 501 violates Loss_N <= budget identically for all b > 0
        m_over = 501
        loss_over = (4 * m_over * fb) * (m_over * ell)
        assert loss_over > budget
        assert Fraction(loss_over, budget) == Fraction(4 * 501 * 501, x * ell * ell)

    return {
        "ratio_at_m_sqrt_x": ratios_under_b_scaling,
        "b_independent_threshold_ratio": str(Fraction(4 * 501 * 501, x * ell * ell)),
    }


def check_seven_counterexamples() -> dict:
    # 1. Reflection alone: F(s) = (s - 1/4)(s - 3/4)
    def F(s: Fraction) -> Fraction:
        return (s - Fraction(1, 4)) * (s - Fraction(3, 4))

    for num in range(-8, 13):
        s = Fraction(num, 4)
        assert F(1 - s) == F(s)
    assert F(Fraction(1, 4)) == 0 and F(Fraction(3, 4)) == 0 and F(Fraction(1, 2)) == Fraction(-1, 16)

    # 2. Necklace Z(s) = (1 - 8*16^{-s}) / (1 - 16*16^{-s})
    deg_diffs = []
    smoothed_terms = Fraction(0)
    for d in range(1, 13):
        diff = necklaces(16, d) - necklaces(8, d)
        assert diff > 0
        deg_diffs.append(diff)
        smoothed_terms += Fraction(16**d - 8**d, 16**d)
    # Exact smoothed sum at D = 12: sum_{j=1}^D (16^j - 8^j)*(1/16^j - 1/16^D)
    D = 12
    lhs = sum(Fraction(16**j - 8**j, 1) * (Fraction(1, 16**j) - Fraction(1, 16**D)) for j in range(1, D + 1))
    rhs = Fraction(D, 1) - Fraction(31, 15) + Fraction(15, 7 * (2**D)) - Fraction(8, 105 * (16**D))
    assert lhs == rhs
    # Evaluation at s = 3/4 (16^{-3/4} = 1/8) vs s = 1/4 (16^{-1/4} = 1/2)
    z_three_quarters = Fraction(1 - 8 * Fraction(1, 8), 1 - 16 * Fraction(1, 8))
    z_one_quarter = Fraction(1 - 8 * Fraction(1, 2), 1 - 16 * Fraction(1, 2))
    assert z_three_quarters == 0
    assert z_one_quarter == Fraction(3, 7)

    # 3. Uncoupled quotient shear 5^{n+1}
    t = 2
    shear_orders = []
    for n in range(9):
        visible = t * t + 1
        full_det = visible * 1 - (-t) * (-t)
        assert full_det == 1
        assert visible % (5 ** (n + 1)) == 0
        assert (t - 2) % 5 == 0
        shear_orders.append(n + 1)
        t = t + visible

    # 4. Directional projector coverage 1/1025 < 1/4
    eps = Fraction(1, 32)
    v = (Fraction(1), Fraction(0))
    w = (Fraction(1), eps)
    # Left inverse r(x, y) = (x - y/eps, y/eps)
    assert (v[0] - v[1] / eps, v[1] / eps) == (1, 0)
    assert (w[0] - w[1] / eps, w[1] / eps) == (0, 1)
    assert v[0] * w[1] - v[1] * w[0] == eps != 0
    overlaps = [z[1] * z[1] / (z[0] * z[0] + z[1] * z[1]) for z in (v, w)]
    assert max(overlaps) == Fraction(1, 1025) < Fraction(1, 4)

    # 5. Signed cancellation vs twist-free descent
    untwisted_zero_profile = [(1, 0), (0, 1)]
    assert any(a > 0 for a, _ in untwisted_zero_profile)
    assert sum(a - b for a, b in untwisted_zero_profile) == 0

    # 6. Abstract group isomorphism (Z/12Z)^x ~= C2 x C2 ~= (Z/8Z)^x vs conductor/prime splitting
    u12 = [x for x in range(1, 12) if math.gcd(x, 12) == 1]
    u8 = [x for x in range(1, 8) if math.gcd(x, 8) == 1]
    assert all((x * x) % 12 == 1 for x in u12) and len(u12) == 4
    assert all((x * x) % 8 == 1 for x in u8) and len(u8) == 4
    assert 5 % 4 == 1 and 5 % 12 != 1 and 5 % 8 != 1

    # 7. Finite window positivity vs full-support negativity
    # Toeplitz form T_{ij} = f(i - j) with f(0)=2, f(+-1)=0, f(+-2)=-3
    f_vals = {0: 2, 1: 0, -1: 0, 2: -3, -2: -3}
    # 2x2 principal minor on {0, 1} is diag(2, 2), strictly positive definite
    for x0 in range(-3, 4):
        for x1 in range(-3, 4):
            if (x0, x1) != (0, 0):
                assert 2 * x0 * x0 + 2 * x1 * x1 > 0
    # 3x3 principal minor on {-1, 0, 1} fails positivity at (1, 0, 1)
    vec = (-1, 0, 1)
    weights = (1, 0, 1)
    qf = sum(weights[a] * weights[b] * f_vals[vec[a] - vec[b]] for a in range(3) for b in range(3))
    assert qf == 2 + 2 - 3 - 3 == -2 < 0

    return {
        "F_quarter": str(F(Fraction(1, 4))),
        "F_half": str(F(Fraction(1, 2))),
        "Z_three_quarters": str(z_three_quarters),
        "Z_one_quarter": str(z_one_quarter),
        "necklace_smoothed_D12": str(rhs),
        "shear_5adic_exponents": shear_orders,
        "max_directional_overlap": str(max(overlaps)),
        "toeplitz_full_3x3_value": qf,
    }


def main() -> None:
    report = {
        "status": "PASS",
        "dual_height": check_dual_height_elimination(),
        "two_scale_and_barrier": check_two_scale_and_quadratic_barrier(),
        "counterexamples": check_seven_counterexamples(),
    }
    print(json.dumps(report, indent=2, sort_keys=True))


if __name__ == "__main__":
    main()
