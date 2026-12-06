# The next χ₄ calculation, as far as it typechecks

The target named in `DIRICHLET_STRIP_DEBATE.md` is

\[
\Bigl|\sum_{n \le x} \Lambda(n)\chi_4(n)\Bigr| \le C_\varepsilon x^{1/2+\varepsilon}
\]

for every \(\varepsilon > 0\) and all sufficiently large \(x\). That bound is not proved. It is not a consequence of the triangle inequality, and it is not the finite identity `chi4PrimeSumTo 20 = -1`.

What is proved, in `DirichletC0.lean` and in `chi4_lambda_sum.rs`, is the integer shadow of that sum. \(\chi_4(2^k) = 0\), so even prime powers contribute nothing. On odd prime powers, \(\chi_4 = \pm 1\). Therefore the absolute value of the sign sum is at most the number of odd prime powers. At \(x = 30\) that count \(N\) satisfies \(N^2 > 30\), so \(N > \sqrt{30}\). The triangle majorant already exceeds \(x^{1/2}\). Cancellation in the weights \(\log p\), not the triangle inequality, would be required for a square-root bound.

The prime sum through 20 and the prime-power sum through 20 are different integers (`prime_sum_differs_from_prime_power_sum`). The extra prime powers are the gap between `signedPrime` and `chi4PrimePowerTerm`.

The strip implication is unchanged. The point \(\sigma = 3/4\) still has \(D(3/4, 1/2) = 1/16\). `CLAIM-RH` stays open.

Declarations: `chi4_even_zero`, `signed_within_majorant_at_thirty`, `counting_majorant_exceeds_square_root`, `prime_sum_differs_from_prime_power_sum`.
