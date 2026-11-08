"""Adversarial stress-testing suite for Trotter characteristic polynomials and response matrices.

Empirically tests dimension invariants, kernel nullity invariance (4M - 1 zero modes),
single negative eigenvalue mode invariance, Cayley-Hamilton algebraic identity p(G) == 0,
Rayleigh quotient closed-form consistency, and fail-closed rejection of singular couplings.

AuthorityEffect: None.
Scope boundaries:
- Evaluated on finite CAR Fock space of dimension 2^4 = 16.
- Physical continuum claims are not asserted from this finite model.
"""
from __future__ import annotations

from fractions import Fraction
import importlib.util
from pathlib import Path
import sys
import unittest

ROOT = Path(__file__).resolve().parents[1]
spec = importlib.util.spec_from_file_location(
    "trotter_characteristic_polynomials",
    ROOT / "scripts" / "trotter_characteristic_polynomials.py",
)
if spec is None or spec.loader is None:
    raise ImportError("Cannot locate scripts/trotter_characteristic_polynomials.py")
trotter = importlib.util.module_from_spec(spec)
spec.loader.exec_module(trotter)


def count_sign_changes(coeffs: list[Fraction]) -> int:
    """Count adjacent sign alternations across non-zero coefficients."""
    signs = [1 if c > 0 else -1 for c in coeffs if c != 0]
    return sum(1 for i in range(len(signs) - 1) if signs[i] != signs[i + 1])


def charpoly_from_matrix(G: list[list[Fraction]]) -> list[Fraction]:
    """Faddeev-LeVerrier characteristic polynomial coefficients from matrix G directly."""
    n = len(G)
    coeffs = [Fraction(0)] * (n + 1)
    coeffs[0] = Fraction(1)
    M_mat = trotter.mat_eye(n)
    for k in range(1, n + 1):
        AM = trotter.mat_mul(G, M_mat)
        ck = -trotter.mat_trace(AM) / Fraction(k)
        coeffs[k] = ck
        if k < n:
            M_mat = trotter.mat_add(AM, trotter.mat_scale(trotter.mat_eye(n), ck))
    return coeffs


def eval_matrix_polynomial(
    G: list[list[Fraction]], coeffs: list[Fraction]
) -> list[list[Fraction]]:
    """Evaluate polynomial with descending coefficients [c_n, ..., c_0] at matrix G via Horner method."""
    n = len(G)
    res = trotter.mat_scale(trotter.mat_eye(n), coeffs[0])
    for c in coeffs[1:]:
        res = trotter.mat_add(
            trotter.mat_mul(G, res), trotter.mat_scale(trotter.mat_eye(n), c)
        )
    return res


def max_abs_entry(matrix: list[list[Fraction]]) -> Fraction:
    """Return maximum absolute value of entries in matrix."""
    return max(abs(x) for row in matrix for x in row)


class TestTrotterAdversarialKernelNullityAndSpectrum(unittest.TestCase):
    """Stress-test kernel nullity (4M-1), negative eigenvalue count (1), and Cayley-Hamilton (p(G)==0)."""

    def test_fuzz_rational_couplings_m1(self) -> None:
        """Fuzz M=1 across 11 diverse rational couplings spanning 4 orders of magnitude."""
        couplings = [
            Fraction(1, 100),
            Fraction(1, 10),
            Fraction(1, 7),
            Fraction(1, 3),
            Fraction(1, 2),
            Fraction(3, 5),
            Fraction(1, 1),
            Fraction(4, 3),
            Fraction(5, 2),
            Fraction(10, 1),
            Fraction(100, 1),
        ]
        M = 1
        expected_dim = 8
        expected_zero_modes = 3  # 4M - 1 = 3
        expected_rank = 5

        for r in couplings:
            with self.subTest(M=M, r=str(r)):
                res = trotter.compute_exact_response_matrix(M, r)
                G = res["matrix"]

                # 1. Dimension check
                self.assertEqual(res["dim_G"], expected_dim)
                self.assertEqual(len(G), expected_dim)

                # 2. Kernel nullity invariance: strictly 4M - 1 = 3
                self.assertEqual(res["zero_modes"], expected_zero_modes)
                self.assertEqual(trotter.matrix_rank(G), expected_rank)

                # 3. Faddeev-LeVerrier characteristic polynomial
                coeffs = charpoly_from_matrix(G)
                self.assertEqual(len(coeffs), expected_dim + 1)
                self.assertEqual(coeffs[0], Fraction(1))

                # Check lowest 3 coefficients are zero (root 0 multiplicity >= 3)
                for k in range(1, expected_zero_modes + 1):
                    self.assertEqual(coeffs[-k], Fraction(0))
                # Check degree 4M - 1 coefficient is non-zero (multiplicity exactly 3)
                self.assertNotEqual(coeffs[-(expected_zero_modes + 1)], Fraction(0))

                # 4. Deflated polynomial q(x) = p(x) / x^3
                q = coeffs[:-expected_zero_modes]
                self.assertEqual(len(q), expected_rank + 1)

                # Count positive and negative roots via Descartes rule of signs for real-rooted q
                pos_changes = count_sign_changes(q)
                q_neg = [c * ((-1) ** (len(q) - 1 - i)) for i, c in enumerate(q)]
                neg_changes = count_sign_changes(q_neg)

                self.assertEqual(
                    pos_changes, 4, f"M=1 r={r} expected 4 positive roots, got {pos_changes}"
                )
                self.assertEqual(
                    neg_changes, 1, f"M=1 r={r} expected 1 negative root, got {neg_changes}"
                )

                # 5. Cayley-Hamilton algebraic identity: p(G) == 0 identically over Fraction
                pG = eval_matrix_polynomial(G, coeffs)
                err = max_abs_entry(pG)
                self.assertEqual(err, Fraction(0), f"Cayley-Hamilton violated for M=1, r={r}")

                # 6. Rayleigh quotient on staggered vector is negative and matches closed form
                r_stag = res["rayleigh_stag"]
                self.assertLess(r_stag, Fraction(0))
                cf_m1 = trotter.closed_form_lambda_stag_m1(r)
                self.assertEqual(r_stag, cf_m1)

    def test_fuzz_rational_couplings_m2(self) -> None:
        """Fuzz M=2 across 9 diverse rational couplings."""
        couplings = [
            Fraction(1, 50),
            Fraction(1, 10),
            Fraction(1, 7),
            Fraction(1, 3),
            Fraction(1, 2),
            Fraction(3, 5),
            Fraction(1, 1),
            Fraction(7, 3),
            Fraction(5, 1),
        ]
        M = 2
        expected_dim = 16
        expected_zero_modes = 7  # 4M - 1 = 7
        expected_rank = 9

        for r in couplings:
            with self.subTest(M=M, r=str(r)):
                res = trotter.compute_exact_response_matrix(M, r)
                G = res["matrix"]

                self.assertEqual(res["dim_G"], expected_dim)
                self.assertEqual(len(G), expected_dim)

                # Kernel nullity invariance: strictly 4M - 1 = 7
                self.assertEqual(res["zero_modes"], expected_zero_modes)
                self.assertEqual(trotter.matrix_rank(G), expected_rank)

                # Characteristic polynomial
                coeffs = charpoly_from_matrix(G)
                self.assertEqual(len(coeffs), expected_dim + 1)
                self.assertEqual(coeffs[0], Fraction(1))

                for k in range(1, expected_zero_modes + 1):
                    self.assertEqual(coeffs[-k], Fraction(0))
                self.assertNotEqual(coeffs[-(expected_zero_modes + 1)], Fraction(0))

                # Deflated polynomial q(x)
                q = coeffs[:-expected_zero_modes]
                self.assertEqual(len(q), expected_rank + 1)

                pos_changes = count_sign_changes(q)
                q_neg = [c * ((-1) ** (len(q) - 1 - i)) for i, c in enumerate(q)]
                neg_changes = count_sign_changes(q_neg)

                self.assertEqual(
                    pos_changes, 8, f"M=2 r={r} expected 8 positive roots, got {pos_changes}"
                )
                self.assertEqual(
                    neg_changes, 1, f"M=2 r={r} expected 1 negative root, got {neg_changes}"
                )

                # Cayley-Hamilton algebraic identity
                pG = eval_matrix_polynomial(G, coeffs)
                err = max_abs_entry(pG)
                self.assertEqual(err, Fraction(0), f"Cayley-Hamilton violated for M=2, r={r}")

                # Rayleigh quotient matches closed form
                r_stag = res["rayleigh_stag"]
                self.assertLess(r_stag, Fraction(0))
                cf_m2 = trotter.closed_form_lambda_stag_m2(r)
                self.assertEqual(r_stag, cf_m2)

    def test_fuzz_rational_couplings_m3(self) -> None:
        """Fuzz M=3 across 7 diverse rational couplings."""
        couplings = [
            Fraction(1, 10),
            Fraction(1, 7),
            Fraction(1, 3),
            Fraction(1, 2),
            Fraction(3, 5),
            Fraction(1, 1),
            Fraction(2, 1),
        ]
        M = 3
        expected_dim = 24
        expected_zero_modes = 11  # 4M - 1 = 11
        expected_rank = 13

        for r in couplings:
            with self.subTest(M=M, r=str(r)):
                res = trotter.compute_exact_response_matrix(M, r)
                G = res["matrix"]

                self.assertEqual(res["dim_G"], expected_dim)
                self.assertEqual(len(G), expected_dim)

                # Kernel nullity invariance: strictly 4M - 1 = 11
                self.assertEqual(res["zero_modes"], expected_zero_modes)
                self.assertEqual(trotter.matrix_rank(G), expected_rank)

                # Characteristic polynomial
                coeffs = charpoly_from_matrix(G)
                self.assertEqual(len(coeffs), expected_dim + 1)
                self.assertEqual(coeffs[0], Fraction(1))

                for k in range(1, expected_zero_modes + 1):
                    self.assertEqual(coeffs[-k], Fraction(0))
                self.assertNotEqual(coeffs[-(expected_zero_modes + 1)], Fraction(0))

                # Deflated polynomial q(x)
                q = coeffs[:-expected_zero_modes]
                self.assertEqual(len(q), expected_rank + 1)

                pos_changes = count_sign_changes(q)
                q_neg = [c * ((-1) ** (len(q) - 1 - i)) for i, c in enumerate(q)]
                neg_changes = count_sign_changes(q_neg)

                self.assertEqual(
                    pos_changes, 12, f"M=3 r={r} expected 12 positive roots, got {pos_changes}"
                )
                self.assertEqual(
                    neg_changes, 1, f"M=3 r={r} expected 1 negative root, got {neg_changes}"
                )

                # Cayley-Hamilton algebraic identity
                pG = eval_matrix_polynomial(G, coeffs)
                err = max_abs_entry(pG)
                self.assertEqual(err, Fraction(0), f"Cayley-Hamilton violated for M=3, r={r}")

                # Staggered Rayleigh quotient is negative
                self.assertLess(res["rayleigh_stag"], Fraction(0))


class TestTrotterAdversarialSingularRejections(unittest.TestCase):
    """Verify that singular or ill-defined inputs fail closed with ValueError."""

    def test_singular_trotter_normalization_rejection(self) -> None:
        """Reject singular normalization coupling r = -M for M in {1, 2, 3, 4}."""
        for M in [1, 2, 3, 4]:
            with self.subTest(M=M):
                with self.assertRaises(ValueError) as ctx:
                    trotter.compute_exact_response_matrix(M, Fraction(-M, 1))
                self.assertIn("singular Trotter normalization", str(ctx.exception))

    def test_singular_closed_form_m1_rejection(self) -> None:
        """Reject singular coupling r = -2 in closed-form M=1 formula."""
        with self.assertRaises(ValueError) as ctx:
            trotter.closed_form_lambda_stag_m1(Fraction(-2, 1))
        self.assertIn("singular rational expression", str(ctx.exception))

    def test_invalid_m_parameter_rejection(self) -> None:
        """Reject non-positive or non-integer values of M."""
        for bad_M in [0, -1, -5]:
            with self.subTest(bad_M=bad_M):
                with self.assertRaises(ValueError) as ctx:
                    trotter.compute_exact_response_matrix(bad_M, Fraction(1, 10))
                self.assertIn("M must be a positive integer", str(ctx.exception))

        for non_int in [1.5, "1", None]:
            with self.subTest(non_int=non_int):
                with self.assertRaises(ValueError) as ctx:
                    trotter.compute_exact_response_matrix(non_int, Fraction(1, 10))  # type: ignore
                self.assertIn("M must be a positive integer", str(ctx.exception))

    def test_invalid_coupling_type_rejection(self) -> None:
        """Reject non-rational or unparseable coupling types."""
        with self.assertRaises(ValueError):
            trotter.exact_rational("invalid_fraction_str")
        with self.assertRaises(ValueError):
            trotter.exact_rational(object())


class TestTrotterAdversarialOracleSensitivity(unittest.TestCase):
    """Stress-test oracle sensitivity via perturbation and negative variance decay."""

    def test_cayley_hamilton_sensitivity_to_perturbation(self) -> None:
        """Verify that Cayley-Hamilton evaluation fails if coefficients are perturbed."""
        res = trotter.compute_exact_response_matrix(1, Fraction(1, 10))
        G = res["matrix"]
        coeffs = charpoly_from_matrix(G)

        # Corrupt leading coefficient
        corrupted_coeffs = coeffs[:]
        corrupted_coeffs[0] += Fraction(1, 1000)
        pG = eval_matrix_polynomial(G, corrupted_coeffs)
        self.assertNotEqual(max_abs_entry(pG), Fraction(0))

        # Corrupt middle coefficient
        corrupted_coeffs = coeffs[:]
        corrupted_coeffs[3] += Fraction(1, 1000)
        pG = eval_matrix_polynomial(G, corrupted_coeffs)
        self.assertNotEqual(max_abs_entry(pG), Fraction(0))

    def test_nullity_sensitivity_to_perturbation(self) -> None:
        """Verify that zero-mode kernel nullity drops under generic symmetric perturbation."""
        res = trotter.compute_exact_response_matrix(1, Fraction(1, 10))
        G = [row[:] for row in res["matrix"]]
        orig_nullity = trotter.matrix_nullity(G)
        self.assertEqual(orig_nullity, 3)

        # Perturb single diagonal entry
        G[0][0] += Fraction(1, 1000)
        perturbed_nullity = trotter.matrix_nullity(G)
        self.assertLess(perturbed_nullity, orig_nullity)

    def test_staggered_negative_variance_decay_m1_m4(self) -> None:
        """Verify strict monotonicity |m1| > |m2| > |m3| > |m4| at r = 1/10."""
        r = Fraction(1, 10)
        res1 = trotter.compute_exact_response_matrix(1, r)
        res2 = trotter.compute_exact_response_matrix(2, r)
        res3 = trotter.compute_exact_response_matrix(3, r)
        res4 = trotter.compute_exact_response_matrix(4, r)

        m1 = res1["rayleigh_stag"]
        m2 = res2["rayleigh_stag"]
        m3 = res3["rayleigh_stag"]
        m4 = res4["rayleigh_stag"]

        self.assertLess(m1, Fraction(0))
        self.assertLess(m2, Fraction(0))
        self.assertLess(m3, Fraction(0))
        self.assertLess(m4, Fraction(0))

        self.assertGreater(abs(m1), abs(m2))
        self.assertGreater(abs(m2), abs(m3))
        self.assertGreater(abs(m3), abs(m4))


if __name__ == "__main__":
    unittest.main()
