import numpy as np
import unittest
from omega_engine_py.omega_homology.smith_normal_form import compute_smith_normal_form


class TestSmithNormalForm(unittest.TestCase):
    def test_2x2_non_divisible_diagonal(self):
        # M = [[2, 0], [0, 3]] -> S = [[1, 0], [0, 6]]
        M = np.array([[2, 0], [0, 3]], dtype=int)
        res = compute_smith_normal_form(M)

        # Verify U @ M @ V == S
        UAV = res.U @ M @ res.V
        np.testing.assert_array_equal(UAV, res.S)

        # Verify diagonal entries
        self.assertEqual(res.S[0, 0], 1)
        self.assertEqual(res.S[1, 1], 6)
        self.assertEqual(res.S[0, 1], 0)
        self.assertEqual(res.S[1, 0], 0)

        # Verify divisibility: S[0, 0] | S[1, 1]
        self.assertEqual(res.S[1, 1] % res.S[0, 0], 0)

    def test_2x2_rank_deficient(self):
        # M = [[1, 1], [1, 1]] -> S = [[1, 0], [0, 0]]
        M = np.array([[1, 1], [1, 1]], dtype=int)
        res = compute_smith_normal_form(M)

        UAV = res.U @ M @ res.V
        np.testing.assert_array_equal(UAV, res.S)
        self.assertEqual(res.S[0, 0], 1)
        self.assertEqual(res.S[1, 1], 0)

    def test_3x3_general_matrix(self):
        M = np.array([[2, 4, 4], [-6, 6, 12], [10, -4, -16]], dtype=int)
        res = compute_smith_normal_form(M)

        UAV = res.U @ M @ res.V
        np.testing.assert_array_equal(UAV, res.S)

        # Verify off-diagonals are zero
        for i in range(3):
            for j in range(3):
                if i != j:
                    self.assertEqual(res.S[i, j], 0)

        # Verify divisibility chain
        diag = [res.S[i, i] for i in range(3) if res.S[i, i] != 0]
        for pair in zip(diag[:-1], diag[1:]):
            self.assertEqual(pair[1] % pair[0], 0)


if __name__ == "__main__":
    unittest.main()
