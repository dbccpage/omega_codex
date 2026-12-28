"""Exact two-qubit check of the endpoint pairing identity.

The matrices are integer. A zero partial trace is an exact zero matrix.
This does not certify the operator-norm enclosure of Theorem 5.10.A.
"""

from __future__ import annotations

import unittest


def kron(a: list[list[int]], b: list[list[int]]) -> list[list[int]]:
    out = [[0] * 4 for _ in range(4)]
    for i in range(2):
        for j in range(2):
            for k in range(2):
                for l in range(2):
                    out[2 * i + k][2 * j + l] = a[i][j] * b[k][l]
    return out


def zeros() -> list[list[int]]:
    return [[0] * 4 for _ in range(4)]


def eye() -> list[list[int]]:
    return [[1 if i == j else 0 for j in range(4)] for i in range(4)]


def add(a: list[list[int]], b: list[list[int]]) -> list[list[int]]:
    return [[a[i][j] + b[i][j] for j in range(4)] for i in range(4)]


def sub(a: list[list[int]], b: list[list[int]]) -> list[list[int]]:
    return [[a[i][j] - b[i][j] for j in range(4)] for i in range(4)]


def scale(c: int, a: list[list[int]]) -> list[list[int]]:
    return [[c * a[i][j] for j in range(4)] for i in range(4)]


def matmul(a: list[list[int]], b: list[list[int]]) -> list[list[int]]:
    out = zeros()
    for i in range(4):
        for k in range(4):
            for j in range(4):
                out[i][j] += a[i][k] * b[k][j]
    return out


def trace(a: list[list[int]]) -> int:
    return sum(a[i][i] for i in range(4))


def partial_over_left(m: list[list[int]]) -> list[list[int]]:
    """Trace out qubit 0. Result is a 2 by 2 integer matrix on qubit 1."""
    out = [[0, 0], [0, 0]]
    for j in range(2):
        for jp in range(2):
            out[j][jp] = m[j][jp] + m[2 + j][2 + jp]
    return out


def partial_over_right(m: list[list[int]]) -> list[list[int]]:
    """Trace out qubit 1. Result is a 2 by 2 integer matrix on qubit 0."""
    out = [[0, 0], [0, 0]]
    for i in range(2):
        for ip in range(2):
            out[i][ip] = m[2 * i][2 * ip] + m[2 * i + 1][2 * ip + 1]
    return out


def embed_right(one: list[list[int]]) -> list[list[int]]:
    """Re-embed a qubit-1 operator as I_0 ⊗ one."""
    i2 = [[1, 0], [0, 1]]
    return kron(i2, one)


def embed_left(one: list[list[int]]) -> list[list[int]]:
    """Re-embed a qubit-0 operator as one ⊗ I_1."""
    i2 = [[1, 0], [0, 1]]
    return kron(one, i2)


def expect(observable: list[list[int]], residual: list[list[int]]) -> int:
    return trace(matmul(observable, residual))


X = [[0, 1], [1, 0]]
Z = [[1, 0], [0, -1]]
I2 = [[1, 0], [0, 1]]
XX = kron(X, X)


class EndpointVisibility(unittest.TestCase):
    def test_xx_is_killed_by_both_endpoint_traces(self) -> None:
        self.assertEqual(partial_over_left(XX), [[0, 0], [0, 0]])
        self.assertEqual(partial_over_right(XX), [[0, 0], [0, 0]])

    def test_joint_residual_preserves_the_pairing(self) -> None:
        observables = [
            eye(),
            kron(X, I2),
            kron(Z, I2),
            kron(I2, Z),
            XX,
            add(kron(Z, I2), kron(I2, X)),
        ]
        for observable in observables:
            eu = embed_right(partial_over_left(observable))
            ew = embed_left(partial_over_right(observable))
            one_step = sub(observable, ew)
            joint = sub(one_step, embed_right(partial_over_left(one_step)))
            self.assertEqual(expect(eu, XX), 0)
            self.assertEqual(expect(ew, XX), 0)
            self.assertEqual(expect(joint, XX), expect(observable, XX))


if __name__ == "__main__":
    unittest.main()
