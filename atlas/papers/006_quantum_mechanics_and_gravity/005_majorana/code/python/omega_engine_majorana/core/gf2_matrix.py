# SPDX-License-Identifier: Apache-2.0
# Copyright 2026 Jeremy H. Carroll

from __future__ import annotations
from typing import Sequence
from omega_engine_majorana.core.gf2_schema import mod2
from omega_engine_majorana.core.basic_matrix import BasicMatrix

class GF2Matrix:
    """Exact GF(2) matrix type implementing boundary operations and RREF solver.

    All entries are reduced modulo 2. Row operations are executed using bitwise XOR.
    """

    def __init__(self, data: Sequence[Sequence[int]], cols: int | None = None):
        self.data = [[mod2(x) for x in row] for row in data]
        self.rows = len(self.data)

        if cols is not None and (type(cols) is not int or cols < 0):
            raise ValueError("Matrix column count must be a nonnegative integer")
        self.cols = cols if cols is not None else (len(self.data[0]) if self.rows else 0)
        if any(len(row) != self.cols for row in self.data):
            raise ValueError("All matrix rows must have equal length matching the column count")

    @classmethod
    def zeros(cls, rows: int, cols: int) -> "GF2Matrix":
        if rows < 0 or cols < 0:
            raise ValueError("Matrix dimensions must be nonnegative")
        return cls([[0] * cols for _ in range(rows)], cols=cols)

    @classmethod
    def from_basic_matrix(cls, basic: BasicMatrix) -> GF2Matrix:
        """Convert a BasicMatrix[int] to a GF2Matrix."""
        return cls(basic.to_nested(), cols=basic.cols)

    def to_basic_matrix(self) -> BasicMatrix:
        """Convert this GF2Matrix to a BasicMatrix[int]."""
        return BasicMatrix.from_row_major(self.rows, self.cols, (x for row in self.data for x in row))

    def to_list(self) -> list[list[int]]:
        """Return the matrix as a standard list of lists of integers."""
        return [list(row) for row in self.data]

    def shape(self) -> tuple[int, int]:
        """Return the dimensions (rows, cols) of the matrix."""
        return self.rows, self.cols

    def __getitem__(self, index: int) -> list[int]:
        return self.data[index]

    def transpose(self) -> GF2Matrix:
        """Return the transpose of this matrix."""
        if self.rows == 0:
            return GF2Matrix([[] for _ in range(self.cols)], cols=0)
        if self.cols == 0:
            return GF2Matrix([], cols=self.rows)
        transposed_data = [[self.data[r][c] for r in range(self.rows)] for c in range(self.cols)]
        return GF2Matrix(transposed_data)

    def mat_vec_mul(self, vec: Sequence[int]) -> list[int]:
        """Multiply this matrix by a vector modulo 2."""
        if len(vec) != self.cols:
            raise ValueError(
                f"Vector length {len(vec)} does not match matrix columns {self.cols}"
            )
        if self.rows == 0:
            return []
        vec = [mod2(x) for x in vec]
        return [
            mod2(sum(self.data[r][c] & vec[c] for c in range(self.cols)))
            for r in range(self.rows)
        ]

    def rref(self) -> tuple[GF2Matrix, list[int]]:
        """Compute the Reduced Row Echelon Form (RREF) of the matrix.

        Returns:
            A tuple (rref_matrix, pivot_columns).
        """
        augmented = [list(row) for row in self.data]
        pivot_columns: list[int] = []
        pivot_row = 0

        for col in range(self.cols):
            # Locate pivot row containing 1 at or below current pivot_row
            source = next(
                (r for r in range(pivot_row, self.rows) if augmented[r][col]),
                None,
            )
            if source is None:
                continue

            # Swap pivot row
            augmented[pivot_row], augmented[source] = (
                augmented[source],
                augmented[pivot_row],
            )

            # Eliminate entries above and below the pivot
            for r in range(self.rows):
                if r != pivot_row and augmented[r][col]:
                    augmented[r] = [
                        mod2(a ^ b)
                        for a, b in zip(augmented[r], augmented[pivot_row])
                    ]

            pivot_columns.append(col)
            pivot_row += 1

        return GF2Matrix(augmented, cols=self.cols), pivot_columns

    def kernel_basis(self) -> list[list[int]]:
        """Compute a basis for the kernel (nullspace) of this matrix over GF(2).

        Returns:
            A list of vectors (lists of integers) spanning the nullspace.
        """
        if self.cols == 0:
            return []

        rref_mat, pivot_cols = self.rref()
        pivot_set = set(pivot_cols)
        free_cols = [c for c in range(self.cols) if c not in pivot_set]

        # Map each pivot column to the row index that contains the leading 1
        pivot_col_to_row = {}
        for row_idx, col in enumerate(pivot_cols):
            if row_idx < rref_mat.rows:
                pivot_col_to_row[col] = row_idx

        basis: list[list[int]] = []
        for f in free_cols:
            # Create a nullspace basis vector corresponding to free variable f = 1
            v = [0] * self.cols
            v[f] = 1
            for p in pivot_cols:
                row_idx = pivot_col_to_row[p]
                v[p] = rref_mat[row_idx][f]
            basis.append(v)

        return basis

    def solve(self, b: Sequence[int]) -> list[int] | None:
        """Solve Ax = b over GF(2).

        Returns:
            A solution vector of length self.cols, or None if no solution exists.
        """
        if len(b) != self.rows:
            raise ValueError(
                f"Vector length {len(b)} does not match matrix rows {self.rows}"
            )
        b_norm = [mod2(x) for x in b]

        # Build augmented matrix [A | b]
        aug_data = [list(self.data[r]) + [b_norm[r]] for r in range(self.rows)]
        augmented = GF2Matrix(aug_data, cols=self.cols + 1)

        rref_aug, pivot_cols = augmented.rref()

        # Check for consistency: zero coefficients must match zero constant term
        for r in range(self.rows):
            if not any(rref_aug[r][:self.cols]) and rref_aug[r][self.cols]:
                return None

        # Build exact solution
        solution = [0] * self.cols
        for pivot_idx, col in enumerate(pivot_cols):
            if pivot_idx < self.rows:
                solution[col] = rref_aug[pivot_idx][self.cols]

        return solution

    def __repr__(self) -> str:
        return f"GF2Matrix({self.data})"
