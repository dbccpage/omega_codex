"""Exact rational positive-semidefinite Gram Schur completeness auditor.

Pure Python standard library only (zero numpy/scipy imports). AuthorityEffect: None.

Given a symmetric positive-semidefinite (PSD) rational Gram matrix whose first
``product_count`` rows/columns represent product-boundary preparations, computes
the exact orthogonal-projection residual Gram matrix (generalized Schur
complement ``S = G_CC - G_CP G_PP^+ G_PC`` via independent pivot columns of
``G_PP``, with no floating-point pseudoinverse) and certifies whether the
remaining preparations lie in the span of the supplied product preparations.
"""

from __future__ import annotations

from collections.abc import Sequence
from dataclasses import dataclass
from fractions import Fraction

from gr_l1.domain.result import DomainError, Err, Ok, Result


@dataclass(frozen=True, slots=True)
class GramSchurCertificate:
    """Exact rational Schur-complement completeness certificate on finite Gram data."""

    independent_product_indices: tuple[int, ...]
    residual_gram: tuple[tuple[Fraction, ...], ...]
    rank_product: int
    rank_total: int
    additional_independent_directions: int
    complete_for_supplied_connected_preparations: bool
    scope: str = "Only the supplied finite Gram data; no conclusion about omitted preparations"
    authority_effect: str = "None"

    def __eq__(self, other: object) -> bool:
        if type(self) is not type(other) or not isinstance(other, GramSchurCertificate):
            return False
        return (
            self.independent_product_indices,
            self.residual_gram,
            self.rank_product,
            self.rank_total,
            self.additional_independent_directions,
            self.complete_for_supplied_connected_preparations,
            self.scope,
            self.authority_effect,
        ) == (
            other.independent_product_indices,
            other.residual_gram,
            other.rank_product,
            other.rank_total,
            other.additional_independent_directions,
            other.complete_for_supplied_connected_preparations,
            other.scope,
            other.authority_effect,
        )

    def __hash__(self) -> int:
        return hash(
            (
                self.independent_product_indices,
                self.residual_gram,
                self.rank_product,
                self.rank_total,
                self.additional_independent_directions,
                self.complete_for_supplied_connected_preparations,
                self.scope,
                self.authority_effect,
            )
        )

    def to_dict(self) -> dict[str, object]:
        """Serialize to the canonical string-rational JSON dictionary schema."""
        return {
            "independent_product_indices": list(self.independent_product_indices),
            "residual_gram": [[str(x) for x in row] for row in self.residual_gram],
            "rank_product": self.rank_product,
            "rank_total": self.rank_total,
            "additional_independent_directions": self.additional_independent_directions,
            "complete_for_supplied_connected_preparations": (
                self.complete_for_supplied_connected_preparations
            ),
            "scope": self.scope,
        }


def _parse_rational_entry(value: object) -> Result[Fraction, DomainError]:
    if isinstance(value, (bool, float)):
        return Err(
            DomainError(
                code="NON_EXACT_GRAM_ENTRY",
                message=(
                    "Use integers, Fractions, or rational strings, "
                    "not floating or boolean values"
                ),
            ),
            refusal=True,
        )
    if isinstance(value, (int, Fraction)):
        return Ok(Fraction(value))
    if isinstance(value, str):
        try:
            return Ok(Fraction(value))
        except (ValueError, ZeroDivisionError) as exc:
            return Err(
                DomainError(
                    code="INVALID_RATIONAL_STRING",
                    message=f"Invalid rational Gram entry {value!r}: {exc}",
                ),
                refusal=True,
            )
    return Err(
        DomainError(
            code="UNSUPPORTED_GRAM_ENTRY_TYPE",
            message=f"Unsupported Gram matrix entry type: {type(value).__name__}",
        ),
        refusal=True,
    )


def _parse_square_matrix(
    values: Sequence[Sequence[object]],
) -> Result[list[list[Fraction]], DomainError]:
    if isinstance(values, (str, bytes)) or not isinstance(values, Sequence):
        return Err(
            DomainError(
                code="INVALID_GRAM_MATRIX",
                message="Gram matrix must be a sequence of rows",
            ),
            refusal=True,
        )
    n = len(values)
    parsed: list[list[Fraction]] = []
    for row in values:
        if isinstance(row, (str, bytes)) or not isinstance(row, Sequence) or len(row) != n:
            return Err(
                DomainError(
                    code="NON_SQUARE_GRAM_MATRIX",
                    message="Gram matrix must be square with equal row lengths",
                ),
                refusal=True,
            )
        parsed_row: list[Fraction] = []
        for item in row:
            res = _parse_rational_entry(item)
            if isinstance(res, Err):
                return res
            parsed_row.append(res.value)
        parsed.append(parsed_row)
    return Ok(parsed)


def _eliminate_pivot_row(r: list[list[Fraction]], pivot_row: int, col: int) -> None:
    scale = r[pivot_row][col]
    r[pivot_row] = [x / scale for x in r[pivot_row]]
    for k in range(len(r)):
        if k != pivot_row and r[k][col] != 0:
            factor = r[k][col]
            r[k] = [x - factor * y for x, y in zip(r[k], r[pivot_row], strict=True)]


def pivot_columns(a: Sequence[Sequence[Fraction]]) -> list[int]:
    """Return independent pivot column indices in exact reduced row-echelon order."""
    if not a or not a[0]:
        return []
    r = [list(row) for row in a]
    n, m = len(r), len(r[0])
    pivots: list[int] = []
    row = 0
    for col in range(m):
        k = next((idx for idx in range(row, n) if r[idx][col] != 0), None)
        if k is None:
            continue
        r[row], r[k] = r[k], r[row]
        _eliminate_pivot_row(r, row, col)
        pivots.append(col)
        row += 1
        if row == n:
            break
    return pivots


def inverse_rational(
    a: Sequence[Sequence[Fraction]],
) -> Result[list[list[Fraction]], DomainError]:
    """Invert a nonsingular square rational matrix via exact Gauss-Jordan elimination."""
    n = len(a)
    if any(len(row) != n for row in a):
        return Err(
            DomainError(code="NON_SQUARE_INVERSE", message="Inverse requires a square matrix"),
            refusal=True,
        )
    r = [list(row) + [Fraction(int(i == j)) for j in range(n)] for i, row in enumerate(a)]
    for i in range(n):
        k = next((idx for idx in range(i, n) if r[idx][i] != 0), None)
        if k is None:
            return Err(DomainError(code="SINGULAR_INVERSE", message="Singular inverse"))
        r[i], r[k] = r[k], r[i]
        _eliminate_pivot_row(r, i, i)
    return Ok([row[n:] for row in r])


def _is_symmetric_square(a: Sequence[Sequence[Fraction]]) -> bool:
    n = len(a)
    if any(len(row) != n for row in a):
        return False
    return not any(a[i][j] != a[j][i] for i in range(n) for j in range(i + 1, n))


def _update_schur_submatrix(r: list[list[Fraction]], i: int, pivot: Fraction) -> None:
    n = len(r)
    for j in range(i + 1, n):
        for k in range(j, n):
            val = r[j][k] - r[j][i] * r[i][k] / pivot
            r[j][k] = val
            r[k][j] = val
    for j in range(i + 1, n):
        r[j][i] = Fraction(0)
        r[i][j] = Fraction(0)


def is_symmetric_psd(a: Sequence[Sequence[Fraction]]) -> bool:
    """Check exact symmetry and positive semidefiniteness including zero-pivot rows."""
    if not _is_symmetric_square(a):
        return False
    n = len(a)
    r = [list(row) for row in a]
    for i in range(n):
        pivot = r[i][i]
        if pivot < 0:
            return False
        if pivot == 0:
            if any(r[i][j] != 0 for j in range(i + 1, n)):
                return False
            continue
        _update_schur_submatrix(r, i, pivot)
    return True


def _schur_complement_block(
    g: Sequence[Sequence[Fraction]],
    independent: Sequence[int],
    inv_gi: Sequence[Sequence[Fraction]],
    product_count: int,
) -> list[list[Fraction]]:
    connected = range(product_count, len(g))
    return [
        [
            g[c][d]
            - sum(
                (
                    g[c][i] * inv_gi[u][v] * g[j][d]
                    for u, i in enumerate(independent)
                    for v, j in enumerate(independent)
                ),
                Fraction(0),
            )
            for d in connected
        ]
        for c in connected
    ]


def evaluate_gram_residual(
    values: Sequence[Sequence[object]],
    product_count: int,
) -> Result[GramSchurCertificate, DomainError]:
    """Compute a typed ``GramSchurCertificate`` via Railway-Oriented Programming."""
    mat_res = _parse_square_matrix(values)
    if isinstance(mat_res, Err):
        return mat_res
    g = mat_res.value
    n = len(g)
    if (
        isinstance(product_count, bool)
        or not isinstance(product_count, int)
        or not (0 <= product_count <= n)
    ):
        return Err(
            DomainError(
                code="INVALID_PRODUCT_COUNT",
                message="product_count must be an integer between zero and matrix size",
            ),
            refusal=True,
        )
    if not is_symmetric_psd(g):
        return Err(
            DomainError(
                code="GRAM_NOT_SYMMETRIC_PSD",
                message="Input Gram matrix is not symmetric positive semidefinite",
            ),
            refusal=True,
        )
    pp = [row[:product_count] for row in g[:product_count]]
    independent = pivot_columns(pp)
    gi = [[g[i][j] for j in independent] for i in independent]
    inv_res = inverse_rational(gi)
    if isinstance(inv_res, Err):
        return inv_res
    s = _schur_complement_block(g, independent, inv_res.value, product_count)
    rank_p = len(independent)
    rank_g = len(pivot_columns(g))
    rank_s = len(pivot_columns(s))
    if not is_symmetric_psd(s):
        return Err(
            DomainError(
                code="SCHUR_RESIDUAL_NOT_PSD",
                message="Schur complement residual failed positive semidefinite check",
            )
        )
    if rank_g != rank_p + rank_s:
        return Err(
            DomainError(
                code="SCHUR_RANK_IDENTITY_FAILED",
                message="Schur rank identity failed",
            )
        )
    return Ok(
        GramSchurCertificate(
            independent_product_indices=tuple(independent),
            residual_gram=tuple(tuple(row) for row in s),
            rank_product=rank_p,
            rank_total=rank_g,
            additional_independent_directions=rank_s,
            complete_for_supplied_connected_preparations=(rank_s == 0),
        )
    )


def gram_residual(
    values: Sequence[Sequence[object]],
    product_count: int,
) -> dict[str, object]:
    """Return the exact Schur-complement Gram residual dictionary or raise ``ValueError``."""
    res = evaluate_gram_residual(values, product_count)
    if isinstance(res, Err):
        raise ValueError(res.error.message)
    return res.value.to_dict()


__all__ = [
    "GramSchurCertificate",
    "evaluate_gram_residual",
    "gram_residual",
    "inverse_rational",
    "is_symmetric_psd",
    "pivot_columns",
]
