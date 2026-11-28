"""Exact rational Schur-complement Gram completeness audit.

AuthorityEffect: None.
"""

from __future__ import annotations

from collections.abc import Sequence
from dataclasses import dataclass
from fractions import Fraction

from gr_l1.domain.result import DomainError, Err, Ok, Result

_DEFAULT_SCOPE = (
    "Scoped to supplied finite family (P, C): certifies completeness or residual "
    "directions only relative to supplied preparations, not unexamined extensions."
)


@dataclass(frozen=True, slots=True)
class GramSchurReport:
    """Typed exact rational Schur-complement completeness report."""

    residual_gram: tuple[tuple[Fraction, ...], ...]
    schur_rank: int
    schur_trace: Fraction
    independent_product_indices: tuple[int, ...]
    rank_product: int
    rank_total: int
    complete_for_supplied_connected_preparations: bool
    scope: str = _DEFAULT_SCOPE
    authority_effect: str = "None"

    def __eq__(self, other: object) -> bool:
        if type(self) is not type(other) or not isinstance(other, GramSchurReport):
            return False
        return (
            self.residual_gram,
            self.schur_rank,
            self.schur_trace,
            self.independent_product_indices,
            self.rank_product,
            self.rank_total,
            self.complete_for_supplied_connected_preparations,
            self.scope,
            self.authority_effect,
        ) == (
            other.residual_gram,
            other.schur_rank,
            other.schur_trace,
            other.independent_product_indices,
            other.rank_product,
            other.rank_total,
            other.complete_for_supplied_connected_preparations,
            other.scope,
            other.authority_effect,
        )

    def __hash__(self) -> int:
        return hash(
            (
                GramSchurReport,
                self.residual_gram,
                self.schur_rank,
                self.schur_trace,
                self.independent_product_indices,
                self.rank_product,
                self.rank_total,
                self.complete_for_supplied_connected_preparations,
                self.scope,
                self.authority_effect,
            )
        )


def _parse_rational(value: object, label: str) -> Result[Fraction, DomainError]:
    if isinstance(value, bool):
        return Err(
            DomainError("BOOL_NOT_ALLOWED", f"{label} must be exact rational, not bool"),
            refusal=True,
        )
    if isinstance(value, float):
        return Err(
            DomainError("FLOAT_NOT_ALLOWED", f"{label} must be exact rational, not float"),
            refusal=True,
        )
    if isinstance(value, (int, Fraction)):
        return Ok(Fraction(value))
    if isinstance(value, str):
        try:
            return Ok(Fraction(value))
        except (ValueError, ZeroDivisionError, OverflowError):
            return Err(
                DomainError("INVALID_RATIONAL", f"Invalid rational {label}: {value!r}"),
                refusal=True,
            )
    return Err(
        DomainError("INVALID_RATIONAL", f"Unsupported type for {label}: {type(value).__name__}"),
        refusal=True,
    )


def _parse_symmetric_gram(
    raw: object,
) -> Result[list[list[Fraction]], DomainError]:
    if isinstance(raw, (str, bytes)) or not isinstance(raw, Sequence):
        return Err(
            DomainError("INVALID_GRAM", "Gram matrix must be a sequence of sequences"),
            refusal=True,
        )
    n = len(raw)
    if n == 0:
        return Err(
            DomainError("EMPTY_GRAM", "Gram matrix must be non-empty"),
            refusal=True,
        )
    mat: list[list[Fraction]] = []
    for r_idx, row in enumerate(raw):
        if isinstance(row, (str, bytes)) or not isinstance(row, Sequence):
            return Err(
                DomainError("INVALID_GRAM", f"Gram row {r_idx} must be a sequence"),
                refusal=True,
            )
        if len(row) != n:
            return Err(
                DomainError("NON_SQUARE_GRAM", f"Gram row {r_idx} has length {len(row)} != {n}"),
                refusal=True,
            )
        parsed_row: list[Fraction] = []
        for c_idx, val in enumerate(row):
            item_res = _parse_rational(val, f"gram[{r_idx}][{c_idx}]")
            if isinstance(item_res, Err):
                return item_res
            parsed_row.append(item_res.value)
        mat.append(parsed_row)
    return _check_gram_symmetry(mat)


def _check_gram_symmetry(
    mat: list[list[Fraction]],
) -> Result[list[list[Fraction]], DomainError]:
    n = len(mat)
    for i in range(n):
        for j in range(i + 1, n):
            if mat[i][j] != mat[j][i]:
                return Err(
                    DomainError(
                        "ASYMMETRIC_GRAM",
                        f"Gram entry ({i},{j})={mat[i][j]} != ({j},{i})={mat[j][i]}",
                    ),
                    refusal=True,
                )
    return Ok(mat)


def _eliminate_psd_block(
    mat: list[list[Fraction]], start: int, stop: int
) -> Result[tuple[int, list[int]], DomainError]:
    """Perform exact PSD Schur elimination across indices [start, stop)."""
    n = len(mat)
    rank = 0
    pivots: list[int] = []
    for k in range(start, stop):
        pivot = mat[k][k]
        if pivot < 0:
            return Err(
                DomainError("INDEFINITE_GRAM", f"Negative Schur pivot {pivot} at index {k}"),
                refusal=True,
            )
        if pivot == 0:
            if any(mat[k][j] != 0 for j in range(k, n)):
                return Err(
                    DomainError(
                        "INDEFINITE_GRAM",
                        f"Zero Schur pivot at index {k} has nonzero off-diagonal entry",
                    ),
                    refusal=True,
                )
            continue
        rank += 1
        pivots.append(k)
        row_k = mat[k][:]
        for i in range(k + 1, n):
            factor = row_k[i] / pivot
            if factor == 0:
                continue
            for j in range(i, n):
                delta = factor * row_k[j]
                mat[i][j] -= delta
                if i != j:
                    mat[j][i] = mat[i][j]
    return Ok((rank, pivots))


def _compute_schur_blocks(
    gram: Sequence[Sequence[object]],
    product_count: object,
) -> Result[tuple[tuple[int, ...], int, int, int, list[list[Fraction]]], DomainError]:
    if isinstance(product_count, bool) or not isinstance(product_count, int):
        return Err(
            DomainError("INVALID_PRODUCT_COUNT", "product_count must be an integer, not bool"),
            refusal=True,
        )
    gram_res = _parse_symmetric_gram(gram)
    if isinstance(gram_res, Err):
        return gram_res
    work = gram_res.value
    n = len(work)
    if product_count < 0 or product_count > n:
        return Err(
            DomainError(
                "OUT_OF_RANGE_PRODUCT_COUNT",
                f"product_count={product_count} outside [0, {n}]",
            ),
            refusal=True,
        )

    rp_res = _eliminate_psd_block(work, 0, product_count)
    if isinstance(rp_res, Err):
        return rp_res
    rank_product, independent_product_indices = rp_res.value

    residual_block = [
        [work[i][j] for j in range(product_count, n)] for i in range(product_count, n)
    ]
    rf_res = _eliminate_psd_block(work, product_count, n)
    if isinstance(rf_res, Err):
        return rf_res
    additional, _ = rf_res.value
    rank_total = rank_product + additional
    return Ok(
        (
            tuple(independent_product_indices),
            rank_product,
            rank_total,
            additional,
            residual_block,
        )
    )


def gram_residual(
    gram: Sequence[Sequence[object]],
    product_count: object,
) -> Result[dict[str, object], DomainError]:
    """Compute exact Schur-complement residual of fillings orthogonal to connected products."""
    blocks_res = _compute_schur_blocks(gram, product_count)
    if isinstance(blocks_res, Err):
        return blocks_res
    indep_idx, rank_product, rank_total, additional, residual_block = blocks_res.value

    return Ok(
        {
            "status": "CHECKED_EXACT",
            "independent_product_indices": list(indep_idx),
            "rank_product": rank_product,
            "rank_total": rank_total,
            "additional_independent_directions": additional,
            "complete_for_supplied_connected_preparations": additional == 0,
            "residual_gram": [[str(x) for x in row] for row in residual_block],
            "authority_effect": "None",
        }
    )


def gram_schur_report(
    gram: Sequence[Sequence[object]],
    product_count: object,
) -> Result[GramSchurReport, DomainError]:
    """Compute typed exact rational Schur-complement report with residual rank and trace."""
    blocks_res = _compute_schur_blocks(gram, product_count)
    if isinstance(blocks_res, Err):
        return blocks_res
    indep_idx, rank_product, rank_total, additional, residual_block = blocks_res.value
    schur_trace = sum(
        (residual_block[i][i] for i in range(len(residual_block))),
        Fraction(0, 1),
    )
    return Ok(
        GramSchurReport(
            residual_gram=tuple(tuple(row) for row in residual_block),
            schur_rank=additional,
            schur_trace=schur_trace,
            independent_product_indices=indep_idx,
            rank_product=rank_product,
            rank_total=rank_total,
            complete_for_supplied_connected_preparations=additional == 0,
        )
    )


def _parse_vector_family(
    vectors: object,
    label: str,
    expected_dim: int | None,
) -> Result[tuple[list[list[Fraction]], int | None], DomainError]:
    if isinstance(vectors, (str, bytes)) or not isinstance(vectors, Sequence):
        return Err(
            DomainError("INVALID_VECTOR_FAMILY", f"{label} must be a sequence of vectors"),
            refusal=True,
        )
    parsed: list[list[Fraction]] = []
    dim = expected_dim
    for v_idx, vec in enumerate(vectors):
        if isinstance(vec, (str, bytes)) or not isinstance(vec, Sequence):
            return Err(
                DomainError("INVALID_VECTOR_FAMILY", f"{label}[{v_idx}] must be a sequence"),
                refusal=True,
            )
        if dim is None:
            dim = len(vec)
        elif len(vec) != dim:
            return Err(
                DomainError(
                    "DIMENSION_MISMATCH",
                    f"{label}[{v_idx}] has length {len(vec)} != {dim}",
                ),
                refusal=True,
            )
        row: list[Fraction] = []
        for c_idx, val in enumerate(vec):
            item_res = _parse_rational(val, f"{label}[{v_idx}][{c_idx}]")
            if isinstance(item_res, Err):
                return item_res
            row.append(item_res.value)
        parsed.append(row)
    return Ok((parsed, dim))


def gram_schur_from_vectors(
    product_vectors: Sequence[Sequence[object]],
    connected_vectors: Sequence[Sequence[object]],
) -> Result[GramSchurReport, DomainError]:
    """Build exact Gram matrix from (P, C) rational vectors and compute GramSchurReport."""
    p_res = _parse_vector_family(product_vectors, "product_vectors", None)
    if isinstance(p_res, Err):
        return p_res
    p_vecs, dim = p_res.value

    c_res = _parse_vector_family(connected_vectors, "connected_vectors", dim)
    if isinstance(c_res, Err):
        return c_res
    c_vecs, _ = c_res.value

    all_vecs = p_vecs + c_vecs
    if not all_vecs:
        return Err(
            DomainError("EMPTY_GRAM", "At least one product or connected vector is required"),
            refusal=True,
        )
    gram: list[list[Fraction]] = [
        [
            sum((x * y for x, y in zip(u, v, strict=True)), Fraction(0, 1))
            for v in all_vecs
        ]
        for u in all_vecs
    ]
    return gram_schur_report(gram, len(p_vecs))


__all__ = [
    "GramSchurReport",
    "gram_residual",
    "gram_schur_from_vectors",
    "gram_schur_report",
]
