"""Exact rational Schur-complement Gram completeness audit.

AuthorityEffect: None.
"""

from __future__ import annotations

from collections.abc import Sequence
from fractions import Fraction

from gr_l1.domain.result import DomainError, Err, Ok, Result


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
        except ValueError:
            return Err(
                DomainError("INVALID_RATIONAL", f"Invalid rational {label}: {value!r}"),
                refusal=True,
            )
    return Err(
        DomainError("INVALID_RATIONAL", f"Unsupported type for {label}: {type(value).__name__}"),
        refusal=True,
    )


def _parse_symmetric_gram(
    raw: Sequence[Sequence[object]],
) -> Result[list[list[Fraction]], DomainError]:
    n = len(raw)
    if n == 0:
        return Err(
            DomainError("EMPTY_GRAM", "Gram matrix must be non-empty"),
            refusal=True,
        )
    mat: list[list[Fraction]] = []
    for r_idx, row in enumerate(raw):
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


def gram_residual(
    gram: Sequence[Sequence[object]],
    product_count: object,
) -> Result[dict[str, object], DomainError]:
    """Compute exact Schur-complement residual of fillings orthogonal to connected products."""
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
        {
            "status": "CHECKED_EXACT",
            "independent_product_indices": independent_product_indices,
            "rank_product": rank_product,
            "rank_total": rank_total,
            "additional_independent_directions": additional,
            "complete_for_supplied_connected_preparations": additional == 0,
            "residual_gram": [[str(x) for x in row] for row in residual_block],
            "authority_effect": "None",
        }
    )


__all__ = ["gram_residual"]
