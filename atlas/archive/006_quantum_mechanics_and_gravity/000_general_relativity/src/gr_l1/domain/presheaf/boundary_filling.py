"""Generate one finite filling family and test its Gram completeness.

The held-out connected filling is the constant ``HELD_OUT_CONNECTED_FILLING``.
It is fixed before any residual or Schur function runs.

AuthorityEffect: None.
"""

from __future__ import annotations

from collections.abc import Sequence
from dataclasses import dataclass
from fractions import Fraction

from gr_l1.domain.geometry.two_patch_carrier import (
    ATLAS_PACKET,
    IMPLEMENTATION_BASE,
    SOURCE_REVISION,
    VERTICES_K,
)
from gr_l1.domain.result import DomainError, Err, Ok, Result
from gr_l1.domain.solvers.gram_audit import (
    GramSchurReport,
    gram_schur_from_vectors,
    gram_schur_report,
)

HELD_OUT_CONNECTED_FILLING: tuple[int, int, int] = (2, 1, 1)
IN_SPAN_FILLING: tuple[int, int, int] = (2, 1, 0)
OUT_OF_SPAN_FILLING: tuple[int, int, int] = (0, 0, 2)
PRODUCT_PREPARATIONS: tuple[tuple[int, int, int], ...] = (
    (1, 0, 0),
    (0, 1, 0),
    (1, 1, 0),
)
NULL_COEFFICIENTS: tuple[int, int, int] = (-1, -1, 1)
CONNECTED_FAMILY: tuple[tuple[int, int, int], ...] = (
    IN_SPAN_FILLING,
    HELD_OUT_CONNECTED_FILLING,
    OUT_OF_SPAN_FILLING,
)
REVIEW_RESIDUAL_GRAM: tuple[tuple[Fraction, ...], ...] = (
    (Fraction(0), Fraction(0), Fraction(0)),
    (Fraction(0), Fraction(1), Fraction(2)),
    (Fraction(0), Fraction(2), Fraction(4)),
)
_POSITIVITY_SAMPLES: tuple[tuple[int, int, int], ...] = (
    (1, 0, 0),
    (0, 1, 0),
    (0, 0, 1),
    (0, 0, 0),
    (-1, 2, -3),
    HELD_OUT_CONNECTED_FILLING,
)


def counting_inner(
    left: Sequence[int | Fraction],
    right: Sequence[int | Fraction],
) -> Fraction:
    """Return the counting inner product on the shared boundary sites."""
    return sum(
        (Fraction(a) * Fraction(b) for a, b in zip(left, right, strict=True)),
        Fraction(0),
    )


def gram_by_counting_inner(
    vectors: Sequence[Sequence[int | Fraction]],
) -> tuple[tuple[Fraction, ...], ...]:
    """Build the Gram matrix from the counting inner product alone."""
    return tuple(
        tuple(counting_inner(left, right) for right in vectors) for left in vectors
    )


def _combine(
    coefficients: Sequence[int],
    vectors: Sequence[Sequence[int]],
) -> tuple[Fraction, ...]:
    width = len(vectors[0])
    return tuple(
        sum(
            (
                Fraction(coefficients[index]) * Fraction(vectors[index][coord])
                for index in range(len(vectors))
            ),
            Fraction(0),
        )
        for coord in range(width)
    )


def _solve_2x2(
    gram: tuple[tuple[Fraction, ...], ...],
    moments: tuple[Fraction, Fraction],
) -> Result[tuple[Fraction, Fraction], DomainError]:
    determinant = gram[0][0] * gram[1][1] - gram[0][1] * gram[1][0]
    if determinant == 0:
        return Err(
            DomainError("SINGULAR_PRODUCT_GRAM", "Independent product Gram is singular"),
            refusal=True,
        )
    alpha0 = (moments[0] * gram[1][1] - gram[0][1] * moments[1]) / determinant
    alpha1 = (gram[0][0] * moments[1] - moments[0] * gram[1][0]) / determinant
    return Ok((alpha0, alpha1))


def direct_product_residual(
    filling: Sequence[int],
    independent: Sequence[Sequence[int]],
) -> Result[tuple[Fraction, ...], DomainError]:
    """Project one filling off the independent product columns."""
    if len(independent) != 2:
        return Err(
            DomainError("QUOTIENT_RANK", "This witness keeps two independent product columns"),
            refusal=True,
        )
    moments = tuple(counting_inner(column, filling) for column in independent)
    gram = gram_by_counting_inner(independent)
    solved = _solve_2x2(gram, (moments[0], moments[1]))
    if isinstance(solved, Err):
        return solved
    alpha = solved.value
    width = len(filling)
    reconstructed = tuple(
        sum(
            (alpha[column] * Fraction(independent[column][coord]) for column in range(2)),
            Fraction(0),
        )
        for coord in range(width)
    )
    return Ok(
        tuple(Fraction(filling[coord]) - reconstructed[coord] for coord in range(width))
    )


def _positive_on_samples() -> bool:
    for sample in _POSITIVITY_SAMPLES:
        norm = counting_inner(sample, sample)
        squares = sum((Fraction(coord) ** 2 for coord in sample), Fraction(0))
        if norm != squares:
            return False
        if norm == 0 and any(coord != 0 for coord in sample):
            return False
        if norm < 0:
            return False
        if norm == 0 and sample != (0, 0, 0):
            return False
    return counting_inner((-1, 2, -3), (-1, 2, -3)) == 14


@dataclass(frozen=True, slots=True)
class FillingFamilyReport:
    """Completeness result for one generated family, not for unexamined fillings."""

    boundary_sites: tuple[int, int, int]
    held_out_connected_filling: tuple[int, int, int]
    gram: tuple[tuple[Fraction, ...], ...]
    null_coefficients: tuple[int, int, int]
    null_combination: tuple[Fraction, ...]
    independent_product_indices: tuple[int, ...]
    in_span_direct_residual: tuple[Fraction, ...]
    held_out_direct_residual: tuple[Fraction, ...]
    out_of_span_direct_residual: tuple[Fraction, ...]
    direct_residual_gram: tuple[tuple[Fraction, ...], ...]
    schur_rank: int
    rank_product: int
    rank_total: int
    complete_for_generated_family: bool
    in_span_control_complete: bool
    out_of_span_control_complete: bool
    indefinite_control_code: str
    audit_matches_counting_gram: bool
    source_revision: str
    source_span: str
    implementation_base: str
    atlas_packet: str
    scope: str
    authority_effect: str = "None"


def _family_vectors() -> tuple[tuple[int, int, int], ...]:
    return PRODUCT_PREPARATIONS + CONNECTED_FAMILY


def _control_complete(connected: tuple[tuple[int, int, int], ...]) -> Result[bool, DomainError]:
    audited = gram_schur_from_vectors(PRODUCT_PREPARATIONS, connected)
    if isinstance(audited, Err):
        return audited
    return Ok(audited.value.complete_for_supplied_connected_preparations)


def _matching_audit(
    counting_gram: tuple[tuple[Fraction, ...], ...],
) -> Result[GramSchurReport, DomainError]:
    from_gram = gram_schur_report(counting_gram, len(PRODUCT_PREPARATIONS))
    if isinstance(from_gram, Err):
        return from_gram
    from_vectors = gram_schur_from_vectors(PRODUCT_PREPARATIONS, CONNECTED_FAMILY)
    if isinstance(from_vectors, Err):
        return from_vectors
    if from_gram.value != from_vectors.value:
        return Err(
            DomainError(
                "GRAM_AUDIT_MISMATCH",
                "Counting-inner Gram and gram_schur_from_vectors disagree",
            ),
            refusal=True,
        )
    return from_gram


def generated_family_report() -> Result[FillingFamilyReport, DomainError]:
    """Audit the family generated on the shared boundary sites."""
    held_out = HELD_OUT_CONNECTED_FILLING
    if not _positive_on_samples():
        return Err(
            DomainError("INNER_PRODUCT_NOT_POSITIVE", "Counting form failed positivity samples"),
            refusal=True,
        )
    counting_gram = gram_by_counting_inner(_family_vectors())
    audited = _matching_audit(counting_gram)
    if isinstance(audited, Err):
        return audited
    report = audited.value
    independent = tuple(PRODUCT_PREPARATIONS[index] for index in report.independent_product_indices)
    in_span = direct_product_residual(IN_SPAN_FILLING, independent)
    held_residual = direct_product_residual(held_out, independent)
    out_span = direct_product_residual(OUT_OF_SPAN_FILLING, independent)
    if isinstance(in_span, Err):
        return in_span
    if isinstance(held_residual, Err):
        return held_residual
    if isinstance(out_span, Err):
        return out_span
    direct_vectors = (in_span.value, held_residual.value, out_span.value)
    direct_gram = gram_by_counting_inner(direct_vectors)
    in_control = _control_complete((IN_SPAN_FILLING,))
    if isinstance(in_control, Err):
        return in_control
    out_control = _control_complete((OUT_OF_SPAN_FILLING,))
    if isinstance(out_control, Err):
        return out_control
    indefinite = gram_schur_report([[1, 0], [0, Fraction(-1)]], 1)
    if not isinstance(indefinite, Err) or indefinite.error.code != "INDEFINITE_GRAM":
        return Err(
            DomainError("INDEFINITE_CONTROL_FAILED", "Negative Gram was not refused"),
            refusal=True,
        )
    complete = report.complete_for_supplied_connected_preparations
    scope = (
        "On vertices (0, 1, 2), the generated product preparations and connected "
        f"fillings have Schur rank {report.schur_rank}. "
        "The certificate covers this family only."
    )
    return Ok(
        FillingFamilyReport(
            boundary_sites=VERTICES_K,
            held_out_connected_filling=held_out,
            gram=counting_gram,
            null_coefficients=NULL_COEFFICIENTS,
            null_combination=_combine(NULL_COEFFICIENTS, PRODUCT_PREPARATIONS),
            independent_product_indices=report.independent_product_indices,
            in_span_direct_residual=direct_vectors[0],
            held_out_direct_residual=direct_vectors[1],
            out_of_span_direct_residual=direct_vectors[2],
            direct_residual_gram=direct_gram,
            schur_rank=report.schur_rank,
            rank_product=report.rank_product,
            rank_total=report.rank_total,
            complete_for_generated_family=complete,
            in_span_control_complete=in_control.value,
            out_of_span_control_complete=out_control.value,
            indefinite_control_code=indefinite.error.code,
            audit_matches_counting_gram=direct_gram == report.residual_gram,
            source_revision=SOURCE_REVISION,
            source_span="237-263",
            implementation_base=IMPLEMENTATION_BASE,
            atlas_packet=ATLAS_PACKET,
            scope=scope,
        )
    )
