"""Rational plane with B((x, y), (u, v)) = xu - yv.

The null line span(1, 1) equals its orthogonal complement, so it supplies a
quotient and an ordinary linear section without an orthogonal section. The
box loops are finite controls. The identities themselves are the coordinate
definitions and are not restricted to the box.

AuthorityEffect: None.
"""

from __future__ import annotations

from dataclasses import dataclass
from fractions import Fraction
from itertools import product

F = Fraction
Vec = tuple[F, F]

NULL_DIRECTION: Vec = (F(1), F(1))
NONNULL_DIRECTION: Vec = (F(1), F(0))
AXIS_POINT: Vec = (F(1), F(0))


def bilinear(left: Vec, right: Vec) -> F:
    return left[0] * right[0] - left[1] * right[1]


def null_report(vector: Vec) -> F:
    return vector[0] - vector[1]


def null_section(coordinate: F) -> Vec:
    return (coordinate, F(0))


def nonnull_report(vector: Vec) -> F:
    return vector[1]


def nonnull_section(coordinate: F) -> Vec:
    return (F(0), coordinate)


def on_null_line(vector: Vec) -> bool:
    return vector[0] == vector[1]


def on_nonnull_line(vector: Vec) -> bool:
    return vector[1] == F(0)


def on_nonnull_orthogonal(vector: Vec) -> bool:
    return vector[0] == F(0)


def add(left: Vec, right: Vec) -> Vec:
    return (left[0] + right[0], left[1] + right[1])


def form_matches_null_report(vector: Vec) -> bool:
    """Definitional identity B(v, (1, 1)) = p0(v), for a supplied vector."""
    return bilinear(vector, NULL_DIRECTION) == null_report(vector)


@dataclass(frozen=True)
class MetricControls:
    box_bound: int
    sample_count: int
    box_size: int
    null_self_zero: bool
    nonnull_self_one: bool
    form_is_null_report_on_box: bool
    null_line_equals_orthogonal_on_box: bool
    null_intersection_not_zero: bool
    null_sum_misses_axis: bool
    null_not_direct_sum: bool
    nonnull_intersection_trivial_on_box: bool
    nonnull_splits_box: bool
    null_section_recovers: bool
    null_section_horizontal_only_at_zero: bool
    orthogonal_vector_has_zero_report_on_box: bool
    no_horizontal_preimage_of_one_on_box: bool
    nonnull_section_recovers_and_is_horizontal: bool


def rational_box(bound: int = 8) -> tuple[Vec, ...]:
    values = tuple(F(index) for index in range(-bound, bound + 1))
    return tuple(product(values, repeat=2))


def metric_controls(bound: int = 8) -> MetricControls:
    """Positive and negative controls. The box is not the whole plane."""
    if bound < 1:
        raise ValueError(f"bound must be at least 1, got {bound}")
    samples = tuple(F(index) for index in range(-bound, bound + 1))
    box = rational_box(bound)
    form_matches = True
    null_matches_orthogonal = True
    orthogonal_report_zero = True
    nonnull_intersection_ok = True
    nonnull_splits = True
    for vector in box:
        if not form_matches_null_report(vector):
            form_matches = False
        orthogonal = bilinear(vector, NULL_DIRECTION) == 0
        if on_null_line(vector) != orthogonal:
            null_matches_orthogonal = False
        if orthogonal and null_report(vector) != 0:
            orthogonal_report_zero = False
        on_both_axes = on_nonnull_line(vector) and on_nonnull_orthogonal(vector)
        if on_both_axes and vector != (F(0), F(0)):
            nonnull_intersection_ok = False
        left = (vector[0], F(0))
        right = (F(0), vector[1])
        if add(left, right) != vector or not on_nonnull_line(left) or not on_nonnull_orthogonal(right):
            nonnull_splits = False
    null_section_recovers = True
    horizontal_only_at_zero = True
    for coordinate in samples:
        if null_report(null_section(coordinate)) != coordinate:
            null_section_recovers = False
        if nonnull_report(nonnull_section(coordinate)) != coordinate:
            null_section_recovers = False
        horizontal = bilinear(null_section(coordinate), NULL_DIRECTION) == 0
        if horizontal != (coordinate == 0):
            horizontal_only_at_zero = False
    no_horizontal_preimage = True
    for vector in box:
        if null_report(vector) == F(1) and bilinear(vector, NULL_DIRECTION) == 0:
            no_horizontal_preimage = False
    nonnull_section_ok = True
    for coordinate in samples:
        image = nonnull_section(coordinate)
        if nonnull_report(image) != coordinate or bilinear(image, NONNULL_DIRECTION) != 0:
            nonnull_section_ok = False
    nonzero_null = NULL_DIRECTION
    intersection_not_zero = on_null_line(nonzero_null) and bilinear(nonzero_null, NULL_DIRECTION) == 0
    sum_misses_axis = not on_null_line(AXIS_POINT)
    return MetricControls(
        box_bound=bound,
        sample_count=len(samples),
        box_size=len(box),
        null_self_zero=bilinear(NULL_DIRECTION, NULL_DIRECTION) == 0,
        nonnull_self_one=bilinear(NONNULL_DIRECTION, NONNULL_DIRECTION) == 1,
        form_is_null_report_on_box=form_matches,
        null_line_equals_orthogonal_on_box=null_matches_orthogonal,
        null_intersection_not_zero=intersection_not_zero and nonzero_null != (F(0), F(0)),
        null_sum_misses_axis=sum_misses_axis,
        null_not_direct_sum=intersection_not_zero and sum_misses_axis,
        nonnull_intersection_trivial_on_box=nonnull_intersection_ok,
        nonnull_splits_box=nonnull_splits,
        null_section_recovers=null_section_recovers,
        null_section_horizontal_only_at_zero=horizontal_only_at_zero,
        orthogonal_vector_has_zero_report_on_box=orthogonal_report_zero,
        no_horizontal_preimage_of_one_on_box=no_horizontal_preimage,
        nonnull_section_recovers_and_is_horizontal=nonnull_section_ok,
    )
