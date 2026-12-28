"""Finite and definitional controls for the rational indefinite plane.

AuthorityEffect: None.
"""

from __future__ import annotations

import importlib.util
import sys
from fractions import Fraction
from pathlib import Path
from types import ModuleType


def _load() -> ModuleType:
    module_name = "band003_indefinite_metric"
    if module_name in sys.modules:
        return sys.modules[module_name]
    module_path = Path(__file__).resolve().with_name("indefinite_metric.py")
    spec = importlib.util.spec_from_file_location(module_name, module_path)
    assert spec is not None and spec.loader is not None
    module = importlib.util.module_from_spec(spec)
    sys.modules[module_name] = module
    spec.loader.exec_module(module)
    return module


IM = _load()


def test_assignment_samples_and_box_controls() -> None:
    assert IM.bilinear(IM.NULL_DIRECTION, IM.NULL_DIRECTION) == 0
    assert IM.bilinear(IM.NONNULL_DIRECTION, IM.NONNULL_DIRECTION) == 1
    for coordinate in map(Fraction, range(-8, 9)):
        assert IM.null_report(IM.null_section(coordinate)) == coordinate
        assert IM.nonnull_report(IM.nonnull_section(coordinate)) == coordinate
        horizontal = (coordinate, coordinate)
        assert IM.bilinear(horizontal, IM.NULL_DIRECTION) == 0
        assert IM.null_report(horizontal) == 0

    controls = IM.metric_controls(8)
    assert controls.box_bound == 8
    assert controls.sample_count == 17
    assert controls.box_size == 17 * 17
    assert controls.null_self_zero is True
    assert controls.nonnull_self_one is True
    assert controls.form_is_null_report_on_box is True
    assert controls.null_line_equals_orthogonal_on_box is True
    assert controls.null_intersection_not_zero is True
    assert controls.null_sum_misses_axis is True
    assert controls.null_not_direct_sum is True
    assert controls.nonnull_intersection_trivial_on_box is True
    assert controls.nonnull_splits_box is True
    assert controls.null_section_recovers is True
    assert controls.null_section_horizontal_only_at_zero is True
    assert controls.orthogonal_vector_has_zero_report_on_box is True
    assert controls.no_horizontal_preimage_of_one_on_box is True
    assert controls.nonnull_section_recovers_and_is_horizontal is True


def test_definitional_identity_is_not_a_box_restriction() -> None:
    vector = (Fraction(22, 7), Fraction(-15, 4))
    assert IM.form_matches_null_report(vector) is True
    assert IM.bilinear(vector, IM.NULL_DIRECTION) == vector[0] - vector[1]
    assert IM.on_null_line(IM.AXIS_POINT) is False
    assert IM.null_report(IM.null_section(Fraction(1))) == 1
    assert IM.bilinear(IM.null_section(Fraction(1)), IM.NULL_DIRECTION) == 1
