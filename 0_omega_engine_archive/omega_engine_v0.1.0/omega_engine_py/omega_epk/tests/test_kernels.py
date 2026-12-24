"""
tests/test_kernels.py

L4A test suite for kernels.py.

Covers all cases required by the L4A spec review:
- path_weight: rejects non-bool eval_pass
- path_weight: rejects negative cost
- path_weight: rejects NaN cost
- path_weight: rejects Inf beta
- path_weight: rejects bool cost / bool beta
- path_weight: returns 0.0 when eval_pass is False
- path_weight: correct formula when eval_pass is True
- segment_kernel: accumulates duplicate source-target segments
- segment_kernel: empty input returns empty dict
- segment_kernel: rejects NaN beta
- composed_kernel: uses composed_cost when supplied
- composed_kernel: uses additive cost when composed_cost is None
- composed_kernel: rejects NaN beta
- composed_kernel: empty input returns empty dict
- compose_kernels: exact theorem fixture (gluing defect theorem)
- compose_kernels: ignores non-boundary left rows
- compose_kernels: rejects negative kernel values
- compose_kernels: rejects NaN kernel values
- compose_kernels: empty boundary_ids returns empty dict
- compose_kernels: requires set, not list, for boundary_ids
"""

import math
import pytest

from omega_epk.core import (
    ComposedPath,
    PathSegment,
    State,
)
from omega_kernels.evaluated_path import (
    compose_kernels,
    composed_kernel,
    path_weight,
    segment_kernel,
)


# ---------------------------------------------------------------------------
# Helpers
# ---------------------------------------------------------------------------


def _seg(src: str, tgt: str, cost: float, eval_pass: bool) -> PathSegment:
    return PathSegment(
        id=f"{src}->{tgt}",
        source=State(id=src),
        target=State(id=tgt),
        cost=cost,
        eval_pass=eval_pass,
    )


def _composed(
    src: str,
    mid: str,
    tgt: str,
    cost1: float,
    cost2: float,
    global_pass: bool,
    composed_cost: float | None = None,
) -> ComposedPath:
    return ComposedPath(
        id=f"{src}->{mid}->{tgt}",
        first=_seg(src, mid, cost1, True),
        second=_seg(mid, tgt, cost2, True),
        global_eval_pass=global_pass,
        composed_cost=composed_cost,
    )


# ===========================================================================
# path_weight
# ===========================================================================


class TestPathWeight:
    def test_true_correct_formula(self):
        beta, cost = 1.0, 2.0
        assert path_weight(True, cost, beta) == pytest.approx(math.exp(-beta * cost))

    def test_false_returns_zero(self):
        assert path_weight(False, 3.0, 1.0) == 0.0

    def test_zero_beta_returns_one_on_pass(self):
        assert path_weight(True, 999.0, 0.0) == pytest.approx(1.0)

    def test_zero_cost_returns_exp_zero(self):
        assert path_weight(True, 0.0, 5.0) == pytest.approx(1.0)

    # --- rejection: eval_pass ---
    def test_rejects_int_eval_pass(self):
        with pytest.raises(ValueError, match="eval_pass"):
            path_weight(1, 1.0, 1.0)  # type: ignore[arg-type]

    def test_rejects_zero_eval_pass(self):
        with pytest.raises(ValueError, match="eval_pass"):
            path_weight(0, 1.0, 1.0)  # type: ignore[arg-type]

    def test_rejects_float_eval_pass(self):
        with pytest.raises(ValueError, match="eval_pass"):
            path_weight(1.0, 1.0, 1.0)  # type: ignore[arg-type]

    def test_rejects_none_eval_pass(self):
        with pytest.raises((ValueError, TypeError)):
            path_weight(None, 1.0, 1.0)  # type: ignore[arg-type]

    # --- rejection: cost ---
    def test_rejects_negative_cost(self):
        with pytest.raises(ValueError, match="non-negative"):
            path_weight(True, -0.1, 1.0)

    def test_rejects_nan_cost(self):
        with pytest.raises(ValueError, match="finite"):
            path_weight(True, math.nan, 1.0)

    def test_rejects_inf_cost(self):
        with pytest.raises(ValueError, match="finite"):
            path_weight(True, math.inf, 1.0)

    def test_rejects_bool_cost(self):
        with pytest.raises(ValueError, match="bool"):
            path_weight(True, True, 1.0)  # type: ignore[arg-type]

    # --- rejection: beta ---
    def test_rejects_negative_beta(self):
        with pytest.raises(ValueError, match="non-negative"):
            path_weight(True, 1.0, -0.01)

    def test_rejects_nan_beta(self):
        with pytest.raises(ValueError, match="finite"):
            path_weight(True, 1.0, math.nan)

    def test_rejects_inf_beta(self):
        with pytest.raises(ValueError, match="finite"):
            path_weight(True, 1.0, math.inf)

    def test_rejects_bool_beta(self):
        with pytest.raises(ValueError, match="bool"):
            path_weight(True, 1.0, True)  # type: ignore[arg-type]


# ===========================================================================
# segment_kernel
# ===========================================================================


class TestSegmentKernel:
    def test_empty_input_returns_empty_dict(self):
        assert segment_kernel([], beta=1.0) == {}

    def test_single_passing_segment(self):
        seg = _seg("a", "b", cost=1.0, eval_pass=True)
        z = segment_kernel([seg], beta=1.0)
        assert ("a", "b") in z
        assert z[("a", "b")] == pytest.approx(math.exp(-1.0))

    def test_single_failing_segment_contributes_zero(self):
        seg = _seg("a", "b", cost=1.0, eval_pass=False)
        z = segment_kernel([seg], beta=1.0)
        # Zero weight segments still produce the key from defaultdict accumulation
        # OR are absent — either is acceptable as long as the value is 0.
        val = z.get(("a", "b"), 0.0)
        assert val == pytest.approx(0.0)

    def test_accumulates_duplicate_source_target(self):
        s1 = _seg("a", "b", cost=1.0, eval_pass=True)
        s2 = _seg("a", "b", cost=2.0, eval_pass=True)
        z = segment_kernel([s1, s2], beta=1.0)
        expected = math.exp(-1.0) + math.exp(-2.0)
        assert z[("a", "b")] == pytest.approx(expected)

    def test_separate_pairs_are_independent(self):
        segs = [
            _seg("a", "b", 1.0, True),
            _seg("b", "c", 2.0, True),
        ]
        z = segment_kernel(segs, beta=1.0)
        assert z[("a", "b")] == pytest.approx(math.exp(-1.0))
        assert z[("b", "c")] == pytest.approx(math.exp(-2.0))

    def test_rejects_nan_beta(self):
        with pytest.raises(ValueError, match="finite"):
            segment_kernel([_seg("a", "b", 1.0, True)], beta=math.nan)

    def test_rejects_negative_beta(self):
        with pytest.raises(ValueError, match="non-negative"):
            segment_kernel([_seg("a", "b", 1.0, True)], beta=-1.0)


# ===========================================================================
# composed_kernel
# ===========================================================================


class TestComposedKernel:
    def test_empty_input_returns_empty_dict(self):
        assert composed_kernel([], beta=1.0) == {}

    def test_uses_additive_cost_when_composed_cost_none(self):
        # first: a->b, cost=1.0; second: b->c, cost=2.0
        # additive cost = 3.0; exp(-3.0)
        path = _composed("a", "b", "c", 1.0, 2.0, True, composed_cost=None)
        z = composed_kernel([path], beta=1.0)
        assert z[("a", "c")] == pytest.approx(math.exp(-3.0))

    def test_uses_composed_cost_when_supplied(self):
        # composed_cost=0.5 overrides 1.0+2.0
        path = _composed("a", "b", "c", 1.0, 2.0, True, composed_cost=0.5)
        z = composed_kernel([path], beta=1.0)
        assert z[("a", "c")] == pytest.approx(math.exp(-0.5))

    def test_global_fail_produces_zero(self):
        path = _composed("a", "b", "c", 1.0, 1.0, False)
        z = composed_kernel([path], beta=1.0)
        val = z.get(("a", "c"), 0.0)
        assert val == pytest.approx(0.0)

    def test_accumulates_multiple_paths(self):
        p1 = _composed("a", "b1", "c", 1.0, 2.0, True)
        p2 = _composed("a", "b2", "c", 0.5, 1.5, True)
        z = composed_kernel([p1, p2], beta=1.0)
        expected = math.exp(-3.0) + math.exp(-2.0)
        assert z[("a", "c")] == pytest.approx(expected)

    def test_rejects_nan_beta(self):
        with pytest.raises(ValueError, match="finite"):
            composed_kernel([_composed("a", "b", "c", 1.0, 1.0, True)], beta=math.nan)


# ===========================================================================
# compose_kernels
# ===========================================================================


class TestComposeKernels:
    def test_empty_boundary_returns_empty_dict(self):
        left = {("b", "c"): 0.5}
        right = {("a", "b"): 0.5}
        result = compose_kernels(left, right, boundary_ids=set())
        assert result == {}

    def test_exact_theorem_fixture(self):
        """Z_hat(c|a) = Z(c|b1)*Z(b1|a) + Z(c|b2)*Z(b2|a)"""
        z_b1_a = math.exp(-1.0)
        z_b2_a = 0.0  # failing segment
        z_c_b1 = math.exp(-2.0)
        z_c_b2 = math.exp(-1.0)

        left = {("b1", "c"): z_c_b1, ("b2", "c"): z_c_b2}
        right = {("a", "b1"): z_b1_a, ("a", "b2"): z_b2_a}
        boundary_ids = {"b1", "b2"}

        result = compose_kernels(left, right, boundary_ids=boundary_ids)

        expected = z_c_b1 * z_b1_a + z_c_b2 * z_b2_a
        assert result[("a", "c")] == pytest.approx(expected, rel=1e-12)
        assert result[("a", "c")] == pytest.approx(math.exp(-3.0), rel=1e-12)

    def test_ignores_non_boundary_left_rows(self):
        """Left rows whose source is not in boundary_ids are skipped."""
        left = {
            ("b", "c"): 1.0,  # b IS in boundary
            ("x", "c"): 999.0,  # x is NOT in boundary — must be ignored
        }
        right = {("a", "b"): 1.0}
        result = compose_kernels(left, right, boundary_ids={"b"})
        # Only ("a", "c") via boundary "b" should appear
        assert result == {("a", "c"): pytest.approx(1.0)}

    def test_rejects_nan_kernel_value_in_left(self):
        left = {("b", "c"): math.nan}
        right = {("a", "b"): 1.0}
        with pytest.raises(ValueError, match="finite"):
            compose_kernels(left, right, boundary_ids={"b"})

    def test_rejects_inf_kernel_value_in_left(self):
        left = {("b", "c"): math.inf}
        right = {("a", "b"): 1.0}
        with pytest.raises(ValueError, match="finite"):
            compose_kernels(left, right, boundary_ids={"b"})

    def test_rejects_negative_kernel_value_in_left(self):
        left = {("b", "c"): -0.1}
        right = {("a", "b"): 1.0}
        with pytest.raises(ValueError, match="non-negative"):
            compose_kernels(left, right, boundary_ids={"b"})

    def test_rejects_negative_kernel_value_in_right(self):
        left = {("b", "c"): 1.0}
        right = {("a", "b"): -1.0}
        with pytest.raises(ValueError, match="non-negative"):
            compose_kernels(left, right, boundary_ids={"b"})

    def test_rejects_nan_kernel_value_in_right(self):
        left = {("b", "c"): 1.0}
        right = {("a", "b"): math.nan}
        with pytest.raises(ValueError, match="finite"):
            compose_kernels(left, right, boundary_ids={"b"})

    def test_requires_set_not_list(self):
        with pytest.raises(ValueError, match="set"):
            compose_kernels({}, {}, boundary_ids=["b"])  # type: ignore[arg-type]

    def test_multiple_boundaries_sum_correctly(self):
        left = {("b1", "c"): 2.0, ("b2", "c"): 3.0}
        right = {("a", "b1"): 0.5, ("a", "b2"): 0.25}
        result = compose_kernels(left, right, boundary_ids={"b1", "b2"})
        expected = 2.0 * 0.5 + 3.0 * 0.25
        assert result[("a", "c")] == pytest.approx(expected)
