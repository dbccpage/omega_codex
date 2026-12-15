import math
import pytest
from omega_epk.core import (
    State,
    PathSegment,
    ComposedPath,
)
from omega_epk.defects import evaluator_gluing_defect
from omega_kernels.evaluated_path import (
    segment_kernel,
    composed_kernel,
    compose_kernels,
)
from omega_epk.residuals import residual_kernel_error


def test_residual_calculation_counterexample():
    s_a = State(id="S_a")
    s_b = State(id="S_b")
    s_c = State(id="S_c")

    boundary_ids = {"S_b"}

    # E(gamma1) = 1, E(gamma2) = 1
    r_seg = PathSegment(id="seg_a_b", source=s_a, target=s_b, cost=0.5, eval_pass=True)
    l_seg = PathSegment(id="seg_b_c", source=s_b, target=s_c, cost=1.0, eval_pass=True)

    # E(gamma2 * gamma1) = 0
    cp = ComposedPath(
        id="cp1",
        first=r_seg,
        second=l_seg,
        global_eval_pass=False,  # hidden failure
        composed_cost=1.5,
    )

    assert evaluator_gluing_defect(cp) == -1

    beta = 1.0
    z_left = segment_kernel([l_seg], beta)
    z_right = segment_kernel([r_seg], beta)
    z_est = compose_kernels(left=z_left, right=z_right, boundary_ids=boundary_ids)
    z_act = composed_kernel([cp], beta)

    report = residual_kernel_error(z_act, z_est, "S_a", "S_c")
    rke = report.rke
    nrke = report.nrke

    # Calculations:
    # Z(S_b|S_a) = e^{-0.5}
    # Z(S_c|S_b) = e^{-1.0}
    # Estimated: e^{-1.5}
    # Actual: global_eval_pass is False, so Z_act(S_c|S_a) = 0.0
    # RKE = |0.0 - e^{-1.5}| = e^{-1.5}
    expected_rke = math.exp(-1.5)
    assert abs(rke - expected_rke) < 1e-12

    # Since actual is 0.0, check normalized error:
    # nrke = rke / (0.0 + 1e-12)
    expected_nrke = expected_rke / 1e-12
    assert abs(nrke - expected_nrke) < 1e-3
    assert report.actual_zero is True
    assert report.estimated_positive is True


def test_actual_equals_estimated():
    actual = {("S_a", "S_c"): 0.5}
    estimated = {("S_a", "S_c"): 0.5}
    report = residual_kernel_error(actual, estimated, "S_a", "S_c")
    assert report.rke == 0.0
    assert report.nrke == 0.0
    assert report.actual_zero is False
    assert report.estimated_positive is True


def test_actual_zero_estimated_positive():
    actual = {("S_a", "S_c"): 0.0}
    estimated = {("S_a", "S_c"): 0.25}
    report = residual_kernel_error(actual, estimated, "S_a", "S_c")
    assert report.rke == 0.25
    assert report.nrke == 0.25 / 1e-12
    assert report.actual_zero is True
    assert report.estimated_positive is True


def test_negative_kernel_value_rejected():
    actual = {("S_a", "S_c"): -0.1}
    estimated = {("S_a", "S_c"): 0.5}
    with pytest.raises(ValueError, match="must be non-negative"):
        residual_kernel_error(actual, estimated, "S_a", "S_c")

    actual2 = {("S_a", "S_c"): 0.5}
    estimated2 = {("S_a", "S_c"): -0.1}
    with pytest.raises(ValueError, match="must be non-negative"):
        residual_kernel_error(actual2, estimated2, "S_a", "S_c")


def test_nan_rejected():
    actual = {("S_a", "S_c"): float("nan")}
    estimated = {("S_a", "S_c"): 0.5}
    with pytest.raises(ValueError, match="must be finite"):
        residual_kernel_error(actual, estimated, "S_a", "S_c")

    actual2 = {("S_a", "S_c"): 0.5}
    estimated2 = {("S_a", "S_c"): float("nan")}
    with pytest.raises(ValueError, match="must be finite"):
        residual_kernel_error(actual2, estimated2, "S_a", "S_c")

    actual3 = {("S_a", "S_c"): 0.5}
    estimated3 = {("S_a", "S_c"): 0.5}
    with pytest.raises(ValueError, match="must be finite"):
        residual_kernel_error(actual3, estimated3, "S_a", "S_c", epsilon=float("nan"))


def test_inf_rejected():
    actual = {("S_a", "S_c"): float("inf")}
    estimated = {("S_a", "S_c"): 0.5}
    with pytest.raises(ValueError, match="must be finite"):
        residual_kernel_error(actual, estimated, "S_a", "S_c")

    actual2 = {("S_a", "S_c"): 0.5}
    estimated2 = {("S_a", "S_c"): float("inf")}
    with pytest.raises(ValueError, match="must be finite"):
        residual_kernel_error(actual2, estimated2, "S_a", "S_c")

    actual3 = {("S_a", "S_c"): 0.5}
    estimated3 = {("S_a", "S_c"): 0.5}
    with pytest.raises(ValueError, match="must be finite"):
        residual_kernel_error(actual3, estimated3, "S_a", "S_c", epsilon=float("inf"))


def test_epsilon_zero_or_negative_rejected():
    actual = {("S_a", "S_c"): 0.5}
    estimated = {("S_a", "S_c"): 0.5}
    with pytest.raises(ValueError, match="epsilon must be positive"):
        residual_kernel_error(actual, estimated, "S_a", "S_c", epsilon=0.0)

    with pytest.raises(ValueError, match="epsilon must be non-negative"):
        residual_kernel_error(actual, estimated, "S_a", "S_c", epsilon=-0.5)


def test_missing_key_defaults_to_zero():
    actual = {}
    estimated = {}
    report = residual_kernel_error(actual, estimated, "S_a", "S_c")
    assert report.actual_value == 0.0
    assert report.estimated_value == 0.0
    assert report.rke == 0.0
    assert report.nrke == 0.0
    assert report.actual_zero is True
    assert report.estimated_positive is False


def test_boolean_rejected():
    actual = {("S_a", "S_c"): True}
    estimated = {("S_a", "S_c"): 0.5}
    with pytest.raises(
        ValueError, match="must be a finite non-negative float, not bool"
    ):
        residual_kernel_error(actual, estimated, "S_a", "S_c")


def test_source_target_id_type_validation():
    with pytest.raises(ValueError, match="source_id must be a string"):
        residual_kernel_error({}, {}, 123, "S_c")  # type: ignore[arg-type]

    with pytest.raises(ValueError, match="target_id must be a string"):
        residual_kernel_error({}, {}, "S_a", 456)  # type: ignore[arg-type]


def test_source_target_empty_rejected():
    with pytest.raises(ValueError, match="source_id cannot be empty"):
        residual_kernel_error({}, {}, "", "S_c")

    with pytest.raises(ValueError, match="target_id cannot be empty"):
        residual_kernel_error({}, {}, "S_a", "")
