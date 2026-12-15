import pytest
import random
import math
from omega_epk.core import (
    State,
    PathSegment,
    ComposedPath,
)
import omega_epk.metrics as metrics_mod
from omega_epk.metrics import (
    calculate_metrics,
    validate_metric_identity,
    MetricReport,
)


def make_fixture(combinations: list[tuple[bool, bool, bool]]) -> list[ComposedPath]:
    s_a = State(id="S_a")
    s_b = State(id="S_b")
    s_c = State(id="S_c")
    paths = []
    for idx, (e1, e2, eg) in enumerate(combinations):
        seg1 = PathSegment(
            id=f"seg1_{idx}", source=s_a, target=s_b, cost=1.0, eval_pass=e1
        )
        seg2 = PathSegment(
            id=f"seg2_{idx}", source=s_b, target=s_c, cost=1.0, eval_pass=e2
        )
        paths.append(
            ComposedPath(id=f"cp_{idx}", first=seg1, second=seg2, global_eval_pass=eg)
        )
    return paths


def test_all_pass_fixture():
    paths = make_fixture([(True, True, True)] * 10)
    report = calculate_metrics(paths)
    assert report.lpr == 1.0
    assert report.gpr == 1.0
    assert report.avg_delta_eval == 0.0
    assert report.ngd == 0.0
    assert report.positive_defect_rate == 0.0
    assert report.zero_defect_rate == 1.0
    assert report.egd == 0.0
    validate_metric_identity(report)


def test_hidden_failure_fixture():
    paths = make_fixture([(True, True, False)] * 10)
    report = calculate_metrics(paths)
    assert report.lpr == 1.0
    assert report.gpr == 0.0
    assert report.avg_delta_eval == -1.0
    assert report.ngd == 1.0
    assert report.positive_defect_rate == 0.0
    assert report.zero_defect_rate == 0.0
    assert report.egd == 1.0
    validate_metric_identity(report)


def test_positive_rescue_fixture():
    paths = make_fixture([(False, True, True)] * 10)
    report = calculate_metrics(paths)
    assert report.lpr == 0.0
    assert report.gpr == 1.0
    assert report.avg_delta_eval == 1.0
    assert report.ngd == 0.0
    assert report.positive_defect_rate == 1.0
    assert report.zero_defect_rate == 0.0
    assert report.egd == 1.0
    validate_metric_identity(report)


def test_mixed_fixture():
    paths = make_fixture(
        [
            (True, True, True),  # Delta = 0
            (True, True, False),  # Delta = -1
            (False, True, True),  # Delta = 1
            (False, False, False),  # Delta = 0
        ]
    )
    report = calculate_metrics(paths)
    # Expected calculations:
    # LPR = ( (T and T) + (T and T) + (F and T) + (F and F) ) / 4 = 2 / 4 = 0.5
    # GPR = (1 + 0 + 1 + 0) / 4 = 2 / 4 = 0.5
    # AvgDelta = (0 + -1 + 1 + 0) / 4 = 0.0
    assert report.lpr == 0.5
    assert report.gpr == 0.5
    assert report.avg_delta_eval == 0.0
    assert report.ngd == 0.25
    assert report.positive_defect_rate == 0.25
    assert report.zero_defect_rate == 0.5
    assert report.egd == 0.5
    validate_metric_identity(report)


def test_random_seeded_fixture():
    rng = random.Random(42)
    choices = [
        (True, True, True),
        (True, True, False),
        (True, False, True),
        (True, False, False),
        (False, True, True),
        (False, True, False),
        (False, False, True),
        (False, False, False),
    ]
    for _ in range(5):
        combinations = [rng.choice(choices) for _ in range(100)]
        paths = make_fixture(combinations)
        report = calculate_metrics(paths)
        validate_metric_identity(report)


def test_invalid_report_fails_identity():
    report = MetricReport(
        n=10,
        lpr=0.5,
        gpr=0.6,
        avg_delta_eval=0.0,  # should be 0.1
        ngd=0.2,
        positive_defect_rate=0.2,
        zero_defect_rate=0.6,
        egd=0.4,
    )
    with pytest.raises(ValueError, match="Metric identity failed"):
        validate_metric_identity(report)

    report_bad_partition = MetricReport(
        n=10,
        lpr=0.5,
        gpr=0.5,
        avg_delta_eval=0.0,
        ngd=0.2,
        positive_defect_rate=0.2,
        zero_defect_rate=0.5,  # sum is 0.9, should be 1.0
        egd=0.4,
    )
    with pytest.raises(ValueError, match="Defect rate partition unity failed"):
        validate_metric_identity(report_bad_partition)

    report_bad_egd = MetricReport(
        n=10,
        lpr=0.5,
        gpr=0.5,
        avg_delta_eval=0.0,
        ngd=0.2,
        positive_defect_rate=0.2,
        zero_defect_rate=0.6,
        egd=0.3,  # should be 0.4
    )
    with pytest.raises(ValueError, match="EGD consistency check failed"):
        validate_metric_identity(report_bad_egd)


def test_metric_report_notes_are_frozen_copy():
    notes = {"outer": {"items": ["a"]}}
    report = MetricReport(
        n=1,
        lpr=1.0,
        gpr=1.0,
        avg_delta_eval=0.0,
        ngd=0.0,
        positive_defect_rate=0.0,
        zero_defect_rate=1.0,
        egd=0.0,
        notes=notes,
    )
    notes["outer"]["items"].append("mutated")

    assert report.notes["outer"]["items"] == ("a",)
    with pytest.raises(TypeError):
        report.notes["new"] = "blocked"  # type: ignore[index]


def test_calculate_metrics_calls_identity_validation(monkeypatch):
    paths = make_fixture([(True, True, True)] * 2)
    calls = {"n": 0}

    def _spy(report, tol=1e-9):
        calls["n"] += 1
        return None

    monkeypatch.setattr(metrics_mod, "validate_metric_identity", _spy)
    calculate_metrics(paths)
    assert calls["n"] == 1


def test_calculate_metrics_rejects_nonfinite_action_defect(monkeypatch):
    paths = make_fixture([(True, True, True)] * 2)

    def _nan_defect(_path):
        return math.nan

    monkeypatch.setattr(metrics_mod, "action_gluing_defect", _nan_defect)
    with pytest.raises(ValueError, match="action_gluing_defect must be finite"):
        calculate_metrics(paths)


def test_metric_report_rejects_negative_residuals():
    with pytest.raises(ValueError, match="rke must be non-negative"):
        MetricReport(
            n=1,
            lpr=1.0,
            gpr=1.0,
            avg_delta_eval=0.0,
            ngd=0.0,
            positive_defect_rate=0.0,
            zero_defect_rate=1.0,
            egd=0.0,
            rke=-0.1,
        )

    with pytest.raises(ValueError, match="nrke must be non-negative"):
        MetricReport(
            n=1,
            lpr=1.0,
            gpr=1.0,
            avg_delta_eval=0.0,
            ngd=0.0,
            positive_defect_rate=0.0,
            zero_defect_rate=1.0,
            egd=0.0,
            nrke=-0.1,
        )


def test_metric_report_rejects_nan_metrics():
    with pytest.raises(ValueError, match="lpr must be finite"):
        MetricReport(
            n=1,
            lpr=float("nan"),
            gpr=1.0,
            avg_delta_eval=0.0,
            ngd=0.0,
            positive_defect_rate=0.0,
            zero_defect_rate=1.0,
            egd=0.0,
        )
