"""Tests for reports.py — L4A hardening coverage.

Covers:
- JSON rejects NaN / Inf metric values
- JSON validates metric identity before export
- JSON preserves full float precision (no rounding by default)
- JSON notes propagation
- JSON sort_keys determinism
- CSV escapes comma, newline, quote, and formula-injection prefix
- CSV headers match the declared spec
- Markdown escapes pipe and newline in example_name
- beta < 0 rejected
- beta NaN rejected
- beta bool rejected
- seed bool rejected
- seed float rejected
- empty example_name rejected
- whitespace-only example_name rejected
- rke / nrke None handled in JSON, CSV, and Markdown
- avg_action_defect included in CSV and Markdown
- avg_action_defect None handled
"""

import csv
import io
import json
import pytest

from omega_epk.metrics import MetricReport
from omega_epk.reports import (
    _CSV_HEADERS,
    generate_csv_report,
    generate_json_report,
    generate_markdown_report,
)


# ---------------------------------------------------------------------------
# Shared fixture helpers
# ---------------------------------------------------------------------------


def _make_report(
    *,
    n: int = 100,
    lpr: float = 0.70,
    gpr: float = 0.75,
    avg_delta_eval: float = 0.05,
    ngd: float = 0.30,
    positive_defect_rate: float = 0.35,
    zero_defect_rate: float = 0.35,
    egd: float = 0.65,
    rke: float | None = 0.01,
    nrke: float | None = 0.02,
    avg_action_defect: float | None = 0.03,
    notes: dict | None = None,
) -> MetricReport:
    """Return a MetricReport that satisfies all algebraic identities."""
    return MetricReport(
        n=n,
        lpr=lpr,
        gpr=gpr,
        avg_delta_eval=avg_delta_eval,
        ngd=ngd,
        positive_defect_rate=positive_defect_rate,
        zero_defect_rate=zero_defect_rate,
        egd=egd,
        rke=rke,
        nrke=nrke,
        avg_action_defect=avg_action_defect,
        notes=notes or {},
    )


VALID = _make_report()
NAME = "test_example"
BETA = 1.0
SEED = 42


# ===========================================================================
# JSON — serialisation contracts
# ===========================================================================


class TestJsonReport:
    def test_valid_round_trip(self):
        raw = generate_json_report(VALID, NAME, BETA, SEED)
        data = json.loads(raw)
        assert data["example"] == NAME
        assert data["n"] == 100
        assert data["beta"] == BETA
        assert data["seed"] == SEED
        assert "metrics" in data

    def test_sort_keys_determinism(self):
        raw = generate_json_report(VALID, NAME, BETA, SEED)
        keys = list(json.loads(raw).keys())
        assert keys == sorted(keys), "Top-level keys must be sorted"

    def test_full_precision_by_default(self):
        """Default (rounded=False) must not round float precision."""
        # Build a report where gpr - lpr = avg_delta_eval exactly.
        lpr = 0.123456789
        gpr = 0.75
        avg_delta_eval = gpr - lpr  # ~0.626543211
        report = _make_report(lpr=lpr, gpr=gpr, avg_delta_eval=avg_delta_eval)
        data = json.loads(generate_json_report(report, NAME, BETA, SEED))
        # Full precision: must not be truncated to 5 d.p.
        assert data["metrics"]["lpr"] == pytest.approx(0.123456789, rel=1e-9)

    def test_rounded_mode(self):
        lpr = 0.123456789
        gpr = 0.75
        avg_delta_eval = gpr - lpr
        report = _make_report(lpr=lpr, gpr=gpr, avg_delta_eval=avg_delta_eval)
        data = json.loads(generate_json_report(report, NAME, BETA, SEED, rounded=True))
        assert data["metrics"]["lpr"] == pytest.approx(0.12346, rel=1e-5)

    def test_notes_preserved(self):
        report = _make_report(notes={"actual_zero": "Z_actual=0, Z_hat>0"})
        data = json.loads(generate_json_report(report, NAME, BETA, SEED))
        assert data["notes"]["actual_zero"] == "Z_actual=0, Z_hat>0"

    def test_rke_none_serialised_as_null(self):
        report = _make_report(rke=None, nrke=None)
        data = json.loads(generate_json_report(report, NAME, BETA, SEED))
        assert data["metrics"]["rke"] is None
        assert data["metrics"]["nrke"] is None

    def test_avg_action_defect_none_serialised_as_null(self):
        report = _make_report(avg_action_defect=None)
        data = json.loads(generate_json_report(report, NAME, BETA, SEED))
        assert data["metrics"]["avg_action_defect"] is None

    def test_rejects_nan_metric(self):
        """Metric construction must reject NaN before report export."""
        with pytest.raises((ValueError, OverflowError)):
            _make_report(lpr=float("nan"))

    def test_rejects_inf_metric(self):
        with pytest.raises((ValueError, OverflowError)):
            _make_report(gpr=float("inf"))

    def test_validates_identity_before_export(self):
        """A report with a broken identity must be rejected before serialisation."""
        # Deliberately break avg_delta_eval so identity fails.
        report = _make_report(avg_delta_eval=0.99)
        with pytest.raises(Exception):
            generate_json_report(report, NAME, BETA, SEED)


# ===========================================================================
# CSV — serialisation and escaping contracts
# ===========================================================================


class TestCsvReport:
    def _parse(self, raw: str) -> list[dict]:
        reader = csv.DictReader(io.StringIO(raw))
        return list(reader)

    def test_headers_match_spec(self):
        raw = generate_csv_report(VALID, NAME, BETA, SEED)
        reader = csv.reader(io.StringIO(raw))
        actual_headers = next(reader)
        assert actual_headers == _CSV_HEADERS

    def test_avg_action_defect_in_headers(self):
        assert "avg_action_defect" in _CSV_HEADERS

    def test_valid_round_trip(self):
        raw = generate_csv_report(VALID, NAME, BETA, SEED)
        rows = self._parse(raw)
        assert len(rows) == 1
        assert rows[0]["example"] == NAME

    def test_escapes_comma_in_name(self):
        name = "foo,bar"
        raw = generate_csv_report(VALID, name, BETA, SEED)
        rows = self._parse(raw)
        assert rows[0]["example"] == name

    def test_escapes_newline_in_name(self):
        name = "foo\nbar"
        raw = generate_csv_report(VALID, name, BETA, SEED)
        rows = self._parse(raw)
        assert rows[0]["example"] == name

    def test_escapes_quote_in_name(self):
        name = 'foo"bar'
        raw = generate_csv_report(VALID, name, BETA, SEED)
        rows = self._parse(raw)
        assert rows[0]["example"] == name

    def test_escapes_formula_prefix(self):
        for name in (
            "=SUM(A1)",
            "+SUM(A1)",
            "-1+2",
            "@evil",
            "\t=SUM(A1)",
            "\r=SUM(A1)",
        ):
            raw = generate_csv_report(VALID, name, BETA, SEED)
            rows = self._parse(raw)
            stripped = name.strip()
            assert rows[0]["example"] == "'" + stripped

    def test_rke_none_produces_empty_or_none(self):
        report = _make_report(rke=None, nrke=None)
        raw = generate_csv_report(report, NAME, BETA, SEED)
        rows = self._parse(raw)
        # csv.DictWriter writes None as empty string
        assert rows[0]["rke"] in (None, "", "None")

    def test_avg_action_defect_included_in_row(self):
        raw = generate_csv_report(VALID, NAME, BETA, SEED)
        rows = self._parse(raw)
        assert "avg_action_defect" in rows[0]
        assert float(rows[0]["avg_action_defect"]) == pytest.approx(0.03, rel=1e-4)


# ===========================================================================
# Markdown — escaping and structure contracts
# ===========================================================================


class TestMarkdownReport:
    def test_valid_output_contains_heading(self):
        md = generate_markdown_report(VALID, NAME, BETA, SEED)
        assert "# Evaluated Path Kernels Report" in md

    def test_escapes_pipe_in_name(self):
        name = "foo|bar"
        md = generate_markdown_report(VALID, name, BETA, SEED)
        # The pipe must be escaped so it doesn't break the table
        assert "FOO\\|BAR" in md

    def test_escapes_newline_in_name(self):
        name = "foo\nbar"
        md = generate_markdown_report(VALID, name, BETA, SEED)
        # Newline must be replaced with a space
        assert "\n# " not in md.split("# Evaluated", 1)[-1].split("\n")[0]
        assert "FOO BAR" in md

    def test_avg_action_defect_in_table(self):
        md = generate_markdown_report(VALID, NAME, BETA, SEED)
        assert "Avg Action Defect" in md

    def test_avg_action_defect_none_shows_na(self):
        report = _make_report(avg_action_defect=None)
        md = generate_markdown_report(report, NAME, BETA, SEED)
        assert "N/A" in md

    def test_rke_none_shows_na(self):
        report = _make_report(rke=None, nrke=None)
        md = generate_markdown_report(report, NAME, BETA, SEED)
        assert "N/A" in md

    def test_synthetic_caveat_present(self):
        md = generate_markdown_report(VALID, NAME, BETA, SEED)
        assert "Synthetic simulation results" in md


# ===========================================================================
# Input validation — shared across all three generators
# ===========================================================================


@pytest.mark.parametrize(
    "gen",
    [generate_json_report, generate_csv_report, generate_markdown_report],
)
class TestInputValidation:
    def test_empty_example_name_rejected(self, gen):
        with pytest.raises(ValueError, match="empty"):
            gen(VALID, "", BETA, SEED)

    def test_whitespace_only_name_rejected(self, gen):
        with pytest.raises(ValueError, match="empty"):
            gen(VALID, "   ", BETA, SEED)

    def test_non_string_name_rejected(self, gen):
        with pytest.raises((ValueError, AttributeError)):
            gen(VALID, 42, BETA, SEED)  # type: ignore[arg-type]

    def test_beta_negative_rejected(self, gen):
        with pytest.raises(ValueError, match="non-negative"):
            gen(VALID, NAME, -0.1, SEED)

    def test_beta_nan_rejected(self, gen):
        with pytest.raises(ValueError, match="finite"):
            gen(VALID, NAME, float("nan"), SEED)

    def test_beta_inf_rejected(self, gen):
        with pytest.raises(ValueError, match="finite"):
            gen(VALID, NAME, float("inf"), SEED)

    def test_beta_bool_rejected(self, gen):
        with pytest.raises(ValueError, match="bool"):
            gen(VALID, NAME, True, SEED)  # type: ignore[arg-type]

    def test_seed_bool_rejected(self, gen):
        with pytest.raises(ValueError, match="integer"):
            gen(VALID, NAME, BETA, True)  # type: ignore[arg-type]

    def test_seed_float_rejected(self, gen):
        with pytest.raises(ValueError, match="integer"):
            gen(VALID, NAME, BETA, 42.0)  # type: ignore[arg-type]
