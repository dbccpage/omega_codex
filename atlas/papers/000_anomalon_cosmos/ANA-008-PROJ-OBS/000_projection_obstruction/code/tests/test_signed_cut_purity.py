"""Exact controls and mutation tests for the shortest signed cycle theorem."""

from fractions import Fraction
from hashlib import sha256
import json
from math import isclose
from pathlib import Path
import runpy

import pytest

import signed_cut_purity as model


ROOT = Path(__file__).resolve().parents[2]


def coefficient_gap(spins, edges, flipped, through):
    changed = tuple((u, v, -w if i in flipped else w) for i, (u, v, w) in enumerate(edges))
    first = model.purity_coefficients(model.phase_histogram(spins, edges), through)
    second = model.purity_coefficients(model.phase_histogram(spins, changed), through)
    return tuple(a - b for a, b in zip(first, second, strict=True))


@pytest.mark.parametrize(
    ("size", "expected", "coefficient"),
    [(4, ("1/2", "3/8"), 32), (6, ("17/64", "19/64"), -128)],
)
def test_purity_onset_and_exact_measurement(size, expected, coefficient):
    assert coefficient_gap(size, model.ring_edges(size), {0}, size) == (0,) * (size // 2) + (coefficient,)
    assert model.ring_purity_at_pi_over_8(size) == Fraction(expected[0])
    assert model.ring_purity_at_pi_over_8(size, (0,)) == Fraction(expected[1])
    assert model.ring_purity_at_pi_over_8(size, (0, size - 1)) == Fraction(expected[0])
    assert coefficient_gap(size, model.ring_edges(size), {0, size - 1}, size + 2) == (0,) * (size // 2 + 2)


def test_weighted_square_cycle_coefficient():
    edges = tuple((u, v, w) for (u, v, _), w in zip(model.ring_edges(4), (1, 2, 3, 5), strict=True))
    assert coefficient_gap(4, edges, {0}, 4) == (0, 0, 960)


def test_shorter_unchanged_cycle_and_cancellation():
    # The square and hexagon share one vertex. Only the hexagon changes sign.
    hexagon = ((0, 4, 1), (4, 5, 1), (5, 6, 1), (6, 7, 1), (7, 8, 1), (8, 0, 1))
    assert coefficient_gap(9, model.ring_edges(4) + hexagon, {4}, 6) == (0, 0, 0, -128)
    # Two changed four-cycles contribute with opposite signs.
    opposite = tuple((u + 4, v + 4, -w if u == 0 else w) for u, v, w in model.ring_edges(4))
    assert coefficient_gap(8, model.ring_edges(4) + opposite, {0, 4}, 6) == (0, 0, 0, 0)


def test_tree_signs_leave_all_checked_coefficients_equal():
    assert coefficient_gap(4, ((0, 1, 2), (1, 2, 3), (2, 3, 5)), {0, 1}, 8) == (0,) * 5


def check_receipt(result):
    square, hexagon = result["cycles"]
    assert square["signed_purity_gap_at_pi_over_8"] == "1/8"
    assert hexagon["signed_purity_gap_at_pi_over_8"] == "-1/32"
    for ring, coefficient in ((square, 32), (hexagon, -128)):
        plus, minus, gauge = (ring["cases"][name] for name in ("positive", "one_negative", "vertex_switched"))
        first, second = (list(map(Fraction, row["purity_coefficients_even_degrees"])) for row in (plus, minus))
        assert first[0] == second[0] == 1
        assert sum(count for _, count in plus["phase_histogram"]) == 4 ** ring["spins"]
        assert first[:-1] == second[:-1]
        assert first[-1] - second[-1] == coefficient
        assert plus["phase_histogram"] == gauge["phase_histogram"]


def test_archived_receipt_and_cli(capsys, monkeypatch):
    monkeypatch.setattr("sys.argv", [model.__file__])
    runpy.run_path(model.__file__, run_name="__main__")
    recorded = json.loads((ROOT / "docs/republication_evidence/signed_cut_receipt.json").read_bytes())
    assert json.loads(capsys.readouterr().out) == recorded
    check_receipt(recorded)
    monkeypatch.setattr("sys.argv", [model.__file__, "--check"])
    runpy.run_path(model.__file__, run_name="__main__")
    assert capsys.readouterr().out.strip() == "PASS: optimized Python reproduces the exact signed-cut receipt"
    real_loads = json.loads
    monkeypatch.setattr("json.loads", lambda s: {"tampered": True} if "po000.signed-cut-purity.v1" in s and "program_sha256" in s and s.startswith("{\n") else real_loads(s))
    with pytest.raises(SystemExit, match="FAIL: signed-cut receipt differs"):
        runpy.run_path(model.__file__, run_name="__main__")


def test_archived_lean_census_binds_source_and_named_declarations():
    recorded = json.loads((ROOT / "lean4/signed_cut_cycle_census.json").read_bytes())
    source = ROOT / recorded["source"]
    report_names = {
        f"SignedCutCycle.{line.removeprefix('#print axioms ')}"
        for line in source.read_text(encoding="utf-8").splitlines()
        if line.startswith("#print axioms ")
    }
    assert source == ROOT / "lean4/SignedCutCycle.lean"
    assert sha256(source.read_bytes()).hexdigest() == recorded["source_sha256"]
    assert len(report_names) == 4 and set(recorded["axioms"]) == report_names
    assert all(axioms == ["propext"] for axioms in recorded["axioms"].values())


def test_historical_aer_audit_binds_counts_and_reduces_every_contrast():
    folder = ROOT / "docs/physical_review_a"
    recorded = json.loads((folder / "bond_sign_swap_receipt.json").read_bytes())
    counts_bytes = (folder / "bond_sign_swap_counts.json").read_bytes()
    bar = recorded["single_mean_hoeffding_radius"]
    assert sha256(counts_bytes).hexdigest() == recorded["counts_sha256"]
    assert sha256((ROOT / "code/republication/bond_sign_swap.py").read_bytes()).hexdigest() == recorded["program_sha256"]
    shots = recorded["shots_per_circuit"]
    scores = {}
    for case in json.loads(counts_bytes)["counts"]:
        counts = case["counts"]
        assert sum(counts.values()) == shots
        signed_count = sum(
            (-1 if (bits[:2] == "11") != (bits[2:] == "11") else 1) * n
            for bits, n in counts.items()
        )
        scores[case["level"], case["sign_case"]] = signed_count / shots
    assert len(scores) == 18 and len(recorded["contrasts"]) == 6
    for row in recorded["contrasts"]:
        level = row["level"]
        gap = scores[level, "positive_loop"] - scores[level, "negative_loop"]
        assert gap == row["measured_gap"]
        lo, hi = row["simultaneous_interval"]
        assert isclose(lo, gap - 2 * bar, abs_tol=1e-14)
        assert isclose(hi, gap + 2 * bar, abs_tol=1e-14)
    assert sum(row["simultaneous_interval"][0] > 0 for row in recorded["contrasts"]) == 5


@pytest.mark.parametrize(
    ("original", "mutation"),
    [
        ("2 ** half_differences.count(0)", "1"),
        ("(-1) ** (degree // 2)", "1"),
        ("-1 if u in negative else 1", "1"),
        ("for other_row in energies:", "for other_row in (row,):"),
        ("2 ** (2 * size)", "2 ** (2 * size + 1)"),
        ("str(plus - minus)", "str(minus - plus)"),
    ],
)
def test_exact_controls_reject_each_source_mutant(original, mutation):
    path = Path(model.__file__)
    source = path.read_text(encoding="utf-8")
    assert source.count(original) == 1
    namespace = {"__file__": str(path), "__name__": "mutant"}
    exec(compile(source.replace(original, mutation), str(path), "exec"), namespace)
    function = namespace["receipt"]
    with pytest.raises(AssertionError):
        check_receipt(function())
