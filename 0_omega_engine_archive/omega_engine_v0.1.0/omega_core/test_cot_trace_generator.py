#!/usr/bin/env python3
"""Tests for cot_trace_generator.py -- CoT trace generation pipeline.

Covers:
  - generate_cot_trace(): all 7 categories, solver-backed vs strategy-only
  - epistemic_filter(): passes clean traces, rejects bad ones
  - Trace format: \\boxed{} present, no hidden assumptions, no restated problem
  - generate_training_csv(): batch processing, stats, output format
"""

import csv
import os
import sys
import tempfile

sys.path.insert(0, os.path.dirname(__file__))

from cot_trace_generator import (
    epistemic_filter,
    generate_cot_trace,
    generate_training_csv,
)


# ═══════════════════════════════════════════════════════════════════════════════
# generate_cot_trace: Solver-backed categories
# ═══════════════════════════════════════════════════════════════════════════════


def test_cot_trace_numeral_solver_backed():
    """Numeral trace uses solver and contains correct boxed answer."""
    prompt = (
        "In the Wonderland numeral system:\n"
        "1 -> I\n5 -> V\n10 -> X\n"
        "Now, write the number 42 in the Wonderland numeral system."
    )
    result = generate_cot_trace(prompt, "XLII")
    assert result["category"] == "numeral"
    assert result["solver_used"] is True
    assert result["answer"] == "XLII"
    assert "\\boxed{XLII}" in result["chain_of_thought"]


def test_cot_trace_numeral_decomposition():
    """Numeral trace shows decomposition steps."""
    prompt = "numeral system\nNow, write the number 1994"
    result = generate_cot_trace(prompt, "MCMXCIV")
    cot = result["chain_of_thought"]
    assert "Decompose:" in cot
    assert "1994" in cot


def test_cot_trace_cipher_solver_backed():
    """Cipher trace uses solver and contains correct boxed answer."""
    prompt = (
        "Here are the encryption rules:\n"
        "ypq -> the\n"
        "nby -> cat\n"
        "Now decrypt: ypq nby"
    )
    result = generate_cot_trace(prompt, "the cat")
    assert result["category"] == "cipher"
    assert result["solver_used"] is True
    assert result["answer"] == "the cat"
    assert "\\boxed{the cat}" in result["chain_of_thought"]


def test_cot_trace_cipher_mentions_examples():
    """Cipher trace mentions the number of example pairs."""
    prompt = (
        "Here are the encryption rules:\n"
        "abc -> the\n"
        "def -> cat\n"
        "ghi -> dog\n"
        "Now decrypt: abc"
    )
    result = generate_cot_trace(prompt, "the")
    cot = result["chain_of_thought"]
    assert "example pairs" in cot.lower() or "substitution cipher" in cot.lower()


def test_cot_trace_unit_solver_backed():
    """Unit trace uses solver and contains boxed answer."""
    prompt = (
        "In this unit conversion:\n"
        "1.00 units becomes 2.50\n"
        "2.00 units becomes 5.00\n"
        "Now convert: 3.00"
    )
    result = generate_cot_trace(prompt, "7.50")
    assert result["category"] == "unit"
    assert result["solver_used"] is True
    assert result["answer"] == "7.50"
    assert "\\boxed{7.50}" in result["chain_of_thought"]


def test_cot_trace_unit_mentions_factor():
    """Unit trace mentions the conversion factor."""
    prompt = (
        "In this unit conversion:\n"
        "1.00 units becomes 2.50\n"
        "2.00 units becomes 5.00\n"
        "Now convert: 3.00"
    )
    result = generate_cot_trace(prompt, "7.50")
    cot = result["chain_of_thought"]
    assert "factor" in cot.lower() or "conversion" in cot.lower()


def test_cot_trace_gravity_solver_backed():
    """Gravity trace uses solver and contains boxed answer."""
    prompt = (
        "In this gravitational environment:\n"
        "t = 1.00 s, distance = 5.00\n"
        "t = 2.00 s, distance = 20.00\n"
        "Determine the distance at t = 3.00"
    )
    result = generate_cot_trace(prompt, "45.0")
    assert result["category"] == "gravity"
    assert result["solver_used"] is True
    assert "\\boxed{" in result["chain_of_thought"]


def test_cot_trace_gravity_mentions_g():
    """Gravity trace mentions computing g from observations."""
    prompt = (
        "In this gravitational environment:\n"
        "t = 1.00 s, distance = 5.00\n"
        "t = 2.00 s, distance = 20.00\n"
        "Find the distance at t = 3.00"
    )
    result = generate_cot_trace(prompt, "45.0")
    cot = result["chain_of_thought"]
    assert "gravitational" in cot.lower() or "g =" in cot.lower() or "g=" in cot.lower()


# ═══════════════════════════════════════════════════════════════════════════════
# generate_cot_trace: Strategy-only categories
# ═══════════════════════════════════════════════════════════════════════════════


def test_cot_trace_bit_strategy_only():
    """Bit manipulation trace is strategy-only with placeholder boxed."""
    prompt = "Here are the bit manipulation rules:\n10101010 -> 01010101\nDetermine the output for: 11001100"
    result = generate_cot_trace(prompt, "00110011")
    assert result["category"] == "bit"
    assert result["solver_used"] is False
    assert result["answer"] == ""
    assert "\\boxed{}" in result["chain_of_thought"]


def test_cot_trace_numeric_equation_strategy_only():
    """Numeric equation trace is strategy-only."""
    prompt = "Given the transformation rules:\n2 + 3 = 8\n4 + 1 = 7\nDetermine the result of: 5 + 2 = ?"
    result = generate_cot_trace(prompt, "10")
    assert result["category"] == "numeric_equation"
    assert result["solver_used"] is False
    assert result["answer"] == ""


def test_cot_trace_symbol_equation_strategy_only():
    """Symbol equation trace is strategy-only."""
    prompt = "Given the transformation rules:\nabc @ def = abcdef\nghi @ jkl = ghijkl\nDetermine the result of: xyz @ uvw = ?"
    result = generate_cot_trace(prompt, "xyzuvw")
    assert result["category"] == "symbol_equation"
    assert result["solver_used"] is False
    assert result["answer"] == ""


def test_strategy_traces_contain_template():
    """Strategy-only traces include the prompt template content."""
    prompt = "Here are the bit manipulation rules:\n10101010 -> 01010101\nDetermine the output for: 11001100"
    result = generate_cot_trace(prompt, "00110011")
    cot = result["chain_of_thought"]
    # Should contain strategy from the bit template
    assert "bit" in cot.lower()


# ═══════════════════════════════════════════════════════════════════════════════
# epistemic_filter
# ═══════════════════════════════════════════════════════════════════════════════


def test_epistemic_filter_passes_clean_trace():
    """Clean trace passes all 4 detectors."""
    trace = "Step 1: Convert number.\nDecompose: M*1=1000, XL*1=40, II*1=2.\nConcatenate: MXLII\n\\boxed{MXLII}"
    assert epistemic_filter(trace, "some prompt", "MXLII") is True


def test_epistemic_filter_rejects_hidden_assumption():
    """Trace with assumption keyword is rejected."""
    trace = "Assume the factor is 2.5.\n\\boxed{7.50}"
    assert epistemic_filter(trace, "convert", "7.50") is False


def test_epistemic_filter_rejects_restated_problem():
    """Trace that mostly repeats the prompt is rejected."""
    prompt = "convert the number 42 to roman numerals"
    trace = "convert the number 42 to roman numerals answer"
    assert epistemic_filter(trace, prompt, "XLII") is False


def test_epistemic_filter_rejects_wrong_answer():
    """Trace with wrong boxed answer is rejected."""
    trace = "Some reasoning.\n\\boxed{WRONG}"
    assert epistemic_filter(trace, "prompt", "RIGHT") is False


def test_epistemic_filter_rejects_no_boxed():
    """Trace with no boxed answer is rejected."""
    trace = "Some reasoning without an answer."
    assert epistemic_filter(trace, "prompt", "42") is False


def test_solver_backed_traces_pass_sieve():
    """Traces from all 4 deterministic solvers pass the epistemic sieve."""
    test_cases = [
        ("numeral system\nNow, write the number 42", "XLII"),
        (
            "Here are the encryption rules:\n"
            "ypq -> the\nnby -> cat\nNow decrypt: ypq nby",
            "the cat",
        ),
        (
            "In this unit conversion:\n"
            "1.00 units becomes 2.50\n2.00 units becomes 5.00\n"
            "Now convert: 3.00",
            "7.50",
        ),
        (
            "In this gravitational environment:\n"
            "t = 1.00 s, distance = 5.00\n"
            "t = 2.00 s, distance = 20.00\n"
            "Determine the distance at t = 3.00",
            "45.0",
        ),
    ]
    for prompt, expected in test_cases:
        result = generate_cot_trace(prompt, expected)
        if result["solver_used"]:
            passes = epistemic_filter(
                result["chain_of_thought"], prompt, result["answer"]
            )
            assert passes, (
                f"Solver-backed trace for {result['category']} failed epistemic sieve"
            )


# ═══════════════════════════════════════════════════════════════════════════════
# generate_training_csv
# ═══════════════════════════════════════════════════════════════════════════════


def test_generate_training_csv_basic():
    """Batch processing produces output CSV and correct stats."""
    # Create a small input CSV
    with tempfile.NamedTemporaryFile(
        mode="w", suffix=".csv", delete=False, newline="", encoding="utf-8"
    ) as f:
        writer = csv.writer(f)
        writer.writerow(["id", "prompt", "answer"])
        writer.writerow([
            "1",
            "numeral system\nNow, write the number 7",
            "VII",
        ])
        writer.writerow([
            "2",
            "numeral system\nNow, write the number 42",
            "XLII",
        ])
        input_path = f.name

    with tempfile.NamedTemporaryFile(suffix=".csv", delete=False) as f:
        output_path = f.name

    try:
        stats = generate_training_csv(input_path, output_path)
        assert stats["total"] == 2
        assert stats["output_rows"] >= 1

        # Read output and verify format
        with open(output_path, encoding="utf-8") as f:
            reader = csv.DictReader(f)
            rows = list(reader)
        assert len(rows) == stats["output_rows"]
        expected_cols = {"id", "prompt", "chain_of_thought", "answer", "category"}
        assert set(reader.fieldnames) == expected_cols
    finally:
        os.unlink(input_path)
        os.unlink(output_path)


def test_generate_training_csv_stats_structure():
    """Stats dict has expected keys and per-category breakdown."""
    with tempfile.NamedTemporaryFile(
        mode="w", suffix=".csv", delete=False, newline="", encoding="utf-8"
    ) as f:
        writer = csv.writer(f)
        writer.writerow(["id", "prompt", "answer"])
        writer.writerow([
            "1",
            "numeral system\nNow, write the number 1",
            "I",
        ])
        input_path = f.name

    with tempfile.NamedTemporaryFile(suffix=".csv", delete=False) as f:
        output_path = f.name

    try:
        stats = generate_training_csv(input_path, output_path)
        assert "total" in stats
        assert "solver_backed" in stats
        assert "strategy_only" in stats
        assert "sieve_passed" in stats
        assert "sieve_failed" in stats
        assert "output_rows" in stats
        assert "per_category" in stats
        assert "numeral" in stats["per_category"]
    finally:
        os.unlink(input_path)
        os.unlink(output_path)


def test_generate_training_csv_mixed_categories():
    """Batch with both solver-backed and strategy-only categories."""
    with tempfile.NamedTemporaryFile(
        mode="w", suffix=".csv", delete=False, newline="", encoding="utf-8"
    ) as f:
        writer = csv.writer(f)
        writer.writerow(["id", "prompt", "answer"])
        # Solver-backed (numeral)
        writer.writerow([
            "1",
            "numeral system\nNow, write the number 10",
            "X",
        ])
        # Strategy-only (bit)
        writer.writerow([
            "2",
            "Here are the bit manipulation rules:\n10101010 -> 01010101\nDetermine the output for: 11001100",
            "00110011",
        ])
        input_path = f.name

    with tempfile.NamedTemporaryFile(suffix=".csv", delete=False) as f:
        output_path = f.name

    try:
        stats = generate_training_csv(input_path, output_path)
        assert stats["total"] == 2
        assert stats["solver_backed"] >= 1
        assert stats["strategy_only"] >= 1
        # Both should be in output (solver passed sieve, strategy always included)
        assert stats["output_rows"] == 2
    finally:
        os.unlink(input_path)
        os.unlink(output_path)


def test_generate_training_csv_output_has_boxed():
    r"""Output traces contain \boxed{} markers."""
    with tempfile.NamedTemporaryFile(
        mode="w", suffix=".csv", delete=False, newline="", encoding="utf-8"
    ) as f:
        writer = csv.writer(f)
        writer.writerow(["id", "prompt", "answer"])
        writer.writerow([
            "1",
            "numeral system\nNow, write the number 7",
            "VII",
        ])
        input_path = f.name

    with tempfile.NamedTemporaryFile(suffix=".csv", delete=False) as f:
        output_path = f.name

    try:
        generate_training_csv(input_path, output_path)
        with open(output_path, encoding="utf-8") as f:
            reader = csv.DictReader(f)
            for row in reader:
                assert "\\boxed{" in row["chain_of_thought"], (
                    f"Trace missing \\boxed: {row['chain_of_thought'][:100]}"
                )
    finally:
        os.unlink(input_path)
        os.unlink(output_path)


# ═══════════════════════════════════════════════════════════════════════════════
# Runner
# ═══════════════════════════════════════════════════════════════════════════════


def _run_all_tests():
    """Discover and run all test_ functions in this module."""
    import inspect

    module = sys.modules[__name__]
    tests = [
        (name, obj)
        for name, obj in inspect.getmembers(module, inspect.isfunction)
        if name.startswith("test_")
    ]

    passed = 0
    failed = 0
    errors = []

    for name, fn in sorted(tests):
        try:
            fn()
            passed += 1
            print(f"  PASS: {name}")
        except Exception as e:
            failed += 1
            errors.append((name, e))
            print(f"  FAIL: {name}: {e}")

    print(f"\n{'=' * 60}")
    print(f"  Results: {passed} passed, {failed} failed, {passed + failed} total")
    print(f"{'=' * 60}")

    if errors:
        print("\nFailed tests:")
        for name, e in errors:
            print(f"  {name}: {e}")
        sys.exit(1)
    else:
        print("\nPASS: All tests passed.")


if __name__ == "__main__":
    _run_all_tests()
