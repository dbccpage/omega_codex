#!/usr/bin/env python3
"""Tests for lora_trainer.py puzzle-type CoT scaffolding."""

import csv
import os
import sys
import tempfile

# Add parent dir to path so we can import lora_trainer
sys.path.insert(0, os.path.dirname(__file__))

from lora_trainer import (
    detect_puzzle_type,
    format_chat_example,
    generate_cot_scaffold,
    load_train_csv,
)


# ---------------------------------------------------------------------------
# detect_puzzle_type tests
# ---------------------------------------------------------------------------


def test_detect_bit_manipulation():
    prompt = "This puzzle involves bit manipulation of 8-bit binary numbers."
    assert detect_puzzle_type(prompt) == "bit_manipulation"


def test_detect_encryption():
    prompt = "Apply the encryption rule to transform the input text."
    assert detect_puzzle_type(prompt) == "encryption"


def test_detect_numeral_system():
    prompt = "Convert between numeral system representations."
    assert detect_puzzle_type(prompt) == "numeral_system"


def test_detect_unit_conversion():
    prompt = "Perform the unit conversion using the hidden ratio."
    assert detect_puzzle_type(prompt) == "unit_conversion"


def test_detect_gravitational():
    prompt = "Calculate the gravitational force with hidden constant."
    assert detect_puzzle_type(prompt) == "gravitational"


def test_detect_symbol_transformation():
    prompt = "Apply the transformation rules to the equations below."
    assert detect_puzzle_type(prompt) == "symbol_transformation"


def test_detect_unknown_type():
    prompt = "Some completely unrecognized puzzle format here."
    assert detect_puzzle_type(prompt) == "unknown"


def test_detect_case_insensitive():
    prompt = "This puzzle involves BIT MANIPULATION of binary numbers."
    assert detect_puzzle_type(prompt) == "bit_manipulation"


# ---------------------------------------------------------------------------
# generate_cot_scaffold tests
# ---------------------------------------------------------------------------


def test_scaffold_bit_manipulation_content():
    result = generate_cot_scaffold("bit_manipulation", "01010101")
    assert "bit manipulation puzzle" in result
    assert "bitwise operation" in result
    assert "\\boxed{01010101}" in result


def test_scaffold_encryption_content():
    result = generate_cot_scaffold("encryption", "hello")
    assert "text encryption" in result
    assert "letter shift" in result
    assert "\\boxed{hello}" in result


def test_scaffold_numeral_system_content():
    result = generate_cot_scaffold("numeral_system", "XIV")
    assert "numeral system" in result
    assert "\\boxed{XIV}" in result


def test_scaffold_unit_conversion_content():
    result = generate_cot_scaffold("unit_conversion", "42.0")
    assert "unit conversion" in result
    assert "ratio" in result
    assert "\\boxed{42.0}" in result


def test_scaffold_gravitational_content():
    result = generate_cot_scaffold("gravitational", "9.81")
    assert "gravitational" in result
    assert "\\boxed{9.81}" in result


def test_scaffold_symbol_transformation_content():
    result = generate_cot_scaffold("symbol_transformation", "x+y=z")
    assert "symbol transformation" in result
    assert "substitution table" in result
    assert "\\boxed{x+y=z}" in result


def test_scaffold_unknown_fallback():
    result = generate_cot_scaffold("unknown", "42")
    assert "hidden pattern" in result
    assert "\\boxed{42}" in result


# ---------------------------------------------------------------------------
# format_chat_example tests
# ---------------------------------------------------------------------------


def test_format_with_puzzle_type_detection():
    example = {
        "id": "1",
        "prompt": "This bit manipulation puzzle uses 8-bit binary.",
        "answer": "01010101",
    }
    result = format_chat_example(example)
    assert "bit manipulation puzzle" in result
    assert "\\boxed{01010101}" in result
    assert "<extra_id_0>System" in result
    assert "<extra_id_1>User" in result
    assert "<extra_id_1>Assistant" in result


def test_format_chain_of_thought_override():
    """chain_of_thought column overrides auto-generated scaffold."""
    example = {
        "id": "1",
        "prompt": "This bit manipulation puzzle uses 8-bit binary.",
        "answer": "01010101",
        "chain_of_thought": "Custom reasoning: The answer is \\boxed{01010101}",
    }
    result = format_chat_example(example)
    assert "Custom reasoning" in result
    # Should NOT contain auto-generated scaffold
    assert "Step 1: This is a bit manipulation" not in result


def test_format_unknown_type_gets_fallback():
    example = {
        "id": "1",
        "prompt": "Some mystery puzzle.",
        "answer": "42",
    }
    result = format_chat_example(example)
    assert "hidden pattern" in result
    assert "\\boxed{42}" in result


def test_format_without_tokenizer():
    """Without tokenizer, uses manual template."""
    example = {
        "id": "1",
        "prompt": "Apply the encryption rule.",
        "answer": "hello",
    }
    result = format_chat_example(example, tokenizer=None)
    assert "<extra_id_0>System" in result
    assert "<extra_id_1>User" in result


# ---------------------------------------------------------------------------
# load_train_csv tests
# ---------------------------------------------------------------------------


def test_load_csv_basic():
    with tempfile.NamedTemporaryFile(mode="w", suffix=".csv", delete=False, newline="") as f:
        writer = csv.DictWriter(f, fieldnames=["id", "prompt", "answer"])
        writer.writeheader()
        writer.writerow({"id": "1", "prompt": "test prompt", "answer": "42"})
        writer.writerow({"id": "2", "prompt": "another prompt", "answer": "hello"})
        path = f.name

    try:
        examples = load_train_csv(path)
        assert len(examples) == 2
        assert examples[0]["id"] == "1"
        assert examples[0]["prompt"] == "test prompt"
        assert examples[0]["answer"] == "42"
        assert "chain_of_thought" not in examples[0]
    finally:
        os.unlink(path)


def test_load_csv_with_chain_of_thought():
    with tempfile.NamedTemporaryFile(mode="w", suffix=".csv", delete=False, newline="") as f:
        writer = csv.DictWriter(f, fieldnames=["id", "prompt", "answer", "chain_of_thought"])
        writer.writeheader()
        writer.writerow({
            "id": "1",
            "prompt": "test",
            "answer": "42",
            "chain_of_thought": "Step 1: think. \\boxed{42}",
        })
        path = f.name

    try:
        examples = load_train_csv(path)
        assert len(examples) == 1
        assert examples[0]["chain_of_thought"] == "Step 1: think. \\boxed{42}"
    finally:
        os.unlink(path)


# ---------------------------------------------------------------------------
# Integration: dry-run with real data
# ---------------------------------------------------------------------------


def test_dry_run_with_real_data():
    """Integration test: dry-run with real nvidia_training.csv if available."""
    real_csv = os.path.join(
        os.path.dirname(__file__),
        "..", "OpenMathReasoning", "nvidia_training.csv"
    )
    if not os.path.exists(real_csv):
        return  # Skip if real data not available

    examples = load_train_csv(real_csv)
    assert len(examples) == 9500

    # Verify all examples get classified
    types_seen = set()
    for ex in examples:
        ptype = detect_puzzle_type(ex["prompt"])
        types_seen.add(ptype)
        # Every example should produce a non-empty formatted string
        formatted = format_chat_example(ex)
        assert len(formatted) > 100
        assert "\\boxed{" in formatted

    # Should see all 6 types
    assert len(types_seen) >= 6
    assert "unknown" not in types_seen


# ---------------------------------------------------------------------------
# Run all tests
# ---------------------------------------------------------------------------


def run_tests():
    """Run all test functions and report results."""
    import inspect

    test_functions = [
        (name, obj)
        for name, obj in inspect.getmembers(sys.modules[__name__])
        if name.startswith("test_") and callable(obj)
    ]

    passed = 0
    failed = 0
    for name, func in sorted(test_functions):
        try:
            func()
            passed += 1
            print(f"  PASS: {name}")
        except Exception as e:
            failed += 1
            print(f"  FAIL: {name} — {e}")

    total = passed + failed
    print(f"\n{passed}/{total} tests passed")
    if failed > 0:
        sys.exit(1)
    print("PASS: All tests passed.")


if __name__ == "__main__":
    run_tests()
