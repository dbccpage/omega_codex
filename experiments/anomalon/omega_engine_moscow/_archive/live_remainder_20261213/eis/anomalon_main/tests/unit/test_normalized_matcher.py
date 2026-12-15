"""Unit tests for Feature 15: NormalizedMatcher and Central Tolerance Thymus screening."""

from __future__ import annotations

import pytest

from omega_engine_epistemic_immune_system.domain.normalize import (
    NORMALIZER_VERSION_HASH,
    normalize_python,
)
from omega_engine_epistemic_immune_system.domain.safe_pattern import (
    UnsafePatternRefusal,
    compile_safe_pattern,
)
from omega_engine_epistemic_immune_system.domain.thymus import (
    NormalizedMatcher,
    ThymusGate,
)
from omega_engine_epistemic_immune_system.domain.value_objects import DetectorRule


def test_normalize_python_value_preserving_steps() -> None:
    # 1. BOM strip
    bom_code = "\ufeffdef foo():\n    return 42\n"
    norm = normalize_python(bom_code)
    assert "strip_bom" in norm.steps
    assert not norm.text.startswith("\ufeff")
    assert norm.parses is True

    # 2. CRLF to LF
    crlf_code = "def bar():\r\n    return 1\r\n"
    norm = normalize_python(crlf_code)
    assert "crlf_to_lf" in norm.steps
    assert "\r\n" not in norm.text

    # 3. Outer markdown fence unwrap
    fenced_code = "```python\ndef baz():\n    return 99\n```"
    norm = normalize_python(fenced_code)
    assert "unwrap_markdown_fence" in norm.steps
    assert norm.text == "def baz():\n    return 99\n"
    assert norm.parses is True

    # 4. Trailing whitespace strip
    trailing_code = "def qux():    \n    return 7   \n"
    norm = normalize_python(trailing_code)
    assert "strip_trailing_whitespace" in norm.steps
    assert norm.text == "def qux():\n    return 7\n"

    # 5. Non-value-preserving whitespace inside triple-quoted string is refused
    string_code = 's = """line 1   \nline 2"""'
    norm = normalize_python(string_code)
    assert any("strip_trailing_whitespace" in r for r in norm.refused)
    assert norm.text == string_code  # Unmodified


def test_normalized_matcher_antigen_matching() -> None:
    matcher = NormalizedMatcher(matcher_id="normalized_py")
    assert matcher.matcher_id == "normalized_py"
    assert matcher.normalizer_version_hash == NORMALIZER_VERSION_HASH

    rule = DetectorRule(
        rule_id="RULE-FAIL",
        target_epitope="HAL-FAIL",
        match_pattern=r"def dangerous_call\(\):",
        matcher_id="normalized_py",
    )

    # Input has CRLF and outer markdown fence
    raw_content = "```python\r\ndef dangerous_call():\r\n    return None\r\n```"
    matches = matcher.match_antigen(raw_content, [rule])
    assert len(matches) == 1
    assert matches[0].detector_id == "RULE-FAIL"
    assert matches[0].epitope_name == "HAL-FAIL"


def test_thymus_selection_result_carries_matcher_provenance() -> None:
    gate = ThymusGate(self_panel=["def clean_function():\n    pass\n"])
    matcher = NormalizedMatcher(matcher_id="test_matcher")

    clean_rule = DetectorRule(
        rule_id="RULE-CLEAN",
        target_epitope="HAL-CLEAN",
        match_pattern=r"def evil_function\(\):",
        matcher_id="test_matcher",
    )

    res = gate.evaluate_rule(clean_rule, matcher=matcher)
    assert res.is_admitted is True
    assert res.matcher_id == "test_matcher"
    assert res.normalizer_version_hash == matcher.normalizer_version_hash
    assert res.autoimmune_violations == 0

    # Auto-reactive rule fires on clean self fixture
    toxic_rule = DetectorRule(
        rule_id="RULE-TOXIC",
        target_epitope="HAL-TOXIC",
        match_pattern=r"def clean_function\(\):",
        matcher_id="test_matcher",
    )
    res_toxic = gate.evaluate_rule(toxic_rule, matcher=matcher)
    assert res_toxic.is_admitted is False
    assert res_toxic.autoimmune_violations == 1
    assert res_toxic.matcher_id == "test_matcher"


def test_safe_pattern_bounds() -> None:
    # Max pattern length <= 256
    too_long = "a" * 257
    with pytest.raises(UnsafePatternRefusal) as exc:
        compile_safe_pattern(too_long)
    assert exc.value.code == "PATTERN_TOO_LONG"

    # Unbounded repeats refused
    with pytest.raises(UnsafePatternRefusal) as exc:
        compile_safe_pattern(r"a+b")
    assert exc.value.code == "PATTERN_UNBOUNDED_REPEAT"

    # Nested quantifiers refused
    with pytest.raises(UnsafePatternRefusal) as exc:
        compile_safe_pattern(r"(a{1,5}){1,5}")
    assert exc.value.code == "PATTERN_NESTED_QUANTIFIER"
