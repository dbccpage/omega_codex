"""Always-failing controls are not checks that silently pass."""

from __future__ import annotations

import json
from pathlib import Path

import pytest

from anomalon.omega_engine.operations.domain.cicd.tautology_scan import Finding, _live_findings, scan_rust


@pytest.mark.parametrize(
    "source",
    [
        "fn fail() { assert!(false); }",
        'fn fail() { assert!(false, "unexpected result"); }',
        "fn fail() { loop { assert!(false); } }",
    ],
)
def test_always_failing_assertion_is_not_a_tautological_success(source):
    assert list(scan_rust("probe.rs", source)) == []


@pytest.mark.parametrize(
    "source,kind,detail",
    [
        ("fn f() { assert!(true); }", "ASSERT_LITERAL", "asserts the literal true"),
        ('fn f() { assert!(true, "vacuous"); }', "ASSERT_LITERAL", "asserts the literal true"),
        ("fn f() { assert_eq!(false, false); }", "SELF_COMPARISON", "both sides are `false`"),
        ("fn f() { assert_eq!(1, 1); }", "SELF_COMPARISON", "both sides are `1`"),
        ("fn f() { assert_eq!(value, value); }", "SELF_COMPARISON", "both sides are `value`"),
        (
            "fn f(x: bool) -> bool { match x { true => true, false => true } }",
            "ALL_ARMS_IDENTICAL",
            "2 arm(s) all yield true",
        ),
    ],
)
def test_existing_true_positive_detectors_still_fire(source, kind, detail):
    findings = list(scan_rust("probe.rs", source))
    assert findings == [Finding(kind, "probe.rs", 1, detail)]
    assert _live_findings(findings, {}) == findings


def test_extra_occurrence_in_a_frozen_file_is_still_live():
    findings = list(scan_rust("probe.rs", "fn f() { assert!(true); assert!(true); }"))
    assert len(findings) == 2
    assert _live_findings(findings, {findings[0].key(): 1}) == findings[1:]


def test_path_migration_does_not_expand_the_frozen_exemption_capacity():
    root = next(p for p in Path(__file__).resolve().parents if (p / "pyproject.toml").is_file())
    payload = json.loads(
        (
            root / "anomalon/omega_engine/operations/infrastructure/cicd/tautology_scan_allowlist.json"
        ).read_text()
    )
    allow = payload["allow"]
    # Permit legitimate future burn-downs; never require exemptions to remain.
    assert len(allow) <= 14 and sum(allow.values()) <= 14
    for path in (
        "auto_p/src/compiler/lambda_emitter.rs",
        "omega_contracts/src/enforcement_artifacts.rs",
        "omega_solvers/src/data_difference_ledger.rs",
    ):
        assert (root / "omega_engine/crates_rs" / path).is_file()
        assert (
            sum(count for key, count in allow.items() if f":omega_engine/crates_rs/{path}:" in key)
            <= 1
        )


@pytest.mark.parametrize(
    "data",
    [
        'r#"fn old() { assert_eq!(stale, stale); match x { A => true, B => true } }"#',
        'br##"// quote "# remains data\nassert_eq!(stale, stale);"##',
        r'"fixture \"assert_eq!(stale, stale)\" and /*" ',
    ],
)
def test_fixture_source_is_data_but_the_following_assertion_is_live(data):
    source = f"fn test() {{ let sample = {data};\n assert_eq!(live, live); }}"
    assert list(scan_rust("fixture.rs", source)) == [
        Finding("SELF_COMPARISON", "fixture.rs", data.count("\n") + 2, "both sides are `live`")
    ]


@pytest.mark.parametrize("operands", ['"fixed", derived_tag', 'derived_tag, "fixed"', '1, compute(a, b)'])
def test_computed_operands_can_falsify_equality_and_inequality(operands):
    source = f"fn check() {{ assert_ne!({operands}); assert_eq!({operands}); }}"
    assert list(scan_rust("probe.rs", source)) == []


def test_literal_inequality_and_real_assertions_survive_quoted_punctuation():
    source = 'fn f() { let sample = r#"assert!(true)"#; assert_ne!(1, 2); assert_eq!(x, x); }'
    findings = list(scan_rust("probe.rs", source))
    assert [(f.kind, f.line) for f in findings] == [("ASSERT_LITERAL", 1), ("SELF_COMPARISON", 1)]


def test_match_with_distinct_block_arm_between_equal_simple_arms_can_discriminate():
    value = 'match v { A => "none", B(x) => { state.push(x); "other" } C { .. } => "none", }'
    assert list(scan_rust("probe.rs", value)) == []


def test_pure_block_arms_and_quoted_delimiters_still_detect_a_constant_match():
    value = 'match v { A => { "},(" } B => "},(", C => { "},(" }, }'
    assert list(scan_rust("probe.rs", value)) == [
        Finding("ALL_ARMS_IDENTICAL", "probe.rs", 1, '3 arm(s) all yield "},("')
    ]


@pytest.mark.parametrize(
    "source,first",
    [
        ("assert_eq!(1, 1u32)", "1"),
        ("assert_eq!(1, 0x01)", "1"),
        ("assert_eq!(true, (true))", "true"),
        ('assert_eq!("stable", r#"stable"#)', '"stable"'),
        ("assert_ne!(1, 2u32)", "1"),
    ],
)
def test_constant_operands_with_different_rust_spelling_still_fire(source, first):
    assert list(scan_rust("probe.rs", source)) == [
        Finding("ASSERT_LITERAL", "probe.rs", 1, f"asserts the literal {first}")
    ]


@pytest.mark.parametrize("other", ["x", "(x)", 'r#"stable"#.len()', "0x01 + x"])
def test_constant_compared_with_runtime_operand_can_still_fail(other):
    assert list(scan_rust("probe.rs", f"assert_eq!(1, {other})")) == []


def test_match_search_counts_executable_text_and_retains_file_lines():
    comment = "/*" + "hidden " * 32 + "\n*/"
    source = f"fn probe(flag: bool) {{\nmatch flag {comment} {{ true => true, false => true }};\nassert!(true);\n}}"
    assert list(scan_rust("probe.rs", source)) == [
        Finding("ALL_ARMS_IDENTICAL", "probe.rs", 2, "2 arm(s) all yield true"),
        Finding("ASSERT_LITERAL", "probe.rs", 4, "asserts the literal true"),
    ]
