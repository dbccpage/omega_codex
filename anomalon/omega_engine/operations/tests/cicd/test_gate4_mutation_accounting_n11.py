"""Gate 4 must not grade A from a Mutation Accounting count line.

Report 54 N11. AuthorityEffect: None. A count is not a harness table.
"""

from __future__ import annotations

from pathlib import Path

from anomalon.omega_engine.operations.use_cases.cicd.code_scoring_evaluator import (
    evaluate_gate4_tests,
)

_LINE = (
    "Mutation Accounting: killed=1, survived=0, "
    "demonstrably_equivalent=0, invalid=1000, inconclusive=0, unrun=0"
)


def test_n11_mutation_accounting_line_is_not_grade_a(tmp_path: Path) -> None:
    """killed=1, survived=0, invalid=1000, and Error, with no harness table."""
    subject = tmp_path / "n11_subject.py"
    subject.write_text(
        "\n".join(
            [
                "#[cfg(test)]",
                "mod tests {",
                '    fn rejects() { let _msg = "Error"; }',
                "}",
                _LINE,
                "",
            ]
        ),
        encoding="utf-8",
    )

    score, mutation = evaluate_gate4_tests(subject, "Python")

    assert score.grade not in {"A", "A+"}
    assert mutation is not None
    killed = mutation["killed"]
    survived = mutation["survived"]
    invalid = mutation["invalid"]
    inconclusive = mutation["inconclusive"]
    unrun = mutation["unrun"]
    assert (killed, survived, invalid) == (1, 0, 1000)
    without_invalid = killed + survived + inconclusive + unrun
    with_invalid = without_invalid + invalid
    assert mutation["conservative_ratio"] == round(killed / with_invalid, 4)
    assert mutation["conservative_ratio"] < round(killed / without_invalid, 4)
    assert mutation["conservative_ratio"] < 0.95
