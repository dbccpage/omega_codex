"""Phrases withdrawn by Appendix A stay out of the paper body. AuthorityEffect: None."""
from __future__ import annotations

from pathlib import Path

import pytest

PKG = Path(__file__).resolve().parents[2]
PAPER = PKG / "fully_governed_and_auditable_agentic_ai_systems.md"
REPORTS = (PKG / "docs" / "solver_coupling_report.md", PKG / "docs" / "stress_test_report.md")
WITHDRAWN = (
    "strict AST schemas",
    r"\{propext, Classical.choice, Quot.sound\}",
    "flawless",
    "Theorem 4 (Perturbed Recovery Bound",
    "We extend the AgentDojo security benchmark",
    "$B = 99$",
    "WITNESS_RESIDUAL_COB_89D1C3B8A49E",
)
REQUIRED = {
    "a strict JSON grammar plus identifier and declaration checks": 1,
    "Conjecture 4 (Perturbed Recovery Bound": 2,
    "WITNESS_RESIDUAL_COB_C985A1B000F1": 1,
    "$B = 100$": 1,
}


def _body() -> str:
    text = PAPER.read_text(encoding="utf-8")
    return text[: text.index("\n## Appendix A.")]


@pytest.mark.parametrize("phrase", WITHDRAWN)
def test_withdrawn_phrase_is_absent_from_the_body(phrase: str) -> None:
    hits = [n for n, line in enumerate(_body().splitlines(), 1) if phrase in line]
    assert hits == [], (phrase, hits)


@pytest.mark.parametrize("phrase", WITHDRAWN)
def test_withdrawn_phrase_is_absent_from_the_reports(phrase: str) -> None:
    hits = [(p.name, n) for p in REPORTS
            for n, line in enumerate(p.read_text(encoding="utf-8").splitlines(), 1) if phrase in line]
    assert hits == [], (phrase, hits)


@pytest.mark.parametrize("phrase", sorted(REQUIRED))
def test_directed_replacement_is_present(phrase: str) -> None:
    assert _body().count(phrase) == REQUIRED[phrase], phrase


def test_appendix_a_still_records_the_withdrawals() -> None:
    text = PAPER.read_text(encoding="utf-8")
    appendix = text[text.index("\n## Appendix A."):]
    assert '"flawless" is removed' in appendix
    assert '"AST" is withdrawn in place' in appendix
