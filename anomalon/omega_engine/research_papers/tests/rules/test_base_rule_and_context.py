"""Tests for PaperContext and BasePaperRule."""

from pathlib import Path
import pytest

from anomalon.omega_engine.research_papers.domain.rules.base_rule import (
    BasePaperRule,
    PaperContext,
    RuleCategory,
    RuleFinding,
    RuleResult,
    RuleSeverity,
    RuleStatus,
)


class DummyRule(BasePaperRule):
    @property
    def rule_id(self) -> str:
        return "R_DUMMY"

    @property
    def name(self) -> str:
        return "Dummy Rule"

    @property
    def category(self) -> RuleCategory:
        return RuleCategory.PACKAGING

    @property
    def severity(self) -> RuleSeverity:
        return RuleSeverity.BLOCKER

    @property
    def description(self) -> str:
        return "Dummy rule for base testing."

    def evaluate(self, ctx: PaperContext) -> RuleResult:
        if ctx.has_file("trigger_fail.txt"):
            return self.fail_result([
                RuleFinding(
                    rule_id=self.rule_id,
                    severity=self.severity,
                    message="Trigger fail present",
                    file_path="trigger_fail.txt",
                )
            ])
        return self.pass_result({"item": "ok"})


def test_paper_context_virtual_files_and_mutations() -> None:
    ctx = PaperContext.from_dict({
        "README.md": "# Title\n\nContent.",
        "code/test_demo.py": "def test_ok(): pass",
    })

    assert ctx.has_file("README.md")
    assert ctx.has_file("code/test_demo.py")
    assert not ctx.has_file("missing.txt")
    assert ctx.read_text("README.md") == "# Title\n\nContent."
    assert len(ctx.list_paths()) == 2

    # Mutation injection
    mutated = ctx.with_mutation("trigger_fail.txt", "injected error")
    assert mutated.has_file("trigger_fail.txt")
    assert not ctx.has_file("trigger_fail.txt")  # Immobility / immutability preserved

    rule = DummyRule()
    res_clean = rule.evaluate(ctx)
    assert res_clean.passed
    assert res_clean.status == RuleStatus.PASS

    res_mut = rule.evaluate(mutated)
    assert not res_mut.passed
    assert res_mut.status == RuleStatus.FAIL
    assert len(res_mut.findings) == 1

    # Recovery
    recovered = mutated.without_file("trigger_fail.txt")
    assert not recovered.has_file("trigger_fail.txt")
    assert rule.evaluate(recovered).passed


def test_rule_authority_effect_enforcement() -> None:
    with pytest.raises(ValueError, match="AuthorityEffect must be 'None'"):
        RuleResult(
            rule_id="R_FAIL",
            name="Fail",
            category=RuleCategory.PACKAGING,
            severity=RuleSeverity.BLOCKER,
            status=RuleStatus.FAIL,
            authority_effect="Promoted",
        )
