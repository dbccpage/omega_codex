"""Tests for PaperGateEngine suite orchestration and receipts."""

from pathlib import Path
from anomalon.omega_engine.research_papers.domain.rules.base_rule import (
    BasePaperRule,
    PaperContext,
    RuleCategory,
    RuleFinding,
    RuleResult,
    RuleSeverity,
)
from anomalon.omega_engine.research_papers.use_cases.paper_gate_engine import PaperGateEngine


class MockPassRule(BasePaperRule):
    @property
    def rule_id(self) -> str:
        return "R_MOCK_PASS"

    @property
    def name(self) -> str:
        return "Mock Pass"

    @property
    def category(self) -> RuleCategory:
        return RuleCategory.PACKAGING

    @property
    def severity(self) -> RuleSeverity:
        return RuleSeverity.BLOCKER

    @property
    def description(self) -> str:
        return "Always passes."

    def evaluate(self, ctx: PaperContext) -> RuleResult:
        return self.pass_result()


class MockFailBlockerRule(BasePaperRule):
    @property
    def rule_id(self) -> str:
        return "R_MOCK_FAIL_BLOCKER"

    @property
    def name(self) -> str:
        return "Mock Fail Blocker"

    @property
    def category(self) -> RuleCategory:
        return RuleCategory.LATEX_PDF

    @property
    def severity(self) -> RuleSeverity:
        return RuleSeverity.BLOCKER

    @property
    def description(self) -> str:
        return "Always fails with blocker."

    def evaluate(self, ctx: PaperContext) -> RuleResult:
        return self.fail_result([
            RuleFinding(
                rule_id=self.rule_id,
                severity=self.severity,
                message="Critical blocker failure",
                remediation="Fix blocker",
            )
        ])


def test_gate_engine_pass_and_fail_receipts() -> None:
    ctx = PaperContext.from_dict({"README.md": "# Test\n"})

    # All passing suite
    engine_pass = PaperGateEngine(rules=[MockPassRule()])
    receipt_pass = engine_pass.evaluate(ctx)
    assert receipt_pass.overall_status == "PASS"
    assert receipt_pass.passed_rules_count == 1
    assert receipt_pass.failed_rules_count == 0
    assert receipt_pass.blocker_count == 0
    assert "Overall Status:** **PASS**" in receipt_pass.to_markdown()

    # Suite with a blocker failure
    engine_fail = PaperGateEngine(rules=[MockPassRule(), MockFailBlockerRule()])
    receipt_fail = engine_fail.evaluate(ctx)
    assert receipt_fail.overall_status == "FAIL"
    assert receipt_fail.passed_rules_count == 1
    assert receipt_fail.failed_rules_count == 1
    assert receipt_fail.blocker_count == 1
    assert "Overall Status:** **FAIL**" in receipt_fail.to_markdown()
    assert "Critical blocker failure" in receipt_fail.to_markdown()

    # Verify JSON serialization round-trip
    d = receipt_fail.to_dict()
    assert d["overall_status"] == "FAIL"
    assert d["authority_effect"] == "None"
    assert len(d["rule_results"]) == 2
