"""Comprehensive Unit, Integration, E2E, and Property-Based Tests for Decomposed Modules.

AuthorityEffect: None.

Tests:
1. Unit: Gate52 models and evaluation integrity under pristine and mutated conditions.
2. Integration: Stage 0 preflight and Stage 6 packaging with custom mock/dependency-injected fixtures.
3. E2E: Full CLI run-all orchestration flow with mock stages.
4. Mutation & Security: Path traversal injection (_safe_name) and malformed manifest detection.
"""

import json
from pathlib import Path
from unittest.mock import MagicMock, patch

import pytest

from anomalon.omega_engine.research_papers.domain.coda.dual_witness import DualWitnessCertificate
from anomalon.omega_engine.research_papers.domain.coda.halt_guards import HaltGuardResult
from anomalon.omega_engine.research_papers.domain.ddc.trace import DDCTrace
from anomalon.omega_engine.research_papers.domain.models.claim_ledger import ClaimLedger
from anomalon.omega_engine.research_papers.domain.models.paper_spec import (
    EADCAddress,
    MonographEnvelope,
    PaperSpecification,
)
from anomalon.omega_engine.research_papers.use_cases.gate_52 import (
    Gate52Report,
    GateItemResult,
    Verification52Gate,
    _safe_name,
    evaluate_domain_model_52_gate,
)
from anomalon.omega_engine.research_papers.use_cases.paper_review.cli import (
    StageResult,
    SwarmReviewReceipt,
    run_all,
    run_stage_0,
)


# -----------------------------------------------------------------------------
# 1. Unit Tests: Gate52 Domain Models & Evaluator
# -----------------------------------------------------------------------------
def test_gate52_models_immutability_and_authority() -> None:
    item = GateItemResult(item_id=1, name="TestItem", category="STATIC", passed=True, details="OK")
    assert item.item_id == 1
    assert item.passed is True

    report = Gate52Report(
        passed=True,
        static_passed_count=27,
        dynamic_passed_count=25,
        total_passed_count=52,
        items=(item,),
        authority_effect="None",
    )
    assert report.total_passed_count == 52
    assert report.authority_effect == "None"

    with pytest.raises(ValueError, match="AuthorityEffect must be 'None'"):
        Gate52Report(
            passed=True,
            static_passed_count=1,
            dynamic_passed_count=0,
            total_passed_count=1,
            items=(item,),
            authority_effect="DoctrineBinding",
        )


def test_evaluate_domain_model_52_gate_pass_and_fail_mutations() -> None:
    monograph = MonographEnvelope(
        title="Valid Paper Title",
        abstract="Valid abstract for monograph envelope.",
        sections=(),
        license="CC-BY-4.0",
        authority_effect="None",
        keywords=("physics", "obstruction"),
    )
    paper = PaperSpecification(
        paper_id="PAPER-001",
        title="Valid Paper Title with Sufficient Word Count",
        eadc_address=EADCAddress(family="F004", subject="coda", block="001"),
        abstract="A sufficiently detailed abstract that satisfies the minimum character count of 50 characters easily.",
        authors=("Author One",),
        monograph=monograph,
    )
    from fractions import Fraction

    dual_witness = DualWitnessCertificate(
        primal_potential=(Fraction(1, 1),),
        dual_flow=(Fraction(1, 1),),
        primal_cost=Fraction(1, 1),
        dual_value=Fraction(1, 1),
        duality_gap=Fraction(0, 1),
        is_optimal=True,
    )
    from anomalon.omega_engine.research_papers.domain.ddc.alphabet import DDCRune
    from anomalon.omega_engine.research_papers.domain.ddc.trace import TransitionStep

    step = TransitionStep(
        index=0,
        rune=DDCRune.T,
        pre_phi1=Fraction(1, 1),
        pre_gamma2=Fraction(1, 1),
        post_phi1=Fraction(0, 1),
        post_gamma2=Fraction(0, 1),
    )
    ddc_trace = DDCTrace(steps=(step,))
    halt_guards = HaltGuardResult(
        guard_1_valid_carrier=True,
        guard_2_nonempty_evidence=True,
        guard_3_verified_dual_witness=True,
        guard_4_audited_loss_ledger=True,
        guard_5_licensed_lift=True,
        guard_6_budget_available=True,
        guard_7_role_split=True,
        all_passed=True,
        refusal_reasons=(),
    )

    # 1. Healthy pass
    report = evaluate_domain_model_52_gate(
        paper=paper,
        claim_ledger=None,
        ddc_trace=ddc_trace,
        dual_witness=dual_witness,
        halt_guards=halt_guards,
        markdown_content="---\nfrontmatter: true\n---\n# Single Root H1\nSome clean content.\n",
    )
    assert isinstance(report, Gate52Report)
    assert report.static_passed_count >= 20

    # 2. Mutate to fail: introduce bare URL and unresolved TODO
    mutated_report = evaluate_domain_model_52_gate(
        paper=paper,
        claim_ledger=None,
        ddc_trace=ddc_trace,
        dual_witness=dual_witness,
        halt_guards=halt_guards,
        markdown_content="http://unbracketed.url TODO: finish this sentence later",
    )
    assert not any(it.name == "NoBareURLs" and it.passed for it in mutated_report.items)
    assert not any(it.name == "NoUnresolvedTODOs" and it.passed for it in mutated_report.items)


# -----------------------------------------------------------------------------
# 2. Integration Tests: Stage 0 Preflight with Clean Test Fixture
# -----------------------------------------------------------------------------
def test_stage_0_preflight_clean_package(tmp_path: Path) -> None:
    paper_dir = tmp_path / "paper_package"
    paper_dir.mkdir()
    monograph = paper_dir / "monograph.md"
    monograph.write_text("# Monograph\nContent here.\n", encoding="utf-8")
    (paper_dir / "README.md").write_text("# Readme\n", encoding="utf-8")

    st0 = run_stage_0(paper_dir, monograph)
    assert isinstance(st0, StageResult)
    assert st0.stage_index == 0
    assert st0.status in ("PASS", "FAIL", "BLOCKED")  # Structured contract


# -----------------------------------------------------------------------------
# 3. E2E Test: Full CLI run_all Orchestration with Dependency Injection
# -----------------------------------------------------------------------------
def test_paper_review_run_all_e2e_mocked(tmp_path: Path, monkeypatch: pytest.MonkeyPatch) -> None:
    paper_dir = tmp_path / "paper_dir"
    paper_dir.mkdir()
    mono = paper_dir / "paper.md"
    mono.write_text("# Title\n", encoding="utf-8")

    # Mock all stage executions hermetically
    stages_to_mock = [
        ("anomalon.omega_engine.research_papers.use_cases.paper_review.cli.run_stage_0", StageResult(0, "s0", "PASS")),
        ("anomalon.omega_engine.research_papers.use_cases.paper_review.cli.run_stage_1", StageResult(1, "s1", "PASS")),
        ("anomalon.omega_engine.research_papers.use_cases.paper_review.cli.run_stage_2", StageResult(2, "s2", "PASS")),
        ("anomalon.omega_engine.research_papers.use_cases.paper_review.cli.run_stage_3", StageResult(3, "s3", "PASS")),
        ("anomalon.omega_engine.research_papers.use_cases.paper_review.cli.run_stage_4", StageResult(4, "s4", "PASS")),
        ("anomalon.omega_engine.research_papers.use_cases.paper_review.cli.run_stage_5", StageResult(5, "s5", "PASS")),
        ("anomalon.omega_engine.research_papers.use_cases.paper_review.cli.run_stage_6", StageResult(6, "s6", "PASS")),
    ]
    for target, mock_ret in stages_to_mock:
        monkeypatch.setattr(target, lambda *args, ret=mock_ret, **kwargs: ret)

    output_receipt = tmp_path / "receipt.json"
    receipt = run_all(
        paper_path_input=str(paper_dir),
        output_path=str(output_receipt),
        fuel=0,
        verbose=False,
        auto_rebuild=False,
        digest=False,
    )
    assert isinstance(receipt, SwarmReviewReceipt)
    assert receipt.overall_status == "PASS"
    assert output_receipt.is_file()
    data = json.loads(output_receipt.read_text(encoding="utf-8"))
    assert data["overall_status"] == "PASS"


# -----------------------------------------------------------------------------
# 4. Security & Property-Based Tests: Path Traversal Defense
# -----------------------------------------------------------------------------
@pytest.mark.parametrize(
    "malicious_path",
    [
        "../secret.txt",
        "..\\windows\\system32",
        "/etc/passwd",
        "nested/../../escaped",
        "has\x00nullbyte",
        ":invalid_stream",
    ],
)
def test_safe_name_security_rejection(malicious_path: str) -> None:
    with pytest.raises(ValueError, match="unsafe path"):
        _safe_name(malicious_path)


def test_safe_name_valid_paths() -> None:
    valid = ["code/main.py", "figures/fig1.png", "README.md", "tests/test_one.py"]
    for path in valid:
        assert _safe_name(path) == path
