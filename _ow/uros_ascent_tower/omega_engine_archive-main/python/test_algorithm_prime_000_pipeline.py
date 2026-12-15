"""
Pytest test suite for Algorithm Prime 000 Universal Pipeline (Optional ODP & Distinct Enums)
"""

from omega_pipelines.algorithm_prime_000_pipeline import (
    AlgorithmPrime000Pipeline,
    PromptDomainAdapter,
    BusinessPlanDomainAdapter,
    CodeRewriteDomainAdapter,
    PaperProofDomainAdapter,
    RoutingTerminal,
    DiagnosticClass,
)


def test_prompt_domain_adapter_exact_and_repair():
    adapter = PromptDomainAdapter()
    pipeline = AlgorithmPrime000Pipeline(adapter)

    # 1. Exact pass prompt
    receipt1 = pipeline.execute(
        "This is a finite claim supported by evidence.", "PROMPT_V1"
    )
    assert receipt1.terminal_status == RoutingTerminal.CheckPassed
    assert receipt1.diagnostic_class == DiagnosticClass.ExactClass
    assert receipt1.phi1_norm == 0.0
    assert receipt1.authority_effect == "None"

    # 2. Defect prompt requiring repair
    receipt2 = pipeline.execute(
        "This obviously proves universal intelligence flawlessly.", "PROMPT_V1"
    )
    assert receipt2.terminal_status == RoutingTerminal.Repair
    assert receipt2.diagnostic_class == DiagnosticClass.ClosedResidual
    assert receipt2.phi1_norm > 0.0
    assert receipt2.authority_effect == "None"


def test_business_plan_domain_adapter_cashflow_check():
    adapter = BusinessPlanDomainAdapter()
    pipeline = AlgorithmPrime000Pipeline(adapter)

    # 1. Sound business plan
    receipt1 = pipeline.execute(
        "Standard financial plan with balanced cashflow.", "BIZ_V1"
    )
    assert receipt1.terminal_status == RoutingTerminal.CheckPassed
    assert receipt1.diagnostic_class == DiagnosticClass.ExactClass

    # 2. Overclaimed 100x business plan requiring repair
    receipt2 = pipeline.execute(
        "Guaranteed return with 100x growth in 1 month.", "BIZ_V1"
    )
    assert receipt2.terminal_status == RoutingTerminal.Repair
    assert receipt2.diagnostic_class == DiagnosticClass.ClosedResidual
    assert receipt2.phi1_norm == 5.0


def test_code_rewrite_domain_adapter_shape_checked_and_refusal():
    adapter = CodeRewriteDomainAdapter()
    pipeline = AlgorithmPrime000Pipeline(adapter)

    # 1. Valid code rewrite -> ShapeChecked (no ODP required)
    receipt1 = pipeline.execute("def add(a, b):\n    return a + b", "CODE_V1")
    assert receipt1.terminal_status == RoutingTerminal.ShapeChecked
    assert receipt1.diagnostic_class == DiagnosticClass.NotComputed

    # 2. Code with todo! -> Refusal via ODP ActiveClosureFailure
    receipt2 = pipeline.execute("fn process() {\n    todo!();\n}", "CODE_V1")
    assert receipt2.terminal_status == RoutingTerminal.Refusal
    assert receipt2.diagnostic_class == DiagnosticClass.ActiveClosureFailure


def test_paper_proof_domain_adapter_sorry_check():
    adapter = PaperProofDomainAdapter()
    pipeline = AlgorithmPrime000Pipeline(adapter)

    # 1. Fully proved paper -> ShapeChecked
    receipt1 = pipeline.execute("theorem ground_state : True := by trivial", "PAPER_V1")
    assert receipt1.terminal_status == RoutingTerminal.ShapeChecked
    assert receipt1.diagnostic_class == DiagnosticClass.NotComputed

    # 2. Paper with unproved sorry triggering refusal
    receipt2 = pipeline.execute(
        "theorem grand_unification : True := by sorry", "PAPER_V1"
    )
    assert receipt2.terminal_status == RoutingTerminal.Refusal
    assert receipt2.diagnostic_class == DiagnosticClass.ActiveClosureFailure
