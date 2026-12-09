"""Tests for 52-Point Republication Gate."""

from fractions import Fraction

from anomalon.omega_engine.research_papers.domain.coda.dual_witness import DualWitnessCertificate
from anomalon.omega_engine.research_papers.domain.coda.halt_guards import SevenHaltGuards
from anomalon.omega_engine.research_papers.domain.ddc.alphabet import DDCRune
from anomalon.omega_engine.research_papers.domain.ddc.trace import DDCTrace, StepReceipt, TransitionStep
from anomalon.omega_engine.research_papers.domain.models.claim_ledger import (
    ClaimLedger,
    ClaimRecord,
    ClaimStatus,
)
from anomalon.omega_engine.research_papers.domain.models.paper_spec import (
    EADCAddress,
    MonographEnvelope,
    PaperSpecification,
    Section,
)
from anomalon.omega_engine.research_papers.use_cases.verification_52_gate import Verification52Gate


def test_52_point_gate_full_pass() -> None:
    sec = Section(id="s1", title="Introduction", level=2, content="Clean bounded monograph.")
    env = MonographEnvelope(
        title="Exact Rational Verification of Discrete Obstructions",
        abstract="A rigorous mathematical monograph evaluating discrete obstruction descent on finite complexes under declared assumptions.",
        sections=(sec,),
        keywords=("CODA", "DDC"),
        authority_effect="None",
    )
    spec = PaperSpecification(
        paper_id="PAPER_001",
        title="Exact Rational Verification of Discrete Obstructions",
        eadc_address=EADCAddress.parse("EA:005.coda.001"),
        authors=("Author Alice", "Author Bob"),
        abstract=env.abstract,
        monograph=env,
    )

    claim = ClaimRecord(
        claim_id="CLAIM_EADC_001",
        statement="Duality gap is zero on the declared finite simplicial complex.",
        status=ClaimStatus.EXACT_SOLVER,
    )
    ledger = ClaimLedger(paper_id="PAPER_001", claims=(claim,))

    step_receipt = StepReceipt(
        step_index=0,
        rune=DDCRune.T,
        input_digest="hash_in",
        output_digest="hash_out",
        carrier_id="carrier_0",
        witness_digest="witness_w",
        authority_effect="None",
    )
    step = TransitionStep(
        index=0,
        rune=DDCRune.T,
        pre_phi1=Fraction(0, 1),
        pre_gamma2=Fraction(0, 1),
        post_phi1=Fraction(0, 1),
        post_gamma2=Fraction(0, 1),
        receipt=step_receipt,
    )
    trace = DDCTrace(steps=(step,))

    dw = DualWitnessCertificate(
        primal_potential=(Fraction(1, 1),),
        dual_flow=(Fraction(1, 1),),
        primal_cost=Fraction(1, 1),
        dual_value=Fraction(1, 1),
        duality_gap=Fraction(0, 1),
        is_optimal=True,
        authority_effect="None",
    )

    hg = SevenHaltGuards.evaluate(
        carrier_id="carrier_0",
        evidence_cochain_size=1,
        has_dual_witness=True,
        loss_ledger_audited=True,
        has_licensed_lift=True,
        remaining_budget=Fraction(10, 1),
        proposer_id="agent_proposer",
        authorizer_id="agent_authorizer",
    )

    report = Verification52Gate.evaluate(
        paper=spec,
        claim_ledger=ledger,
        ddc_trace=trace,
        dual_witness=dw,
        halt_guards=hg,
        markdown_content="---\ntitle: \"Test\"\n---\n# Test\n\nClean text.",
    )

    assert report.total_passed_count == 52
    assert report.static_passed_count == 27
    assert report.dynamic_passed_count == 25
    assert report.passed


def test_52_point_gate_rejects_fenced_bom_and_descent_violations() -> None:
    spec = PaperSpecification(
        paper_id="PAPER_002",
        title="Bounded Test Paper",
        eadc_address=EADCAddress.parse("EA:005.coda.002"),
        authors=("Author Alice",),
        abstract="A bounded mathematical monograph evaluating discrete obstruction descent on finite complexes.",
        metadata_fields={
            "files": ("src/__pycache__/bad.pyc",),
            "sha256sums_generated": False,
        },
    )
    bad_step = TransitionStep(
        index=0,
        rune=DDCRune.M,
        pre_phi1=Fraction(0, 1),
        pre_gamma2=Fraction(0, 1),
        post_phi1=Fraction(2, 1),
        post_gamma2=Fraction(1, 1),
    )
    bad_trace = DDCTrace(steps=(bad_step,))
    report = Verification52Gate.evaluate(
        paper=spec,
        claim_ledger=None,
        ddc_trace=bad_trace,
        dual_witness=None,
        halt_guards=None,
        markdown_content="\ufeff# Root 1\n# Root 2\n```python\nunclosed_fence()\n",
    )
    by_name = {it.name: it.passed for it in report.items}
    assert by_name["NoProhibitedFiles"] is False
    assert by_name["HeadingHierarchy"] is False
    assert by_name["CodeBlocksFenced"] is False
    assert by_name["NoUTF8BOM"] is False
    assert by_name["AntiCheatLawsPassed"] is False
    assert by_name["StrictDescentMonotonic"] is False
    assert by_name["SHA256SUMSGenerated"] is False
    assert by_name["DepositEnvelopePurity"] is False
    assert not report.passed

