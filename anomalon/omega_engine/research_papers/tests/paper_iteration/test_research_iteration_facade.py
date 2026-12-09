"""Facade tests for OmegaResearchIterationPipeline (Step 1)."""

from __future__ import annotations

import json
from pathlib import Path

import pytest

try:
    from omega_contract_core.kinds import AuthorityEffect
    from omega_pipelines import OmegaEnginePipeline, omega_engine_research_paper_iterator
    from omega_pipelines.research_cli import main as research_cli_main
    from omega_pipelines.research_iteration import (
        AgentIdentity,
        AgentRole,
        IterationState,
        IterationTargetKind,
        OmegaResearchIterationPipeline,
        OutcomeKind,
        ProposalEnvelope,
        discover_markdown_papers,
        plan_program,
    )
    from omega_symbol_game import ClaimKind, ResearchClaim, ResearchMode, ResearchProposal
except ImportError:
    pytestmark = pytest.mark.skip(reason="Legacy omega_pipelines or omega_symbol_game not present")

from anomalon.omega_engine.research_papers.domain.models.paper_iteration.evaluation import (
    ResearchGate,
    ResearchTerminal,
)
from anomalon.omega_engine.research_papers.use_cases.paper_iteration.engine import external_gate_receipt

EXACT_TRIANGLE = {
    "dimensions": (3, 3, 1),
    "d0": ((-1, 1, 0), (0, -1, 1), (-1, 0, 1)),
    "d1": ((1, 1, -1),),
    "beta": (1, 2, 3),
}

REPO_ROOT = Path(__file__).resolve().parents[3]
RESEARCH_PROGRAMS_DIR = (
    REPO_ROOT / "omega_engine_py" / "omega_higher_category_theory" / "tests" / "fixtures" / "009_gtoc_ground_up_iteration"
)


def _paper(tmp_path: Path) -> Path:
    path = tmp_path / "paper.md"
    path.write_text("# Paper\n\nA declared starting claim.\n", encoding="utf-8")
    return path


def _proposal(seed, proposal_id: str = "P-1"):
    return ResearchProposal(
        proposal_id=proposal_id,
        seed_sha256=seed.packet_sha256,
        model_id=seed.proposer_id,
        target_path="paper.md",
        summary="Test exact repair",
        proposed_change="Add the exact finite-cochain witness and its scope fence.",
        claims=(
            ResearchClaim(
                claim_id="C-1",
                text="The supplied beta is exact in the declared rational complex.",
                kind=ClaimKind.CONDITIONAL,
                hypotheses=("The displayed d0 and d1 matrices define the carrier.",),
                evidence_refs=("paper.md#declared-complex",),
                falsifier="Exact rational elimination finds no primitive witness.",
            ),
        ),
        cochain_problem=EXACT_TRIANGLE,
        declared_cochain_verdict="exact_repair",
    )


def _adversarial(evaluator_id: str):
    return external_gate_receipt(
        ResearchGate.ADVERSARIAL,
        evaluator_id,
        "counterexample search completed against the declared finite carrier",
    )


def test_valid_proposal_envelope_is_evaluated_and_ledgered(tmp_path: Path) -> None:
    pipeline = OmegaResearchIterationPipeline()
    seed = pipeline.research.start(
        _paper(tmp_path),
        "Find one falsifiable improvement",
        "codex-proposer",
        mode=ResearchMode.STRICT,
    )
    evaluator = AgentIdentity(
        provider_id="anthropic",
        model_id="claude-adversary",
        agent_id="claude-adversary",
        role=AgentRole.ADVERSARY,
    )
    envelope = ProposalEnvelope(
        seed=seed,
        proposal=_proposal(seed),
        evaluator=evaluator,
        external_receipts=(_adversarial("claude-adversary"),),
    )
    outcome = pipeline.run_proposal(envelope)
    assert outcome.kind is OutcomeKind.PROPOSAL
    assert outcome.state is IterationState.READY_FOR_HUMAN_REVIEW
    assert outcome.proposal is not None
    assert outcome.proposal.terminal is ResearchTerminal.READY_FOR_HUMAN_REVIEW
    assert outcome.proposal.ledger_entry_sha256 is not None
    assert outcome.proposal.authority_effect is AuthorityEffect.None_
    assert pipeline.ledger.head_sha256 == outcome.proposal.ledger_entry_sha256


def test_seed_mismatched_proposal_refused(tmp_path: Path) -> None:
    pipeline = OmegaResearchIterationPipeline()
    seed = pipeline.research.start(
        _paper(tmp_path),
        "objective",
        "codex-proposer",
        mode=ResearchMode.FAST,
    )
    with pytest.raises(ValueError, match="seed_sha256"):
        ProposalEnvelope(
            seed=seed,
            proposal=ResearchProposal(
                proposal_id="P-orphan",
                seed_sha256="0" * 64,
                model_id="m",
                target_path="paper.md",
                summary="summary",
                proposed_change="change",
                claims=(
                    ResearchClaim(
                        claim_id="C-1",
                        text="claim",
                        kind=ClaimKind.DEFINITION,
                    ),
                ),
            ),
            evaluator=AgentIdentity(
                provider_id="p",
                model_id="m",
                agent_id="e",
                role=AgentRole.EVALUATOR,
            ),
        )


def test_orphan_proposal_bundle_cli_refused(tmp_path: Path) -> None:
    orphan = tmp_path / "orphan.json"
    orphan.write_text(
        json.dumps({"proposal": {"proposal_id": "P-1", "summary": "x"}}),
        encoding="utf-8",
    )
    code = research_cli_main(["iterate", "--proposal-bundle", str(orphan)])
    assert code == 2


def test_single_paper_alignment_does_not_mutate_source(tmp_path: Path) -> None:
    paper = RESEARCH_PROGRAMS_DIR / "001_gtoc_time.md"
    before = paper.read_bytes()
    pipeline = OmegaResearchIterationPipeline()
    outcome = pipeline.run_paper(
        paper,
        output_root=tmp_path / "evidence",
        use_full_protocol=False,
    )
    assert paper.read_bytes() == before
    assert outcome.kind is OutcomeKind.PAPER
    assert outcome.paper is not None
    assert len(outcome.paper.source_sha256) == 64
    assert outcome.authority_effect is AuthorityEffect.None_


def test_program_plan_is_deterministic_and_discovers_numbered_papers() -> None:
    plan, spec = plan_program(RESEARCH_PROGRAMS_DIR)
    expected_count = len(discover_markdown_papers(RESEARCH_PROGRAMS_DIR))
    assert plan.kind is IterationTargetKind.PROGRAM
    assert len(plan.jobs) == expected_count
    assert len(spec.paper_paths) == expected_count
    assert plan.jobs[0].job_id == plan_program(RESEARCH_PROGRAMS_DIR)[0].jobs[0].job_id
    # Nested discovery still finds only numbered / non-denied papers at this root.
    discovered = discover_markdown_papers(RESEARCH_PROGRAMS_DIR)
    assert len(discovered) == expected_count


def test_explicit_manifest_does_not_admit_extra_files(tmp_path: Path) -> None:
    root = tmp_path / "prog"
    root.mkdir()
    (root / "001_a.md").write_text("# A\n", encoding="utf-8")
    (root / "002_b.md").write_text("# B\n", encoding="utf-8")
    (root / "README.md").write_text("# readme\n", encoding="utf-8")
    (root / "notes_ledger.md").write_text("# ledger\n", encoding="utf-8")
    manifest = root / "papers.manifest"
    manifest.write_text("001_a.md\n", encoding="utf-8")
    plan, spec = plan_program(root, manifest=manifest)
    assert spec.manifest_supplied is True
    assert spec.paper_paths == ("001_a.md",)
    assert len(plan.jobs) == 1


def test_compatibility_shim_still_runs_program(tmp_path: Path) -> None:
    expected_count = len(discover_markdown_papers(RESEARCH_PROGRAMS_DIR))
    report = omega_engine_research_paper_iterator(
        target_path=RESEARCH_PROGRAMS_DIR,
        max_steps_per_paper=3,
        evidence_output_dir=tmp_path / "evidence",
    )
    assert report.total_papers == expected_count
    assert len(report.corpus_sha256) == 64


def test_omega_engine_entry_uses_real_iterator_kwargs(tmp_path: Path) -> None:
    expected_count = len(discover_markdown_papers(RESEARCH_PROGRAMS_DIR))
    barn = OmegaEnginePipeline()
    paper = RESEARCH_PROGRAMS_DIR / "000_gtoc_ground_state.md"
    report = barn.run_paper_iterator(
        paper_path=paper,
        mode=__import__("omega_pipelines", fromlist=["SweepMode"]).SweepMode.ALIGNMENT_GATES,
        max_iterations=2,
        evidence_output_dir=tmp_path / "ev",
    )
    assert report.total_papers == 1
    program_report = barn.run_program_sweep(
        program_dir=RESEARCH_PROGRAMS_DIR,
        evidence_dir=tmp_path / "prog_ev",
    )
    assert program_report.total_papers == expected_count


def test_cli_mutually_exclusive_inputs() -> None:
    with pytest.raises(SystemExit):
        research_cli_main(
            [
                "iterate",
                "--paper",
                "a.md",
                "--program",
                "b",
            ]
        )


def test_facade_program_run_alignment(tmp_path: Path) -> None:
    root = tmp_path / "mini"
    root.mkdir()
    (root / "001_one.md").write_text("# One\nclaim\n", encoding="utf-8")
    (root / "002_two.md").write_text("# Two\nclaim\n", encoding="utf-8")
    pipeline = OmegaResearchIterationPipeline()
    outcome = pipeline.run_program(root, output_root=tmp_path / "out", use_full_protocol=False)
    assert outcome.kind is OutcomeKind.PROGRAM
    assert outcome.program is not None
    assert outcome.program.total_jobs == 2
    assert len(outcome.program.paper_outcomes) == 2
    # Deterministic job order matches plan order.
    plan, _ = plan_program(root)
    assert [o.job_id for o in outcome.program.paper_outcomes] == [j.job_id for j in plan.jobs]
