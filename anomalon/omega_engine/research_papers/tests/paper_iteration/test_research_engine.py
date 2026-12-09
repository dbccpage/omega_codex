"""Focused tests for the integrated Python research engine."""

from __future__ import annotations

from pathlib import Path

import pytest

try:
    from omega_contract_core.kinds import AuthorityEffect
    from omega_pipelines.research_pipeline import OmegaResearchPipeline
    from omega_symbol_game import ClaimKind, ResearchClaim, ResearchMode, ResearchProposal

    from anomalon.omega_engine.research_papers.domain.models.paper_iteration.evaluation import (
        ResearchGate,
        ResearchTerminal,
    )
    from anomalon.omega_engine.research_papers.use_cases.paper_iteration.engine import external_gate_receipt
except ImportError:
    pytestmark = pytest.mark.skip(reason="Legacy standalone omega_pipelines or omega_symbol_game not present")


EXACT_TRIANGLE = {
    "dimensions": (3, 3, 1),
    "d0": ((-1, 1, 0), (0, -1, 1), (-1, 0, 1)),
    "d1": ((1, 1, -1),),
    "beta": (1, 2, 3),
}


def _paper(tmp_path: Path) -> Path:
    path = tmp_path / "paper.md"
    path.write_text("# Paper\n\nA declared starting claim.\n", encoding="utf-8")
    return path


def _proposal(seed, proposal_id: str = "P-1", summary: str = "Test exact repair"):
    return ResearchProposal(
        proposal_id=proposal_id,
        seed_sha256=seed.packet_sha256,
        model_id=seed.proposer_id,
        target_path="paper.md",
        summary=summary,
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


def test_strict_mode_lands_at_human_review_not_authority(tmp_path: Path) -> None:
    engine = OmegaResearchPipeline()
    seed = engine.start(
        _paper(tmp_path),
        "Find one falsifiable improvement",
        "codex-proposer",
        mode=ResearchMode.STRICT,
    )
    evaluation, entry = engine.ingest(
        seed,
        _proposal(seed),
        "claude-adversary",
        (_adversarial("claude-adversary"),),
    )

    assert evaluation.terminal is ResearchTerminal.READY_FOR_HUMAN_REVIEW
    assert evaluation.authority_effect is AuthorityEffect.None_
    assert entry.authority_effect is AuthorityEffect.None_
    assert not hasattr(engine, "authorize")


def test_fast_mode_allows_one_model_but_stays_exploratory(tmp_path: Path) -> None:
    engine = OmegaResearchPipeline()
    seed = engine.start(_paper(tmp_path), "Explore", "codex", mode=ResearchMode.FAST)
    evaluation = engine.evaluate(seed, _proposal(seed), "codex", (_adversarial("codex"),))

    assert evaluation.terminal is ResearchTerminal.EXPLORATORY_CANDIDATE


def test_missing_adversary_becomes_an_obligation(tmp_path: Path) -> None:
    engine = OmegaResearchPipeline()
    seed = engine.start(_paper(tmp_path), "Explore", "codex", mode=ResearchMode.FAST)
    evaluation = engine.evaluate(seed, _proposal(seed), "codex")

    assert evaluation.terminal is ResearchTerminal.ORACLE_NEEDED
    assert "ADVERSARIAL_REVIEW_REQUIRED" in evaluation.focus_codes


def test_strict_mode_refuses_same_proposer_and_evaluator(tmp_path: Path) -> None:
    engine = OmegaResearchPipeline()
    seed = engine.start(
        _paper(tmp_path), "Explore", "codex", mode=ResearchMode.STRICT
    )

    with pytest.raises(ValueError, match="independent proposer"):
        engine.evaluate(seed, _proposal(seed), "codex", (_adversarial("codex"),))


def test_frozen_corpus_mutation_refuses_replay(tmp_path: Path) -> None:
    paper = _paper(tmp_path)
    engine = OmegaResearchPipeline()
    seed = engine.start(paper, "Explore", "codex", mode=ResearchMode.FAST)
    proposal = _proposal(seed)
    paper.write_text("# Mutated after freeze\n", encoding="utf-8")

    evaluation = engine.evaluate(seed, proposal, "codex", (_adversarial("codex"),))

    assert evaluation.terminal is ResearchTerminal.REFUSED


def test_ledger_is_idempotent_and_refuses_id_rebinding(tmp_path: Path) -> None:
    engine = OmegaResearchPipeline()
    seed = engine.start(_paper(tmp_path), "Explore", "codex", mode=ResearchMode.FAST)
    proposal = _proposal(seed)
    receipts = (_adversarial("codex"),)
    first_eval, first_entry = engine.ingest(seed, proposal, "codex", receipts)
    _, repeated_entry = engine.ingest(seed, proposal, "codex", receipts)

    assert first_entry is repeated_entry
    assert engine.ledger.canonical_jsonl().count(b"\n") == 1

    rebound = _proposal(seed, proposal_id="P-1", summary="Different proposal body")
    with pytest.raises(ValueError, match="rebinding"):
        engine.ingest(seed, rebound, "codex", receipts)

    next_seed = engine.next_round(seed, first_eval, "antigravity")
    assert next_seed.round_index == 2
    assert next_seed.corpus is seed.corpus
    assert next_seed.focus_codes == first_eval.focus_codes
    assert next_seed.parent_ledger_sha256 == first_entry.entry_sha256


def test_model_authority_language_is_refused(tmp_path: Path) -> None:
    engine = OmegaResearchPipeline()
    seed = engine.start(_paper(tmp_path), "Explore", "codex", mode=ResearchMode.FAST)
    proposal = _proposal(seed, summary="This mints authority for the result")
    evaluation = engine.evaluate(seed, proposal, "codex", (_adversarial("codex"),))

    assert evaluation.terminal is ResearchTerminal.REFUSED
