"""Prompt genome id and custody read-back on a Woland bout. AuthorityEffect: None."""

from __future__ import annotations

from omega_engine_prompt_civilization.domain.models import CustodyTier
from omega_engine_prompt_civilization.use_cases.custody import (
    PromptCustodyLedgerV1,
    PromptReviewReceiptV1,
    ensure_caller_prompt_genome,
)
from omega_engine_woland.infrastructure.estates.prompt_civ_genealogy import woland_custody_scope
from omega_engine_woland.runtime import build_woland_spine
from omega_engine_woland.tests.spine.test_connection_matrix import _read_lines, _research_woland

OBJECTIVE = "Connection test objective."
_EXTERNAL = "test-external-receipt"


def _genome_id(objective: str) -> str:
    return ensure_caller_prompt_genome(objective.encode(), {"objective": objective}).prompt_id


class _FakeVerifier:
    def verify(self, receipt: PromptReviewReceiptV1) -> bool:
        return receipt.external_receipt == _EXTERNAL


def _admitted_ledger(tmp_path, objective: str, scope: tuple[str, ...]) -> PromptCustodyLedgerV1:
    genome = ensure_caller_prompt_genome(objective.encode(), {"objective": objective})
    ledger = PromptCustodyLedgerV1(tmp_path / "custody.sqlite", _FakeVerifier())
    ledger.submit_candidate(genome, "producer")
    for outcome, decision_id in (
        (CustodyTier.REVIEWED, "review-1"),
        (CustodyTier.ADMITTED, "admit-1"),
    ):
        ledger.apply(
            genome,
            PromptReviewReceiptV1(
                decision_id=decision_id,
                prompt_id=genome.prompt_id,
                actor_id="reviewer",
                outcome=outcome,
                scope=scope,
                external_receipt=_EXTERNAL,
            ),
        )
    return ledger


def test_result_carries_genome_and_lineage_is_keyed_by_it(tmp_path):
    result = _research_woland(repo_root=tmp_path).run_bout(OBJECTIVE, "spine-bout").unwrap()
    assert result.prompt_genome_id == _genome_id(OBJECTIVE)
    (lineage,) = _read_lines(tmp_path / "_ic" / "woland" / "swarm_lineage.jsonl")
    assert lineage["payload"]["parent_run_key"] == f"prompt:{_genome_id(OBJECTIVE)}"


def test_no_ledger_records_custody_unchecked(tmp_path):
    result = _research_woland(repo_root=tmp_path).run_bout(OBJECTIVE, "spine-bout").unwrap()
    assert [r.code for r in result.estate_residuals] == ["CUSTODY_UNCHECKED"]


def test_admitted_prompt_in_scope_records_no_custody_residual(tmp_path):
    ledger = _admitted_ledger(tmp_path, OBJECTIVE, scope=(woland_custody_scope("base"),))
    spine = build_woland_spine(repo_root=tmp_path, prompt_custody=ledger)
    result = _research_woland(spine=spine).run_bout(OBJECTIVE, "spine-bout").unwrap()
    assert result.estate_residuals == ()


def test_wild_prompt_records_not_admitted(tmp_path):
    ledger = PromptCustodyLedgerV1(tmp_path / "custody.sqlite", _FakeVerifier())
    spine = build_woland_spine(repo_root=tmp_path, prompt_custody=ledger)
    result = _research_woland(spine=spine).run_bout(OBJECTIVE, "spine-bout").unwrap()
    assert [r.code for r in result.estate_residuals] == ["CUSTODY_NOT_ADMITTED"]


def test_out_of_scope_prompt_records_scope_refused(tmp_path):
    ledger = _admitted_ledger(tmp_path, OBJECTIVE, scope=("woland.bout:other",))
    spine = build_woland_spine(repo_root=tmp_path, prompt_custody=ledger)
    result = _research_woland(spine=spine).run_bout(OBJECTIVE, "spine-bout").unwrap()
    assert [r.code for r in result.estate_residuals] == ["CUSTODY_SCOPE_REFUSED"]


def test_other_exceptions_are_custody_check_failed(tmp_path):
    class _BoomLedger:
        def genome(self, prompt_id: str):
            raise RuntimeError("boom")

    spine = build_woland_spine(repo_root=tmp_path, prompt_custody=_BoomLedger())
    result = _research_woland(spine=spine).run_bout(OBJECTIVE, "spine-bout").unwrap()
    assert [r.code for r in result.estate_residuals] == ["CUSTODY_CHECK_FAILED"]
    assert "RuntimeError" in result.estate_residuals[0].message
