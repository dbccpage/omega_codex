"""Pipeline ownership for corpus replay, research evaluation, and ledger state."""

from __future__ import annotations

from typing import Iterable

from omega_kernels.sweep.research_ledger import ResearchLedger
from omega_research_engine.engine import OmegaResearchEngine
from omega_research_engine.evaluation import GateReceipt, ResearchEvaluation
from omega_symbol_game.research_packets import ResearchProposal, ResearchSeedPacket

from .corpus import assert_corpus_unchanged, freeze_corpus


class OmegaResearchPipeline:
    def __init__(
        self,
        engine: OmegaResearchEngine | None = None,
        ledger: ResearchLedger | None = None,
    ) -> None:
        self.engine = engine or OmegaResearchEngine()
        self.ledger = ledger or ResearchLedger()

    def start(self, source, *args, **kwargs) -> ResearchSeedPacket:
        return self.engine.start(freeze_corpus(source), *args, **kwargs)

    def render_model_packet(self, packet: ResearchSeedPacket) -> str:
        return self.engine.render_model_packet(packet)

    def evaluate(
        self,
        packet: ResearchSeedPacket,
        proposal: ResearchProposal,
        evaluator_id: str,
        external_receipts: Iterable[GateReceipt] = (),
    ) -> ResearchEvaluation:
        try:
            assert_corpus_unchanged(packet.corpus)
        except RuntimeError as error:
            replay_error: str | None = str(error)
        else:
            replay_error = None
        return self.engine.evaluate(
            packet,
            proposal,
            evaluator_id,
            external_receipts,
            corpus_replay_error=replay_error,
        )

    def ingest(
        self,
        packet: ResearchSeedPacket,
        proposal: ResearchProposal,
        evaluator_id: str,
        external_receipts: Iterable[GateReceipt] = (),
    ):
        evaluation = self.evaluate(packet, proposal, evaluator_id, external_receipts)
        return evaluation, self.ledger.append(packet, proposal, evaluation)

    def next_round(
        self,
        packet: ResearchSeedPacket,
        evaluation: ResearchEvaluation,
        proposer_id: str,
    ) -> ResearchSeedPacket:
        assert_corpus_unchanged(packet.corpus)
        return self.engine.next_round(
            packet,
            evaluation,
            proposer_id,
            parent_ledger_sha256=self.ledger.head_sha256,
        )


__all__ = ["OmegaResearchPipeline"]
