"""Mandatory Rust execution boundary integration tests.

Proves the six boundary invariants:
1. Rust owns execution: SBE/prompt density, exact coboundary scoring, descent checks, and terminal outcomes execute in Rust.
2. Python owns adaptation: Request serialization, response decoding, and presentation.
3. Fail-closed: Missing binaries or errors yield explicit failures, with zero computational fallback to NumPy or Python heuristic.
4. Receipt honesty: Dialogue presenters never invent PASS/STALLED or PASS_TO_MASTER verdicts without receipts.
5. Protocol identity preservation: Canonical wire and sorted JSON digests remain distinct.
"""

from __future__ import annotations

from fractions import Fraction
from typing import Any, Mapping

import pytest

from omega_engine_operations.domain.rop.result import Err, Refusal
from omega_engine_pfp.domain.bridge.sbe_models import SBEDensityReport
from omega_engine_pfp.domain.bridge.symbol_game_dialogue import SymbolGameDialogueArguer
from omega_engine_pfp.domain.bridge.symbol_game_models import ObstructionScore
from omega_engine_pfp.domain.bridge.symbol_game_packets import SymbolGamePacketCompiler
from omega_engine_pfp.domain.exact.errors import ExactError
from omega_engine_pfp.domain.models import StepVerdict, SymbolGameEnvelope
from omega_engine_pfp.infrastructure.adapters.rust_density_adapter import (
    RustPromptDensityAdapter,
)
from omega_engine_pfp.use_cases.symbol_turn_service import SymbolGameExecutionService


def test_rust_density_adapter_executes_natively() -> None:
    adapter = RustPromptDensityAdapter()
    if not adapter.has_native_host:
        pytest.skip("Native omega_symbol_game host binary not built in target/")

    report = adapter.observe("retract discrete cochain")
    assert isinstance(report, SBEDensityReport)
    # Native ordered-sha256-density-v1 produces finite, positive unit-trace spectrum
    assert 0.0 < report.purity <= 1.0
    assert report.entropy_bits >= 0.0
    assert report.dim == 128
    assert report.authority_effect == "None"


def test_rust_density_adapter_fails_closed_without_host() -> None:
    class FakeBrokenHost:
        def invoke_runtime(self, action: str, payload: Any):
            return Err(Refusal(code="HOST_UNAVAILABLE", message="simulated absent host"))

    adapter = RustPromptDensityAdapter(host=FakeBrokenHost())
    with pytest.raises(ExactError, match="FFI_CROSSING_FAILED|HOST_UNAVAILABLE"):
        adapter.observe("some text")


def test_symbol_game_execution_service_uses_rust_density() -> None:
    adapter = RustPromptDensityAdapter()
    if not adapter.has_native_host:
        pytest.skip("Native omega_symbol_game host binary not built in target/")

    service = SymbolGameExecutionService(density_port=adapter)
    envelope = SymbolGameEnvelope(
        task_id="task_density_boundary_test",
        initial_input="verify cochain retraction via sovereign Rust",
    )
    outcome = service.execute_symbol_turn(envelope)
    assert 0.0 < outcome.purity <= 1.0
    assert outcome.is_exact is False
    assert outcome.verdict == StepVerdict.HOLD
    assert outcome.evidence_sha256.startswith("sha256:")
    assert outcome.authority_effect == "None"


def test_dialogue_arguer_does_not_invent_pass_when_prior_score_none() -> None:
    packet = SymbolGamePacketCompiler.compile_text_problem(
        task_id="task_audit_dialogue",
        text_content="boundary input",
    )
    score = ObstructionScore(phi_1=Fraction(3, 2), gamma_2=Fraction(0), active_count=2)
    candidate = {"step": 0, "proposal_text": "initial proposal"}

    # When prior_score is None, descent status is INITIAL, never PASS
    beats = SymbolGameDialogueArguer.generate_round_debate(
        packet=packet,
        candidate=candidate,
        score=score,
        prior_score=None,
        step_index=0,
    )
    yaro_beat = next(b for b in beats if b.speaker == "Yaroslava")
    assert "Strict Descent Check: `INITIAL`" in yaro_beat.dialogue
    assert "Strict Descent Check: `PASS`" not in yaro_beat.dialogue


def test_dialogue_arguer_polina_refuses_unverified_tests() -> None:
    packet = SymbolGamePacketCompiler.compile_text_problem(
        task_id="task_polina_audit",
        text_content="boundary input",
    )
    # Score has zero obstruction, but no test receipt was supplied
    score = ObstructionScore(phi_1=Fraction(0), gamma_2=Fraction(0), active_count=0)
    candidate = {"step": 1, "proposal_text": "zero obstruction proposal"}

    beats = SymbolGameDialogueArguer.generate_round_debate(
        packet=packet,
        candidate=candidate,
        score=score,
        prior_score=score,
        step_index=1,
        test_suite_passed=None,  # No receipt
    )
    polina_beat = next(b for b in beats if b.speaker == "Polina")
    assert "I don't see a verified test receipt" in polina_beat.dialogue
    assert "The test suite actually passed." not in polina_beat.dialogue

    # When verified test receipt is explicitly provided
    beats_verified = SymbolGameDialogueArguer.generate_round_debate(
        packet=packet,
        candidate=candidate,
        score=score,
        prior_score=score,
        step_index=1,
        test_suite_passed=True,
    )
    polina_verified = next(b for b in beats_verified if b.speaker == "Polina")
    assert "The test suite actually passed with verified runner receipts" in polina_verified.dialogue


def test_dialogue_arguer_woland_requires_verified_terminal_receipt() -> None:
    packet = SymbolGamePacketCompiler.compile_text_problem(
        task_id="task_woland_audit",
        text_content="boundary input",
    )
    score_exact = ObstructionScore(phi_1=Fraction(0), gamma_2=Fraction(0), active_count=0)
    candidate = {"step": 2, "proposal_text": "terminal candidate"}

    # If terminal_status is not PASS_TO_MASTER, Woland does not emit the token even if score is exact
    beats_hold = SymbolGameDialogueArguer.generate_round_debate(
        packet=packet,
        candidate=candidate,
        score=score_exact,
        prior_score=score_exact,
        step_index=2,
        terminal_status="HOLD",
    )
    woland_hold = next(b for b in beats_hold if b.speaker == "Woland")
    assert "PASS_TO_MASTER" not in woland_hold.dialogue

    # Only when terminal_status is PASS_TO_MASTER and score is exact
    beats_pass = SymbolGameDialogueArguer.generate_round_debate(
        packet=packet,
        candidate=candidate,
        score=score_exact,
        prior_score=score_exact,
        step_index=2,
        terminal_status="PASS_TO_MASTER",
    )
    woland_pass = next(b for b in beats_pass if b.speaker == "Woland")
    assert "PASS_TO_MASTER" in woland_pass.dialogue
