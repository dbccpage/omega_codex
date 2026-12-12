"""Legacy Python producers must refuse before minting named functionals."""

from __future__ import annotations

from pathlib import Path
from uuid import uuid4

import pytest

from omega_engine_pfp.entrypoints.cli.symbol_game import main
from omega_engine_pfp.functional_boundary import RustFunctionalRequired


# gate11-self, gate11-ingest and gate11-project left this list when they began
# taking every Phi1/Gamma2 from omega_functional through the native port
# (tests/test_exact_functional_port.py). These three still have no Rust-backed
# producer and must keep refusing.
@pytest.mark.parametrize("command", ["run-turn", "run-bout", "run"])
def test_legacy_cli_refuses_before_writing(command: str, capsys) -> None:
    output = Path(f"boundary-should-not-exist-{uuid4().hex}")
    argv = [command, "--prompt", "finite input", "--output-dir", str(output)]

    assert main(argv) == 2
    assert "RUST_FUNCTIONAL_REQUIRED" in capsys.readouterr().err
    assert not output.exists()


def test_python_metric_producers_refuse_before_inputs_are_used() -> None:
    from omega_engine_pfp.domain.entities.cochain_projector import CochainProjector
    from omega_engine_pfp.use_cases.problem_runner import ProblemRunnerUseCase
    from omega_engine_pfp.use_cases.symbol_game_runner import SymbolGameRunnerUseCase

    producers = (
        lambda: CochainProjector.project(None, None),
        lambda: ProblemRunnerUseCase.run_problem(None, "test"),
        lambda: SymbolGameRunnerUseCase.run_problem(None, "test"),
    )
    for produce in producers:
        with pytest.raises(RustFunctionalRequired, match="omega_engine/crates_rs/omega_functional/src"):
            produce()


def test_empty_trace_refuses_before_touching_emitters():
    from omega_engine_pfp.domain.bridge.symbol_game_emitter import UnifiedNarrativeScriptEmitter

    with pytest.raises(RustFunctionalRequired):
        UnifiedNarrativeScriptEmitter.emit_uns_trace(
            None, "empty", None, (), "PASS_TO_MASTER", "unused"
        )
