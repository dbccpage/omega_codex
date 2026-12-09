"""Active operations producers must not mint PHI or GAMMA2 in Python."""

from __future__ import annotations

import numpy as np
import pytest

from anomalon.omega_engine.operations.use_cases.benchmarks.baseline_search import BaselineSearchPolicy
from anomalon.omega_engine.operations.use_cases.benchmarks.woland_adapter import WolandBenchmarkAdapter
from anomalon.omega_engine.operations.use_cases.symbol_game_runner.symbol_game_runner_use_case import (
    SymbolGameRunnerUseCase,
)
from anomalon.omega_engine.pfp.domain.ast_cochain.ast_cochain_extractor import ASTCochainExtractor
from anomalon.omega_engine.pfp.domain.ast_cochain.ast_metrics_evaluator import gamma2, solve_phi
from anomalon.omega_engine.pfp.functional_boundary import RustFunctionalRequired
from omega_engine_woland.domain.residual_algebra.licensing_boundary import ObstructionValuator
from omega_engine_woland.domain.residual_algebra.residual_sorts import Residual1Cochain


@pytest.mark.parametrize("cochains", [(), (Residual1Cochain("test", 2.0),)])
def test_residual_valuator_refuses_python_phi(cochains):
    with pytest.raises(RustFunctionalRequired, match="omega_engine/crates_rs/omega_functional/src"):
        ObstructionValuator.value_cochains(cochains)
    with pytest.raises(RustFunctionalRequired, match="RUST_FUNCTIONAL_REQUIRED"):
        ObstructionValuator.value_cochain(Residual1Cochain("test", 0.0))


def test_ast_public_metric_entries_refuse_python_values():
    with pytest.raises(RustFunctionalRequired):
        solve_phi(np.zeros((1, 1)), np.zeros(1))
    with pytest.raises(RustFunctionalRequired):
        gamma2(np.zeros((1, 1)), np.zeros(1))
    extractor = ASTCochainExtractor()
    with pytest.raises(RustFunctionalRequired):
        extractor.extract_from_source_dict({})
    with pytest.raises(RustFunctionalRequired):
        extractor.extract_from_source_dict({"module": "x = 1\n"})


def test_simulated_runner_and_baseline_refuse_before_emitting(tmp_path):
    runner = SymbolGameRunnerUseCase(target_dir=tmp_path)
    with pytest.raises(RustFunctionalRequired):
        runner.run_problem("example", task_id="functional_owner_guard")
    with pytest.raises(RustFunctionalRequired):
        runner.run_live_ast_refactoring([{"module": "x = 1\n"}])
    with pytest.raises(RustFunctionalRequired):
        runner.run_pr_diff_audit("+ x = 1\n")
    assert list(tmp_path.iterdir()) == []
    with pytest.raises(RustFunctionalRequired):
        BaselineSearchPolicy().solve(object())
    adapter = WolandBenchmarkAdapter(service=object())
    with pytest.raises(RustFunctionalRequired):
        adapter.solve(object())
    with pytest.raises(RustFunctionalRequired):
        adapter._simulate_dialectic_bout(object(), 1, {})


def test_historical_vector_regeneration_refuses_before_writing(tmp_path):
    from anomalon.omega_engine.operations.use_cases.verification.functional_factory_vectors import (
        generate,
        main,
    )

    with pytest.raises(RuntimeError, match="RUST_FUNCTIONAL_REQUIRED"):
        generate()
    output = tmp_path / "new-vectors.json"
    with pytest.raises(SystemExit) as error:
        main(["--output", str(output)])
    assert error.value.code == 2
    assert not output.exists()
