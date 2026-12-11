"""The OEWAS estate, workflow and replay runtime is retired and imports no kernel.

Every entry point refuses with RUNTIME_RETIRED. The CAS and executor-capability
adapters did not depend on the kernel and remain exported.

AuthorityEffect: None.
"""

from __future__ import annotations

from pathlib import Path

import omega_engine_operating_system.adapters.oeop as oewas
from omega_engine_operating_system.adapters.oeop import (
    compile_estate,
    compile_workflow,
    execute_workflow,
    inspect_estate,
    replay_verify,
)
from omega_engine_operating_system.tests._kernel_retired import (
    KERNEL_SUCCESSOR,
    assert_runtime_retired,
)

OEWAS_ROOT = Path(oewas.__file__).resolve().parent
RETIRED_KERNEL_MODULES = (
    "omega_engine.kernel.higher_operad.canonical",
    "omega_engine.kernel.higher_operad.capability",
    "omega_engine.kernel.higher_operad.cells",
    "omega_engine.kernel.higher_operad.model",
    "omega_engine.kernel.higher_operad.obligations",
    "omega_engine.kernel.higher_operad.terms",
    "omega_engine.kernel.higher_operad.trace",
    "omega_engine.kernel.solver_of_solvers",
)


def test_estate_inspection_and_compilation_refuse(tmp_path: Path) -> None:
    assert_runtime_retired(inspect_estate(tmp_path), "estate", mentions=KERNEL_SUCCESSOR)
    assert_runtime_retired(compile_estate(tmp_path), "estate", mentions=KERNEL_SUCCESSOR)


def test_workflow_compile_execute_and_replay_refuse() -> None:
    assert_runtime_retired(
        compile_workflow(None, None, None), "workflow", mentions=KERNEL_SUCCESSOR
    )
    assert_runtime_retired(
        execute_workflow(None, {}, None), "runtime", mentions=KERNEL_SUCCESSOR
    )
    assert_runtime_retired(
        replay_verify("sha256:" + "0" * 64, None), "replay", mentions=KERNEL_SUCCESSOR
    )


def test_no_oewas_module_imports_the_retired_kernel() -> None:
    for path in sorted(OEWAS_ROOT.glob("*.py")):
        source = path.read_text(encoding="utf-8")
        for module in RETIRED_KERNEL_MODULES + ("omega_engine.kernel.higher_operad import",):
            assert module not in source, f"{path.name} still references {module}"


def test_kernel_free_adapters_remain_exported() -> None:
    for name in ("FileSystemCas", "ExecutorCatalog", "CapabilityBroker", "content_digest"):
        assert name in oewas.__all__
        assert hasattr(oewas, name)
