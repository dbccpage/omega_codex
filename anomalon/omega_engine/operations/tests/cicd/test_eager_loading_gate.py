"""Tests for the eager-loading CI gate (EL1, EL2, EL3) and pr_fast_gate integration.

AuthorityEffect: None.
"""

from __future__ import annotations

from pathlib import Path

import pytest

from anomalon.omega_engine.operations.use_cases.cicd import eager_loading_gate, pr_fast_gate

REPO_ROOT = Path(__file__).resolve().parents[3]


def test_shipped_tree_passes_eager_loading_gate() -> None:
    violations = eager_loading_gate.evaluate_eager_loading_gate(
        REPO_ROOT, probe_runtime=True
    )
    assert violations == [], [v.format() for v in violations]


def test_eager_barrel_init_without_getattr_fails_closed(tmp_path: Path) -> None:
    pkg_dir = tmp_path / "omega_engine_woland" / "domain" / "sample_barrel"
    pkg_dir.mkdir(parents=True)
    init_file = pkg_dir / "__init__.py"
    init_file.write_text(
        '"""Eager barrel without PEP 562 __getattr__."""\n'
        "from .alpha import Alpha\n"
        "from .beta import Beta\n"
        "from .gamma import Gamma\n"
        '__all__ = ["Alpha", "Beta", "Gamma"]\n',
        encoding="utf-8",
    )

    violations = eager_loading_gate.evaluate_eager_loading_gate(
        tmp_path, probe_runtime=False
    )
    assert len(violations) == 1
    assert violations[0].code == "EL1_EAGER_BARREL_INIT"
    assert "alpha, beta, gamma" in violations[0].detail


def test_lazy_barrel_init_with_getattr_passes(tmp_path: Path) -> None:
    pkg_dir = tmp_path / "omega_engine_woland" / "domain" / "sample_barrel"
    pkg_dir.mkdir(parents=True)
    init_file = pkg_dir / "__init__.py"
    init_file.write_text(
        '"""PEP 562 lazy barrel."""\n'
        "from __future__ import annotations\n"
        "from typing import TYPE_CHECKING, Any\n"
        "if TYPE_CHECKING:\n"
        "    from .alpha import Alpha\n"
        "    from .beta import Beta\n"
        "    from .gamma import Gamma\n"
        "def __getattr__(name: str) -> Any:\n"
        "    raise AttributeError(name)\n",
        encoding="utf-8",
    )

    violations = eager_loading_gate.evaluate_eager_loading_gate(
        tmp_path, probe_runtime=False
    )
    assert violations == []


@pytest.mark.parametrize(
    "import_stmt,expected_lib",
    [
        ("import numpy as np\n", "numpy"),
        ("from scipy import sparse\n", "scipy"),
        ("import sympy\n", "sympy"),
        ("import matplotlib.pyplot as plt\n", "matplotlib"),
    ],
)
def test_heavy_top_level_import_in_init_fails_closed(
    tmp_path: Path, import_stmt: str, expected_lib: str
) -> None:
    pkg_dir = tmp_path / "anomalon/omega_engine/pfp" / "domain"
    pkg_dir.mkdir(parents=True)
    init_file = pkg_dir / "__init__.py"
    init_file.write_text(import_stmt, encoding="utf-8")

    violations = eager_loading_gate.evaluate_eager_loading_gate(
        tmp_path, probe_runtime=False
    )
    assert len(violations) == 1
    assert violations[0].code == "EL2_HEAVY_IMPORT_IN_INIT"
    assert expected_lib in violations[0].detail


def test_runtime_heavy_cascade_detection_fails_closed(tmp_path: Path) -> None:
    pkg_dir = tmp_path / "anomalon/omega_engine/pfp" / "domain" / "solvers"
    pkg_dir.mkdir(parents=True)
    (tmp_path / "anomalon/omega_engine/pfp" / "__init__.py").write_text("", encoding="utf-8")
    (tmp_path / "anomalon/omega_engine/pfp" / "domain" / "__init__.py").write_text(
        "", encoding="utf-8"
    )
    (pkg_dir / "__init__.py").write_text(
        "from .eager_mod import VALUE\n", encoding="utf-8"
    )
    (pkg_dir / "eager_mod.py").write_text(
        "import numpy\nVALUE = 1\n", encoding="utf-8"
    )

    violations = eager_loading_gate.check_runtime_heavy_cascades(
        tmp_path, packages=("anomalon.omega_engine.pfp.domain.solvers",)
    )
    assert len(violations) == 1
    assert violations[0].code == "EL3_IMPORT_TIME_HEAVY_CASCADE"
    assert "numpy" in violations[0].detail


@pytest.mark.parametrize(
    ("path", "fires"),
    [
        ("omega_engine_woland/domain/__init__.py", True),
        ("anomalon/omega_engine/pfp/domain/solvers/__init__.py", True),
        ("anomalon/omega_engine/operations/use_cases/cicd/eager_loading_gate.py", True),
        ("omega_engine_woland/domain/models.py", False),
        ("README.md", False),
    ],
)
def test_pr_fast_gate_eager_loading_trigger(path: str, fires: bool) -> None:
    assert bool(pr_fast_gate.EAGER_LOADING_TRIGGER.match(path)) is fires


def test_pr_fast_gate_eager_loading_check_passes_on_repo() -> None:
    res = pr_fast_gate.check_eager_loading(
        REPO_ROOT, ["omega_engine_woland/domain/__init__.py"]
    )
    assert res.status == "PASS", res.details
    untouched = pr_fast_gate.check_eager_loading(REPO_ROOT, ["README.md"])
    assert untouched.status == "NOT_CHECKED"
