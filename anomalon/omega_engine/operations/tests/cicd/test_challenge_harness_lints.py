"""Tests for the challenge harness ratchet lints and their local CI gates.

Each lint gets a positive fixture (a violation it must report) and a negative
fixture (the compliant form it must accept). Fixtures are written to a
temporary repository without .git, so the lints use their filesystem walk.
Strings that the lints look for are built by concatenation so this test file
is not itself a finding.

AuthorityEffect: None.
"""

from __future__ import annotations

import json
import subprocess
import sys
from pathlib import Path

import pytest

import anomalon.omega_engine.operations.domain.cicd as domain_cicd
from anomalon.omega_engine.operations.domain import cicd as protocol
from anomalon.omega_engine.operations.use_cases.cicd import challenge_harness_lints as lints

REPO_ROOT = Path(__file__).resolve().parents[5]
SCRIPT = REPO_ROOT / "anomalon/omega_engine/operations" / "use_cases" / "cicd" / "challenge_harness_lints.py"
BASELINE = SCRIPT.with_name(lints.BASELINE_NAME)

GATE_TO_LINT = {
    "challenge_import_boundary_ratchet_v1": "import_boundary",
    "challenge_provider_path_ratchet_v1": "provider_path",
    "challenge_prompt_leak_ratchet_v1": "prompt_leak",
    "challenge_run_roots_ratchet_v1": "run_roots",
    "challenge_canonical_json_claim_ratchet_v1": "canonical_json_claim",
}

OPENROUTER_HOST = "openrouter" + ".ai"
DOTENV_CALL = "load_" + "dotenv("
BACKEND_CALL = "OpenRouter" + "Backend("
SCHEME_NAME = "RFC " + "87" + "85"
PKG = "omega_engine_projects/mssn_sn_symgam/challenges/x_demo/c999_demo"


def _write(root: Path, rel: str, text: str) -> None:
    path = root / rel
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(text, encoding="utf-8", newline="\n")


def _keys(root: Path, lint: str) -> list[str]:
    files = lints.list_repo_files(root)
    return sorted(f.key for f in lints.LINTS[lint](root, files))


# ------------------------------------------------------------- import boundary


def test_import_boundary_flags_reference_solver_import_other_checker_and_ref_solve(tmp_path: Path) -> None:
    """Counterexample (C056): a judge checker imports the reference solver and the other checker."""
    _write(
        tmp_path,
        f"{PKG}/judge_packet/independent_checker.py",
        "from ..reference_solver import solve\n"
        "from .exact_checker import check\n"
        "def independent_check(case, answer):\n"
        "    return ref_solve(case) == answer, ''\n",
    )
    keys = _keys(tmp_path, "import_boundary")
    assert f"{PKG}/judge_packet/independent_checker.py::imports reference_solver.solve" in keys
    assert f"{PKG}/judge_packet/independent_checker.py::checker imports another checker exact_checker.check" in keys
    assert f"{PKG}/judge_packet/independent_checker.py::calls ref_solve" in keys


def test_import_boundary_key_ignores_the_import_spelling(tmp_path: Path) -> None:
    """Relative, top-level and absolute spellings of one import give one key (counted three times).

    Counterexample: rewriting a checker's imports from top-level to package-absolute
    form showed up as new findings although no import was added.
    """
    _write(
        tmp_path,
        f"{PKG}/judge_packet/checkers/exact_checker.py",
        "from ...reference_solver.solver import solve\n"
        "from reference_solver.solver import solve\n"
        "from omega_engine_projects.x.c999.reference_solver.solver import solve\n",
    )
    keys = _keys(tmp_path, "import_boundary")
    assert keys == [f"{PKG}/judge_packet/checkers/exact_checker.py::imports reference_solver.solver.solve"] * 3


def test_import_boundary_accepts_independent_checker(tmp_path: Path) -> None:
    _write(
        tmp_path,
        f"{PKG}/judge_packet/independent_checker.py",
        '"""Independent of reference_solver: nothing here loads it."""\n'
        "from fractions import Fraction\nfrom .canonical_rational import parse\n"
        "def independent_check(case, answer):\n    return parse(answer) == Fraction(1), ''\n",
    )
    _write(tmp_path, f"{PKG}/reference_solver/solver.py", "from ..judge_packet import canonical_rational\n")
    assert _keys(tmp_path, "import_boundary") == []


def test_import_boundary_counts_each_imported_name(tmp_path: Path) -> None:
    """Adding a name to an already-baselined import statement is a new finding.

    Counterexample (C032 ``sugra_weight_checker.py``): findings were counted per
    statement, so a second name added to the baselined
    ``from ...reference_solver.sugra_6d import (...)`` left the count unchanged.
    """
    repo = tmp_path / "repo"
    rel = f"{PKG}/judge_packet/checkers/sugra_weight_checker.py"
    _write(repo, rel, "from ...reference_solver.sugra_6d import (\n    anomaly_coefficients,\n)\n")
    assert _keys(repo, "import_boundary") == [f"{rel}::imports reference_solver.sugra_6d.anomaly_coefficients"]
    tables = {"import_boundary": lints.finding_counts(lints.lint_import_boundary(repo, lints.list_repo_files(repo)))}
    argv = ["--lint", "import_boundary", "--repo-root", str(repo), "--baseline", str(_baseline(tmp_path, tables))]
    assert lints.main(argv) == 0

    _write(
        repo,
        rel,
        "from ...reference_solver.sugra_6d import (\n    anomaly_coefficients,\n    solve_gauge_group,\n)\n",
    )
    assert f"{rel}::imports reference_solver.sugra_6d.solve_gauge_group" in _keys(repo, "import_boundary")
    assert lints.main(argv) == 1


def test_import_boundary_flags_dynamic_imports_and_reference_solver_strings(tmp_path: Path) -> None:
    """Dynamic loading under judge_packet/ is a finding.

    Counterexample: ``importlib.import_module("..reference_solver.solver")``, ``__import__``
    and a path string naming the reference solver produced no finding at all.
    """
    rel = f"{PKG}/judge_packet/exact_checker.py"
    _write(
        tmp_path,
        rel,
        '"""A docstring that mentions reference_solver loads nothing."""\n'
        "import importlib\n"
        "from importlib import import_module\n"
        "solver = importlib.import_module('..reference_solver.solver', __package__)\n"
        "legacy = __import__('reference_solver.solver')\n"
        "helper = import_module(NAME_FROM_CONFIG)\n"
        "SOLVER_PATH = 'omega/x/reference_solver/solver.py'\n",
    )
    keys = _keys(tmp_path, "import_boundary")
    assert keys == sorted(
        [
            f"{rel}::dynamic import import_module(reference_solver.solver)",
            f"{rel}::dynamic import __import__(reference_solver.solver)",
            f"{rel}::dynamic import import_module(<expression>)",
            f"{rel}::string mentions reference_solver/solver.py",
        ]
    )


# --------------------------------------------------------------- provider path


def test_provider_path_flags_raw_host_dotenv_and_backend_outside_providers(tmp_path: Path) -> None:
    """Counterexample (run_c044_matrix.py): a runner calls the provider host directly and loads .env."""
    _write(
        tmp_path,
        f"{PKG}/run_c999_matrix.py",
        f'URL = "https://{OPENROUTER_HOST}/api/v1/chat/completions"\n{DOTENV_CALL})\nb = {BACKEND_CALL})\n',
    )
    keys = _keys(tmp_path, "provider_path")
    assert keys == sorted(
        [
            f"{PKG}/run_c999_matrix.py::raw_openrouter_host",
            f"{PKG}/run_c999_matrix.py::load_dotenv_call",
            f"{PKG}/run_c999_matrix.py::openrouter_backend_construction",
        ]
    )


def test_provider_path_accepts_the_same_code_inside_providers(tmp_path: Path) -> None:
    _write(tmp_path, "omega_engine_woland/infrastructure/providers/adapters/openrouter.py", f'URL = "https://{OPENROUTER_HOST}"\n')
    _write(tmp_path, f"{PKG}/run_c999_matrix.py", "from omega_engine_woland.infrastructure.providers.adapters import gateway\n")
    assert _keys(tmp_path, "provider_path") == []


@pytest.mark.parametrize(
    "relative",
    [
        "omega_engine_providers/adapters/openrouter.py",
        "omega_engine_woland/infrastructure/providers_shadow/openrouter.py",
        "omega_engine_woland/use_cases/openrouter.py",
    ],
)
def test_provider_owner_move_does_not_exempt_retired_or_sibling_namespaces(tmp_path, relative):
    _write(tmp_path, relative, f'URL = "https://{OPENROUTER_HOST}"\n')
    assert _keys(tmp_path, "provider_path") == [relative + "::raw_openrouter_host"]


# ----------------------------------------------------------------- prompt leak


def test_prompt_leak_flags_case_id_whole_case_and_expected_fields(tmp_path: Path) -> None:
    """Counterexample (run_c045_matrix.py:219): the prompt starts with the case id, which names the verdict."""
    _write(
        tmp_path,
        f"{PKG}/run_c999_matrix.py",
        "import json\n"
        "def build_prompt(case):\n"
        "    return f\"Case {case['case_id']} kind {case['expected_kind']}\"\n"
        "for case in []:\n"
        "    prompt = f\"Task JSON: {json.dumps(case)} note {case.get('note')}\"\n",
    )
    keys = _keys(tmp_path, "prompt_leak")
    assert f"{PKG}/run_c999_matrix.py::prompt builder build_prompt: case_id" in keys
    assert f"{PKG}/run_c999_matrix.py::prompt builder build_prompt: field expected_kind" in keys
    assert f"{PKG}/run_c999_matrix.py::prompt variable prompt: json.dumps(case)" in keys
    assert f"{PKG}/run_c999_matrix.py::prompt variable prompt: field note" in keys


def test_prompt_leak_flags_verdict_word_ids_and_duplicated_examples(tmp_path: Path) -> None:
    """Counterexample (C054 b02 'inconsistent'; C011-C030 judge cases equal to shipped examples)."""
    problem = {"matrix": [[1, 2], [2, 4]], "rhs": [1, 3]}
    _write(tmp_path, f"{PKG}/judge_packet/cases/b02.json", json.dumps({"case_id": "c999_b02_2x2_inconsistent", **problem}))
    _write(tmp_path, f"{PKG}/participant_packet/examples/ex01.json", json.dumps({"case_id": "ex01", "expected": "X", **problem}))
    keys = _keys(tmp_path, "prompt_leak")
    assert f"{PKG}/judge_packet/cases/b02.json::case id carries verdict word inconsistent" in keys
    assert (
        f"{PKG}/judge_packet/cases/b02.json::duplicates participant example "
        f"{PKG}/participant_packet/examples/ex01.json"
    ) in keys


def test_prompt_leak_accepts_opaque_ids_and_a_prompt_built_from_the_problem_only(tmp_path: Path) -> None:
    _write(
        tmp_path,
        f"{PKG}/run_c999_matrix.py",
        "import json\n"
        "def build_prompt(problem):\n"
        "    return 'Solve: ' + json.dumps(problem['matrix'])\n",
    )
    _write(tmp_path, f"{PKG}/judge_packet/cases/h17.json", json.dumps({"case_id": "c999_h17", "matrix": [[3]]}))
    _write(tmp_path, f"{PKG}/participant_packet/examples/ex01.json", json.dumps({"case_id": "ex01", "matrix": [[5]]}))
    assert _keys(tmp_path, "prompt_leak") == []


# ------------------------------------------------------------------- run roots


def test_run_roots_flags_parents_arithmetic_into_intelligence(tmp_path: Path) -> None:
    """Counterexample (commit_reveal_c052.py): REPO_ROOT = parents[5]; REPO_ROOT / '_intelligence'."""
    _write(
        tmp_path,
        f"{PKG}/commit_reveal_c999.py",
        "from pathlib import Path\n"
        "REPO_ROOT = Path(__file__).resolve().parents[5]\n"
        "RUNS = REPO_ROOT / '_intelligence' / '_woland' / 'runs'\n"
        "class Gate:\n"
        "    def __init__(self):\n"
        "        self.repo_root = Path(__file__).parent.parent.parent\n"
        "        self.out = self.repo_root / '_intelligence'\n",
    )
    keys = _keys(tmp_path, "run_roots")
    assert keys == [f"{PKG}/commit_reveal_c999.py::parent arithmetic reaches _intelligence"] * 2


def test_run_roots_accepts_resolver_and_ignores_tests(tmp_path: Path) -> None:
    _write(
        tmp_path,
        f"{PKG}/commit_reveal_c999.py",
        "from pathlib import Path\n"
        "from anomalon.omega_engine.os.adapters.intelligence_custody.intelligence_root import resolve_intelligence_repo_root\n"
        "PKG_DIR = Path(__file__).resolve().parents[1]\n"
        "RUNS = resolve_intelligence_repo_root() / '_intelligence' / '_woland' / 'runs'\n",
    )
    _write(tmp_path, f"{PKG}/tests/test_x.py", "from pathlib import Path\nP = Path(__file__).parents[6] / '_intelligence'\n")
    assert _keys(tmp_path, "run_roots") == []


# ------------------------------------------------------ canonical JSON claims


def test_canonical_json_claim_flags_a_claim_and_accepts_a_disclaimer(tmp_path: Path) -> None:
    """Counterexample (cemetery_sink.py before its notice): sorted-key JSON presented as the RFC scheme."""
    _write(tmp_path, "pkg/sink.py", f'"""Serialises records to canonical {SCHEME_NAME} bytes."""\n')
    _write(tmp_path, "pkg/other.py", f'"""Sorted-key JSON; this is not {SCHEME_NAME} (no JCS number rules)."""\n')
    assert _keys(tmp_path, "canonical_json_claim") == [f"pkg/sink.py::{lints.CLAIM_DETAIL}"]


def test_canonical_json_claim_ignores_data_files(tmp_path: Path) -> None:
    _write(tmp_path, "records/receipt.json", json.dumps({"encoding": SCHEME_NAME}))
    assert _keys(tmp_path, "canonical_json_claim") == []


# ------------------------------------------------------------------- ratchet


def _baseline(tmp_path: Path, tables: dict[str, dict[str, int]]) -> Path:
    path = tmp_path / "baseline.json"
    path.write_text(json.dumps({"schema": lints.BASELINE_SCHEMA, "lints": tables}), encoding="utf-8")
    return path


def test_ratchet_passes_on_baseline_violations_and_fails_on_a_new_one(tmp_path: Path) -> None:
    repo = tmp_path / "repo"
    _write(repo, "a/tool.py", f"{DOTENV_CALL})\n")
    baseline = _baseline(tmp_path, {"provider_path": {"a/tool.py::load_dotenv_call": 1}})
    argv = ["--lint", "provider_path", "--repo-root", str(repo), "--baseline", str(baseline)]
    assert lints.main(argv) == 0
    _write(repo, "b/new_runner.py", f"{DOTENV_CALL})\n")
    assert lints.main(argv) == 1
    _write(repo, "a/tool.py", f"{DOTENV_CALL})\n{DOTENV_CALL})\n")
    (repo / "b" / "new_runner.py").unlink()
    assert lints.main(argv) == 1, "a second occurrence in a baselined file is new"


def test_ratchet_burn_down_does_not_fail(tmp_path: Path) -> None:
    repo = tmp_path / "repo"
    repo.mkdir()
    baseline = _baseline(tmp_path, {"provider_path": {"gone.py::load_dotenv_call": 3}})
    assert lints.main(["--lint", "provider_path", "--repo-root", str(repo), "--baseline", str(baseline)]) == 0


def test_malformed_baseline_is_a_usage_error(tmp_path: Path) -> None:
    repo = tmp_path / "repo"
    repo.mkdir()
    bad = tmp_path / "bad.json"
    bad.write_text(json.dumps({"schema": "other", "lints": {}}), encoding="utf-8")
    assert lints.main(["--lint", "run_roots", "--repo-root", str(repo), "--baseline", str(bad)]) == 2
    bad.write_text(json.dumps({"schema": lints.BASELINE_SCHEMA, "lints": {"run_roots": {"k": 1.0}}}), encoding="utf-8")
    assert lints.main(["--lint", "run_roots", "--repo-root", str(repo), "--baseline", str(bad)]) == 2


def test_checked_in_baseline_is_well_formed_and_covers_every_lint() -> None:
    tables = lints.load_baseline(BASELINE)
    assert set(tables) == set(lints.LINT_NAMES)
    for table in tables.values():
        assert list(table) == sorted(table, key=lambda s: s.encode("utf-8"))


# Ceilings at introduction. A ``--write-baseline`` run may burn findings down but
# must never raise a lint's total above its ceiling. import_boundary was
# re-derived once, on 2026-09-29, when findings became keyed by imported name and
# dynamic loading became visible: the same tree gave 173 statement-keyed findings
# and 291 name-keyed findings (none of them dynamic loads or string mentions).
IMPORT_BOUNDARY_CEILING = 289  # burned down 8 findings in C058/C060
INTRODUCTION_CEILINGS_PINNED = {
    "import_boundary": IMPORT_BOUNDARY_CEILING,
    "provider_path": 65,
    "prompt_leak": 516,  # burned down 20 findings in C057
    "run_roots": 9,
    "canonical_json_claim": 771,
}


def test_introduction_ceilings_are_pinned() -> None:
    """Counterexample: raising a ceiling in the module would re-open the ratchet silently."""
    assert dict(lints.INTRODUCTION_CEILINGS) == INTRODUCTION_CEILINGS_PINNED


def test_checked_in_baseline_totals_stay_within_introduction_ceilings() -> None:
    """Counterexample: one ``--write-baseline`` run absorbed a new violation into the baseline."""
    tables = lints.load_baseline(BASELINE)
    for name, ceiling in INTRODUCTION_CEILINGS_PINNED.items():
        assert sum(tables[name].values()) <= ceiling, name


def test_gate_refuses_a_baseline_above_its_ceiling(tmp_path: Path) -> None:
    """A baseline whose total exceeds the ceiling is a usage error, whatever the tree holds."""
    repo = tmp_path / "repo"
    _write(repo, "a/tool.py", f"{DOTENV_CALL})\n")
    inflated = {"provider_path": {"a/tool.py::load_dotenv_call": INTRODUCTION_CEILINGS_PINNED["provider_path"] + 1}}
    argv = ["--lint", "provider_path", "--repo-root", str(repo), "--baseline", str(_baseline(tmp_path, inflated))]
    assert lints.main(argv) == 2


def test_write_baseline_refuses_to_raise_a_total_above_its_ceiling(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    """Counterexample: ``--write-baseline`` wrote whatever the tree held, new violations included."""
    repo = tmp_path / "repo"
    _write(repo, "a/tool.py", f"{DOTENV_CALL})\n{DOTENV_CALL})\n")
    monkeypatch.setattr(lints, "INTRODUCTION_CEILINGS", {**INTRODUCTION_CEILINGS_PINNED, "provider_path": 1})
    target = tmp_path / "written.json"
    argv = ["--lint", "provider_path", "--repo-root", str(repo), "--baseline", str(target), "--write-baseline"]
    assert lints.main(argv) == 2
    assert not target.exists()


# ------------------------------------------------------------- catalog wiring


def test_the_five_lint_gates_are_in_both_catalog_homes_with_matching_routes() -> None:
    for catalog in (protocol.GATE_CATALOG_V3, domain_cicd.GATE_CATALOG_V3):
        by_id = {gate.gate_id: gate for gate in catalog}
        for gate_id, lint in GATE_TO_LINT.items():
            gate = by_id[gate_id]
            assert gate.disposition.value == "REQUIRED"
            assert gate.route.entrypoint == "anomalon/omega_engine/operations/use_cases/cicd/challenge_harness_lints.py"
            assert gate.route.argv == (
                "anomalon/omega_engine/operations/use_cases/cicd/challenge_harness_lints.py",
                "--lint",
                lint,
                "--repo-root",
                ".",
            )


def _lint_gate_fires(gate_id: str, tmp_path: Path) -> None:
    """The lint gate fails, as a child process, on a fixture repository with one new violation."""
    repo = tmp_path / "repo"
    fixtures = {
        "import_boundary": (f"{PKG}/judge_packet/exact_checker.py", "from ..reference_solver import solve\n"),
        "provider_path": (f"{PKG}/run.py", f"{DOTENV_CALL})\n"),
        "prompt_leak": (f"{PKG}/run.py", "def build_prompt(case):\n    return case['case_id']\n"),
        "run_roots": (f"{PKG}/gate.py", "from pathlib import Path\nR = Path(__file__).parents[5] / '_intelligence'\n"),
        "canonical_json_claim": ("pkg/sink.py", f"# canonical {SCHEME_NAME} bytes\n"),
    }
    rel, text = fixtures[GATE_TO_LINT[gate_id]]
    _write(repo, rel, text)
    gate = {g.gate_id: g for g in protocol.GATE_CATALOG_V3}[gate_id]
    argv = [a if a != "." else str(repo) for a in gate.route.argv]
    proc = subprocess.run(
        [sys.executable, "-B", *argv, "--baseline", str(BASELINE)],
        cwd=REPO_ROOT,
        capture_output=True,
        text=True,
        check=False,
    )
    assert proc.returncode == 1, proc.stdout + proc.stderr
    assert "NEW" in proc.stdout


# One named fire witness per gate: the release audit (D1, G5) looks for
# test_fire_witness_<gate> in the fire witness modules.


def test_fire_witness_challenge_import_boundary_ratchet(tmp_path: Path) -> None:
    _lint_gate_fires("challenge_import_boundary_ratchet_v1", tmp_path)


def test_fire_witness_challenge_provider_path_ratchet(tmp_path: Path) -> None:
    _lint_gate_fires("challenge_provider_path_ratchet_v1", tmp_path)


def test_fire_witness_challenge_prompt_leak_ratchet(tmp_path: Path) -> None:
    _lint_gate_fires("challenge_prompt_leak_ratchet_v1", tmp_path)


def test_fire_witness_challenge_run_roots_ratchet(tmp_path: Path) -> None:
    _lint_gate_fires("challenge_run_roots_ratchet_v1", tmp_path)


def test_fire_witness_challenge_canonical_json_claim_ratchet(tmp_path: Path) -> None:
    _lint_gate_fires("challenge_canonical_json_claim_ratchet_v1", tmp_path)
