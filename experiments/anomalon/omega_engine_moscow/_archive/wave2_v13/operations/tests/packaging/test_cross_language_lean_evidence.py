"""Fixture-only Lean evidence labels; no native compiler or on-disk database."""

from __future__ import annotations

import importlib.util
import json
import sqlite3
import subprocess
import sys
from contextlib import closing
from pathlib import Path
from types import SimpleNamespace

import pytest

SOURCE_ONLY = "SOURCE_SCANNED_NO_PRINT_AXIOMS"
NORMAL_FORMS = """namespace NormalForms
theorem alpha : True := by trivial
theorem beta : True := by trivial
end NormalForms
"""
ALPHA = "'NormalForms.alpha' depends on axioms: [propext, Classical.choice, Quot.sound]"
BETA = "'NormalForms.beta' does not depend on any axioms"


@pytest.fixture
def modules(monkeypatch, request):
    root = next(parent for parent in Path(__file__).resolve().parents
                if (parent / "tools/audit/audit_cross_language_and_lean.py").is_file())
    monkeypatch.setattr(sys, "path", sys.path.copy())
    loaded = {}
    for key, relative in {
        "audit": "tools/audit/audit_cross_language_and_lean.py",
        "production": "tools/audit/provision_audit_db.py",
        "fixture": "tests/audit_fixtures/schema.py",
    }.items():
        name = "lean_evidence_fixture_" + key
        spec = importlib.util.spec_from_file_location(name, root / relative)
        module = importlib.util.module_from_spec(spec)
        missing = object()
        previous = sys.modules.get(name, missing)
        sys.modules[name] = module

        def restore_module(name=name, previous=previous, missing=missing):
            if previous is missing:
                sys.modules.pop(name, None)
            else:
                sys.modules[name] = previous

        request.addfinalizer(restore_module)
        spec.loader.exec_module(module)
        loaded[key] = module
    return loaded


@pytest.fixture(params=("production", "fixture"))
def database(modules, request):
    with closing(sqlite3.connect(":memory:")) as connection:
        connection.executescript(modules[request.param].SCHEMA_DDL)
        connection.execute(
            "INSERT INTO audit_runs VALUES ('fixture-run', '2026-10-21T00:00:00Z', "
            "'fixture-revision', 'development', '{}', 'IN_PROGRESS')"
        )
        yield connection


def workspace(module, tmp_path, monkeypatch):
    lean = tmp_path / "lean4"
    lean.mkdir()
    (lean / "NormalFormsCore.lean").write_text(NORMAL_FORMS, encoding="utf-8")
    for index in range(64):
        (lean / f"Source{index:02}.lean").write_text(
            f"theorem source_{index} : True := by trivial\n", encoding="utf-8",
        )
    monkeypatch.setattr(module, "REPO_ROOT", tmp_path)
    monkeypatch.setattr(module, "LEAN4_DIR", lean)
    monkeypatch.setattr(module, "REPORT_23_PATH", tmp_path / "report.md")
    return lean


def commands(module, monkeypatch, outcomes=None):
    calls = []
    monkeypatch.setattr(module, "_find_lake_binary", lambda: "fixture-lake" if outcomes else None)

    def run(arguments, **kwargs):
        assert arguments[:3] == ["fixture-lake", "env", "lean"]
        assert arguments[3:] == (["NormalFormsCore.lean"] if not calls else ["--stdin"])
        assert len(calls) < 2
        if calls:
            assert "#print axioms NormalForms.alpha" in kwargs["input"]
            assert "#print axioms NormalForms.beta" in kwargs["input"]
        calls.append((arguments, kwargs))
        returncode, stdout = outcomes[len(calls) - 1]
        return subprocess.CompletedProcess(arguments, returncode, stdout, "fixture failure" if returncode else "")

    monkeypatch.setattr(module, "subprocess", SimpleNamespace(run=run))
    return calls


def verdicts(connection):
    return dict(connection.execute(
        "SELECT verdict, COUNT(*) FROM lean_theorem_census GROUP BY verdict"
    ))


def assert_coverage(connection, metrics, observed=0, verified=0):
    assert connection.execute("SELECT COUNT(*) FROM lean_theorem_census").fetchone()[0] == 66
    assert metrics["theorems_count"] == 66
    assert metrics["requested_axioms_count"] == 2
    assert metrics["print_axioms_checked_count"] == observed
    assert metrics["source_only_theorems_count"] == 66 - observed
    assert metrics["verified_foundational_count"] == verified
    assert connection.execute(
        "SELECT COUNT(*) FROM v_lean_theorems_with_unverified_axioms"
    ).fetchone()[0] == 66 - verified


def test_missing_lake_keeps_all_source_only_theorems_visible(modules, database, tmp_path, monkeypatch):
    module = modules["audit"]
    workspace(module, tmp_path, monkeypatch)
    calls = commands(module, monkeypatch)
    metrics = module.audit_lean4_modules(database, "fixture-run")
    assert verdicts(database) == {SOURCE_ONLY: 66}
    assert_coverage(database, metrics)
    assert calls == []
    assert database.execute("SELECT COUNT(*) FROM executed_commands").fetchone()[0] == 0
    assert database.execute("SELECT COUNT(*) FROM v_tainted_lean_theorems").fetchone()[0] == 0


@pytest.mark.parametrize("elaboration,query", [(1, 0), (0, 1), (1, 1)])
def test_failed_command_cannot_promote_plausible_axiom_stdout(
    modules, database, tmp_path, monkeypatch, elaboration, query,
):
    module = modules["audit"]
    workspace(module, tmp_path, monkeypatch)
    calls = commands(module, monkeypatch, [(elaboration, ""), (query, ALPHA + "\n" + BETA)])
    metrics = module.audit_lean4_modules(database, "fixture-run")
    assert verdicts(database) == {SOURCE_ONLY: 66}
    assert_coverage(database, metrics)
    assert len(calls) == 2
    recorded = database.execute("SELECT exit_status, stdout_excerpt FROM executed_commands").fetchall()
    assert sorted(row[0] for row in recorded) == sorted((elaboration, query))
    assert all("elaborated cleanly" not in row[1] for row in recorded)


@pytest.mark.parametrize("stdout", [
    "", "unrecognized output", "'NormalForms.unrequested' does not depend on any axioms",
    pytest.param("'NormalForms.alpha' depends on axioms: [, ]", id="malformed-empty-axiom"),
    pytest.param(ALPHA + "\n'NormalForms.alpha' depends on axioms: [injected]", id="conflicting-duplicate"),
])
def test_success_without_requested_output_stays_source_only(
    modules, database, tmp_path, monkeypatch, stdout,
):
    module = modules["audit"]
    workspace(module, tmp_path, monkeypatch)
    commands(module, monkeypatch, [(0, ""), (0, stdout)])
    metrics = module.audit_lean4_modules(database, "fixture-run")
    assert verdicts(database) == {SOURCE_ONLY: 66}
    assert_coverage(database, metrics)


def test_partial_success_verifies_only_the_observed_requested_theorem(modules, database, tmp_path, monkeypatch):
    module = modules["audit"]
    workspace(module, tmp_path, monkeypatch)
    commands(module, monkeypatch, [(0, ""), (0, ALPHA)])
    metrics = module.audit_lean4_modules(database, "fixture-run")
    assert verdicts(database) == {SOURCE_ONLY: 65, "VERIFIED_FOUNDATIONAL": 1}
    assert_coverage(database, metrics, observed=1, verified=1)


def test_foundational_and_empty_dependencies_are_observed_not_inferred(modules, database, tmp_path, monkeypatch):
    module = modules["audit"]
    workspace(module, tmp_path, monkeypatch)
    commands(module, monkeypatch, [(0, ""), (0, ALPHA + "\n" + BETA)])
    metrics = module.audit_lean4_modules(database, "fixture-run")
    assert verdicts(database) == {SOURCE_ONLY: 64, "VERIFIED_FOUNDATIONAL": 2}
    assert_coverage(database, metrics, observed=2, verified=2)
    assert json.loads(database.execute(
        "SELECT axiom_list FROM lean_theorem_census WHERE declaration_id='lean-normalformscore-alpha'"
    ).fetchone()[0]) == ["propext", "Classical.choice", "Quot.sound"]


@pytest.mark.parametrize("axiom", ["sorryAx", "injected_axiom"])
def test_observed_nonfoundational_dependency_remains_tainted(modules, database, tmp_path, monkeypatch, axiom):
    module = modules["audit"]
    workspace(module, tmp_path, monkeypatch)
    commands(module, monkeypatch, [(0, ""), (0, f"'NormalForms.alpha' depends on axioms: [{axiom}]")])
    metrics = module.audit_lean4_modules(database, "fixture-run")
    assert verdicts(database) == {SOURCE_ONLY: 65, "TAINTED_CUSTOM_AXIOM": 1}
    assert_coverage(database, metrics, observed=1)
    assert database.execute("SELECT COUNT(*) FROM v_tainted_lean_theorems").fetchone()[0] == 1


def test_source_sorry_and_custom_axiom_negatives_are_retained(modules, database, tmp_path, monkeypatch):
    module = modules["audit"]
    lean = workspace(module, tmp_path, monkeypatch)
    (lean / "Source00.lean").write_text("theorem source_0 : True := by sorry\n", encoding="utf-8")
    (lean / "Source01.lean").write_text(
        "axiom injected : True\ntheorem source_1 : True := injected\n", encoding="utf-8",
    )
    commands(module, monkeypatch)
    metrics = module.audit_lean4_modules(database, "fixture-run")
    assert verdicts(database) == {SOURCE_ONLY: 64, "UNPROVEN_SORRY": 1, "TAINTED_CUSTOM_AXIOM": 1}
    assert_coverage(database, metrics)
    assert database.execute("SELECT COUNT(*) FROM v_tainted_lean_theorems").fetchone()[0] == 2


def test_sorry_only_under_research_programs_changes_sorry_count(modules, database, tmp_path, monkeypatch):
    module = modules["audit"]
    lean = workspace(module, tmp_path, monkeypatch)
    commands(module, monkeypatch)
    baseline = module.audit_lean4_modules(database, "fixture-run")
    program = lean / "research_programs" / "demo"
    program.mkdir(parents=True)
    (program / "Open.lean").write_text(
        "-- sorry in a comment is not counted\ntheorem open_goal : True := by sorry\n", encoding="utf-8",
    )
    metrics = module.audit_lean4_modules(database, "fixture-run")
    assert metrics["sorry_count"] == baseline["sorry_count"] + 1
    assert metrics["research_programs_sorry_count"] == 1
    assert metrics["modules_count"] == baseline["modules_count"]


def test_lemma_and_opaque_declarations_are_counted(modules, database, tmp_path, monkeypatch):
    module = modules["audit"]
    lean = workspace(module, tmp_path, monkeypatch)
    commands(module, monkeypatch)
    baseline = module.audit_lean4_modules(database, "fixture-run")
    (lean / "Source00.lean").write_text(
        "theorem source_0 : True := by trivial\nlemma foo : True := by trivial\nopaque bar : Nat\n",
        encoding="utf-8",
    )
    metrics = module.audit_lean4_modules(database, "fixture-run")
    assert metrics["total_declarations"] == baseline["total_declarations"] + 2
    assert metrics["theorems_count"] == baseline["theorems_count"] + 1


@pytest.mark.parametrize("legacy_part", ["table", "view"])
def test_legacy_schema_refuses_before_census_writes(modules, tmp_path, monkeypatch, legacy_part):
    module = modules["audit"]
    workspace(module, tmp_path, monkeypatch)
    commands(module, monkeypatch)
    ddl = modules["production"].SCHEMA_DDL
    replacement = ", 'SOURCE_SCANNED_NO_PRINT_AXIOMS'"
    if legacy_part == "table":
        ddl = ddl.replace(replacement, "", 1)
    else:
        before, view = ddl.split("CREATE VIEW IF NOT EXISTS v_lean_theorems_with_unverified_axioms", 1)
        ddl = before + "CREATE VIEW IF NOT EXISTS v_lean_theorems_with_unverified_axioms" + view.replace(replacement, "", 1)
    with closing(sqlite3.connect(":memory:")) as connection:
        connection.executescript(ddl)
        connection.execute("INSERT INTO lean_declarations VALUES ('retained', 'p', 'Retained.lean', 'kept', 'theorem', 0, '[]', 1)")
        connection.execute("INSERT INTO lean_theorem_census VALUES ('kept', 'retained', 1, 0, '[]', 'UNPROVEN_SORRY')")
        connection.commit()
        before = tuple(connection.iterdump())
        with pytest.raises(RuntimeError, match="Lean evidence schema"):
            module.audit_lean4_modules(connection, "fixture-run")
        assert tuple(connection.iterdump()) == before


@pytest.mark.parametrize("outcomes,verified", [
    pytest.param(None, 0, id="not-run"),
    pytest.param([(0, ""), (0, ALPHA)], 1, id="partial-query"),
    pytest.param([(1, ""), (0, ALPHA + "\n" + BETA)], 0, id="failed-elaboration"),
])
def test_generated_lean_claims_follow_observed_coverage(modules, database, tmp_path, monkeypatch, outcomes, verified):
    module = modules["audit"]
    workspace(module, tmp_path, monkeypatch)
    commands(module, monkeypatch, outcomes)
    metrics = module.audit_lean4_modules(database, "fixture-run")
    module.generate_report_23(
        metrics,
        {"types_count": 0, "fields_count": 0, "classifications": dict.fromkeys(
            ("NONE", "INTENTIONALLY_ABSENT", "REQUIRED_BY_CLAIM", "UNRESOLVED_GAP"), 0,
        ), "catalog": []},
        {"roundtrip_tests_count": 0, "conformance_checks_count": 0, "cargo_parity_exit_code": 1,
         "conformance_results": []}, {}, {},
    )
    report = module.REPORT_23_PATH.read_text(encoding="utf-8")
    assert "66 scanned theorems" in report
    assert f"{66 - verified} without observed #print axioms" in report
    assert f"{verified} VERIFIED_FOUNDATIONAL" in report
    assert "elaborates with zero" not in report
    assert "as checked by `lake env lean`" not in report
    assert "64 Lean modules" not in report
    assert "run `lake build` across all 65" not in report


def test_missing_normal_form_name_records_unresolved_lean_binding(modules, database, tmp_path, monkeypatch):
    module = modules["audit"]
    workspace(module, tmp_path, monkeypatch)
    commands(module, monkeypatch)
    metrics = module.audit_lean4_modules(database, "fixture-run")
    missing = {row["short_name"]: row["status"] for row in metrics["unresolved_lean_bindings"]}
    assert missing["BCNF"] == "UNRESOLVED_LEAN_BINDING"
    assert missing["3NF"] == "UNRESOLVED_LEAN_BINDING"
    assert missing["BQNF"] == "UNRESOLVED_LEAN_BINDING"
    assert database.execute(
        "SELECT COUNT(*) FROM normal_form_laws WHERE lean_theorem_id IS NOT NULL"
    ).fetchone()[0] == 0


def test_live_root_census_does_not_raise_on_module_count(modules, monkeypatch):
    module = modules["audit"]
    monkeypatch.setattr(module, "_find_lake_binary", lambda: None)
    original_rglob = Path.rglob

    def root_without_repo_walk(self, pattern):
        if self == module.REPO_ROOT and pattern == "*.lean":
            return iter(())
        return original_rglob(self, pattern)

    monkeypatch.setattr(Path, "rglob", root_without_repo_walk)
    source = Path(module.__file__).read_text(encoding="utf-8")
    assert "Expected 65 modules" not in source
    with closing(sqlite3.connect(":memory:")) as connection:
        connection.executescript(modules["production"].SCHEMA_DDL)
        connection.execute(
            "INSERT INTO audit_runs VALUES ('fixture-run', '2026-10-21T00:00:00Z', "
            "'fixture-revision', 'development', '{}', 'IN_PROGRESS')"
        )
        metrics = module.audit_lean4_modules(connection, "fixture-run")
        verdicts_seen = {row[0] for row in connection.execute("SELECT DISTINCT verdict FROM lean_theorem_census")}
    assert metrics["modules_count"] > 0
    assert metrics["source_only_theorems_count"] == metrics["theorems_count"]
    assert verdicts_seen == {SOURCE_ONLY}
