"""Every test removed with the pilot corpus has a recorded disposition.

AuthorityEffect: None. Review finding 4 on #1621: a removed control must name
where it went (and whether it ran there), that its feature was retired, or that
it is still owed and on whose decision. This test checks the record's shape and
its agreement with the tree and with PILOT_CORPUS_RETIRED.md; it does not run
the successors.
"""

from __future__ import annotations

import ast
import json
import re
import subprocess
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
RECORD = ROOT / "omega_engine_pfp" / "RETIRED_TESTS.json"
DECISIONS = ROOT / "omega_engine_pfp" / "PILOT_CORPUS_RETIRED.md"
DISPOSITIONS = {
    "moved_and_runnable",
    "moved_not_green_here",
    "replaced_in_place",
    "retired_with_feature",
    "still_owed",
}


def _record() -> dict:
    return json.loads(RECORD.read_text(encoding="utf-8"))


def _functions(path: Path) -> set[str]:
    tree = ast.parse(path.read_text(encoding="utf-8"))
    return {n.name for n in ast.walk(tree) if isinstance(n, (ast.FunctionDef, ast.AsyncFunctionDef))}


def test_every_entry_has_a_known_disposition_and_its_evidence() -> None:
    record = _record()
    assert record["schema"] == "omega.retired-tests.v1"
    assert set(record["dispositions"]) == DISPOSITIONS
    for entry in record["entries"]:
        disposition = entry["disposition"]
        assert disposition in DISPOSITIONS, entry["path"]
        if disposition.startswith("moved_"):
            destination = entry["destination"]
            assert destination["repo"] and destination["path"] and destination["invocation"], entry["path"]
            assert re.fullmatch(r"[0-9a-f]{40}", destination["commit"]), entry["path"]
        else:
            assert entry["destination"] is None, entry["path"]
        if disposition == "moved_and_runnable":
            result = entry["destination"]["local_result"]
            assert result is None or set(result) == {"passed"}, entry["path"]
        else:
            assert entry["decision"], f"{entry['path']}: {disposition} needs a decision"


def test_removed_files_are_gone_and_removed_functions_are_absent() -> None:
    for entry in _record()["entries"]:
        path = ROOT / entry["path"]
        if entry["kind"] == "file":
            assert not path.exists(), entry["path"]
        else:
            assert entry["kind"] == "functions"
            present = _functions(path)
            assert entry["names"] or entry.get("named_in_note_and_kept"), entry["path"]
            assert not set(entry["names"]) & present, entry["path"]
            assert set(entry.get("successor", [])) <= present, entry["path"]
            if entry["disposition"] == "replaced_in_place":
                assert entry.get("successor"), f"{entry['path']}: replaced_in_place names no successor"
            assert set(entry.get("named_in_note_and_kept", [])) <= present, entry["path"]


def test_record_and_decision_document_name_the_same_files() -> None:
    text = DECISIONS.read_text(encoding="utf-8")
    listed = set(re.findall(r"^- `([^`]+\.py)`$", text, flags=re.MULTILINE))
    listed |= set(re.findall(r"^- `(omega_engine_pfp/tests/protocol/[^`]+\.py)` loaded", text, flags=re.MULTILINE))
    modules = set(re.findall(r"^- `([^`]+/infrastructure/[^`]+\.py)`$", text, flags=re.MULTILINE))
    recorded = {e["path"] for e in _record()["entries"] if e["kind"] == "file"}
    assert recorded == listed - modules
    functions = set(re.findall(r"^- `([^`]+\.py)`: ", text, flags=re.MULTILINE))
    assert functions == {e["path"] for e in _record()["entries"] if e["kind"] == "functions"}


def test_counts_match_the_entries() -> None:
    record = _record()
    entries = record["entries"]
    counts = record["counts"]
    assert counts["test_functions_in_removed_files"] == sum(e.get("tests_at_base", 0) for e in entries)
    assert counts["test_functions_removed_from_retained_files"] == sum(len(e.get("names", [])) for e in entries)
    by = {}
    for entry in entries:
        by[entry["disposition"]] = by.get(entry["disposition"], 0) + 1
    assert counts["entries_by_disposition"] == dict(sorted(by.items()))


# Completeness: the entries must match what was actually removed since the base.
# The population is computed from git, independently of the record, so a test
# deleted without a ledger entry fails here (re-review finding 2 on #1621).


def _git(repo: Path, *args: str) -> str:
    return subprocess.run(["git", *args], cwd=repo, capture_output=True, text=True, check=True).stdout


def _is_test_path(path: str) -> bool:
    parts = path.split("/")
    name = parts[-1]
    return path.endswith(".py") and (name.startswith("test_") or name.endswith("_test.py") or "tests" in parts)


def _test_names(source: str, where: str) -> set[str]:
    try:
        tree = ast.parse(source)
    except SyntaxError as error:
        raise AssertionError(f"{where} does not parse, so its tests cannot be counted: {error}") from error
    return {
        n.name
        for n in ast.walk(tree)
        if isinstance(n, (ast.FunctionDef, ast.AsyncFunctionDef)) and n.name.startswith("test")
    }


def removed_since(repo: Path, base: str) -> tuple[set[str], dict[str, set[str]]]:
    """Test files deleted, and test functions removed from retained test files, base..HEAD."""
    try:
        _git(repo, "cat-file", "-e", f"{base}^{{commit}}")
    except subprocess.CalledProcessError as error:
        raise AssertionError(
            f"base commit {base} is not in this clone, so the removals cannot be computed; "
            "fetch it (a blobless fetch is enough) rather than skipping this check"
        ) from error

    def changed(kind: str) -> list[str]:
        out = _git(repo, "diff", "--no-renames", "--name-only", f"--diff-filter={kind}", base, "HEAD")
        return sorted(p for p in out.splitlines() if _is_test_path(p))

    deleted = set(changed("D"))
    functions: dict[str, set[str]] = {}
    for path in changed("M"):
        before = _test_names(_git(repo, "show", f"{base}:{path}"), f"{base}:{path}")
        after = _test_names(_git(repo, "show", f"HEAD:{path}"), f"HEAD:{path}")
        if before - after:
            functions[path] = before - after
    return deleted, functions


def ledger_gaps(record: dict, deleted: set[str], functions: dict[str, set[str]]) -> list[str]:
    """Every difference between the record and the computed removals, both ways."""
    gaps: list[str] = []
    files = {e["path"] for e in record["entries"] if e["kind"] == "file"}
    gaps += [f"deleted without a ledger entry: {p}" for p in sorted(deleted - files)]
    gaps += [f"ledger entry for a file that was not deleted: {p}" for p in sorted(files - deleted)]
    named: dict[str, set[str]] = {}
    for entry in record["entries"]:
        if entry["kind"] == "functions":
            named.setdefault(entry["path"], set()).update(entry["names"])
    for path in sorted(set(functions) | set(named)):
        actual, recorded = functions.get(path, set()), named.get(path, set())
        gaps += [f"removed without a ledger entry: {path}::{n}" for n in sorted(actual - recorded)]
        gaps += [f"ledger names a test that was not removed: {path}::{n}" for n in sorted(recorded - actual)]
    return gaps


def test_the_record_matches_every_removal_since_the_base_commit() -> None:
    record = _record()
    deleted, functions = removed_since(ROOT, record["base_commit"])
    assert ledger_gaps(record, deleted, functions) == []


def _commit_all(repo: Path, message: str) -> str:
    _git(repo, "add", "-A")
    _git(repo, "-c", "user.email=ledger@example.invalid", "-c", "user.name=ledger", "commit", "-q", "-m", message)
    return _git(repo, "rev-parse", "HEAD").strip()


def test_deleting_a_retained_security_test_without_an_entry_fails(tmp_path: Path) -> None:
    """Recurrence test: a control that disappears unrecorded is a gap, not a pass."""
    _git(tmp_path, "init", "-q")
    tests = tmp_path / "pkg" / "tests"
    tests.mkdir(parents=True)
    (tests / "test_security.py").write_text(
        "def test_refuses_forged_receipt():\n    pass\n\n\ndef test_refuses_replay():\n    pass\n",
        encoding="utf-8",
    )
    (tests / "test_retired.py").write_text("def test_old():\n    pass\n", encoding="utf-8")
    base = _commit_all(tmp_path, "base")
    (tests / "test_security.py").write_text("def test_refuses_replay():\n    pass\n", encoding="utf-8")
    (tests / "test_retired.py").unlink()
    _commit_all(tmp_path, "remove")

    deleted, functions = removed_since(tmp_path, base)
    record = {"entries": [{"path": "pkg/tests/test_retired.py", "kind": "file"}]}
    assert ledger_gaps(record, deleted, functions) == [
        "removed without a ledger entry: pkg/tests/test_security.py::test_refuses_forged_receipt"
    ]
    record["entries"].append(
        {"path": "pkg/tests/test_security.py", "kind": "functions", "names": ["test_refuses_forged_receipt"]}
    )
    assert ledger_gaps(record, deleted, functions) == []
    unrecorded_file = {"entries": record["entries"][1:]}
    assert ledger_gaps(unrecorded_file, deleted, functions) == [
        "deleted without a ledger entry: pkg/tests/test_retired.py"
    ]


# The headline counts are computed from git and base-commit source, not from the
# entries, so a figure edited by hand fails (third review, finding 4, on #1621).
METRIC_DEFINITIONS = {
    "test_bearing_files_removed": "deleted test-path files that define at least one test function at base",
    "files_removed_without_tests": "deleted test-path files that define no test function at base (helpers)",
    "test_functions_in_removed_files": "test functions defined at base in the deleted test-path files",
    "test_functions_removed_from_retained_files": "test functions at base missing at HEAD in kept test files",
}


def computed_metrics(repo: Path, base: str, deleted: set[str], functions: dict[str, set[str]]) -> dict[str, int]:
    per_file = {path: len(_test_names(_git(repo, "show", f"{base}:{path}"), f"{base}:{path}")) for path in deleted}
    return {
        "test_bearing_files_removed": sum(1 for n in per_file.values() if n),
        "files_removed_without_tests": sum(1 for n in per_file.values() if not n),
        "test_functions_in_removed_files": sum(per_file.values()),
        "test_functions_removed_from_retained_files": sum(len(names) for names in functions.values()),
    }


def metric_gaps(counts: dict, computed: dict[str, int]) -> list[str]:
    gaps = [f"{key}: ledger says {counts.get(key)!r}, computed {value}" for key, value in computed.items()
            if counts.get(key) != value]
    gaps += [f"{key}: ledger figure has no computed definition" for key in counts
             if key not in computed and key != "entries_by_disposition"]
    return gaps


def test_the_headline_counts_are_recomputed_from_base_source() -> None:
    record = _record()
    deleted, functions = removed_since(ROOT, record["base_commit"])
    assert set(METRIC_DEFINITIONS) == set(computed_metrics(ROOT, record["base_commit"], set(), {}))
    assert metric_gaps(record["counts"], computed_metrics(ROOT, record["base_commit"], deleted, functions)) == []


def test_a_count_changed_without_changing_the_entries_fails(tmp_path: Path) -> None:
    """Recurrence test: a hand-edited headline figure is caught, and so is an undefined one."""
    _git(tmp_path, "init", "-q")
    tests = tmp_path / "pkg" / "tests"
    tests.mkdir(parents=True)
    (tests / "test_a.py").write_text("def test_one():\n    pass\n\n\ndef test_two():\n    pass\n", encoding="utf-8")
    (tests / "helpers.py").write_text("def make():\n    return 1\n", encoding="utf-8")
    (tests / "test_kept.py").write_text("def test_kept():\n    pass\n\n\ndef test_gone():\n    pass\n",
                                        encoding="utf-8")
    base = _commit_all(tmp_path, "base")
    (tests / "test_a.py").unlink()
    (tests / "helpers.py").unlink()
    (tests / "test_kept.py").write_text("def test_kept():\n    pass\n", encoding="utf-8")
    _commit_all(tmp_path, "remove")

    deleted, functions = removed_since(tmp_path, base)
    computed = computed_metrics(tmp_path, base, deleted, functions)
    assert computed == {"test_bearing_files_removed": 1, "files_removed_without_tests": 1,
                        "test_functions_in_removed_files": 2, "test_functions_removed_from_retained_files": 1}
    assert metric_gaps(dict(computed), computed) == []
    assert metric_gaps({**computed, "test_bearing_files_removed": 2}, computed) == [
        "test_bearing_files_removed: ledger says 2, computed 1"
    ]
    assert metric_gaps({**computed, "test_files_removed": 2}, computed) == [
        "test_files_removed: ledger figure has no computed definition"
    ]
