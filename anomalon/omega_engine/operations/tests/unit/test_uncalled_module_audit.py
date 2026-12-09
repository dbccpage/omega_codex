"""The uncalled-module detector, with both answers proved reachable.

A detector that only ever reports findings is as useless as one that never
does. Every "is a finding" test below has a sibling proving the same scan
returns clean on the wired case, because a filter whose two outputs never
diverge has lost its meaning silently.
"""

from __future__ import annotations

import pathlib

import pytest

from anomalon.omega_engine.operations.domain.cicd.uncalled_module_audit import (
    UncalledModuleError,
    audit,
    format_report,
)


def tree(root: pathlib.Path, files: dict[str, str]) -> pathlib.Path:
    for name, body in files.items():
        path = root / name
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_text(body, encoding="utf-8")
    return root


# --------------------------------------------------------------------------
# The detector fires
# --------------------------------------------------------------------------


def test_a_module_imported_only_by_its_test_is_reported(tmp_path):
    tree(
        tmp_path,
        {
            "widget.py": "def go():\n    return 1\n",
            "tests/test_widget.py": "from widget import go\n\ndef test_go():\n    assert go()\n",
        },
    )
    report = audit([tmp_path])
    assert len(report.findings) == 1
    assert report.findings[0].stem == "widget"
    assert report.findings[0].test_importers == ("test_widget.py",)


def test_every_test_importer_is_named_not_just_the_first(tmp_path):
    """The report has to be actionable; one name of three is not."""
    tree(
        tmp_path,
        {
            "widget.py": "def go():\n    return 1\n",
            "tests/test_a.py": "from widget import go\n",
            "tests/test_b.py": "from widget import go\n",
        },
    )
    findings = audit([tmp_path]).findings
    assert findings[0].test_importers == ("test_a.py", "test_b.py")


# --------------------------------------------------------------------------
# The detector holds its fire
# --------------------------------------------------------------------------


def test_a_module_with_a_production_caller_is_clean(tmp_path):
    """The positive control. Without it, a scan that flagged everything would pass."""
    tree(
        tmp_path,
        {
            "widget.py": "def go():\n    return 1\n",
            "app.py": "from widget import go\n",
            "tests/test_widget.py": "from widget import go\n",
        },
    )
    report = audit([tmp_path])
    assert report.is_clean
    assert "PASS" in format_report(report)


def test_a_module_with_an_entrypoint_is_not_a_finding(tmp_path):
    """A command is called by a person, not by an import."""
    tree(
        tmp_path,
        {
            "cli.py": 'def main():\n    return 0\n\n\nif __name__ == "__main__":\n    main()\n',
            "tests/test_cli.py": "from cli import main\n",
        },
    )
    assert audit([tmp_path]).is_clean


def test_a_module_nobody_imports_at_all_is_not_a_finding(tmp_path):
    """This detector's subject is 'tested but unwired', not 'unreferenced'.

    A module with no importer whatsoever is a different question -- possibly
    dead code, possibly a plugin loaded by name -- and conflating the two would
    make the report unreadable.
    """
    tree(tmp_path, {"orphan.py": "x = 1\n", "tests/test_other.py": "assert True\n"})
    assert audit([tmp_path]).is_clean


def test_an_init_module_is_not_a_finding(tmp_path):
    tree(
        tmp_path,
        {
            "pkg/__init__.py": "value = 1\n",
            "tests/test_pkg.py": "from pkg import value\n",
        },
    )
    assert audit([tmp_path]).is_clean


# --------------------------------------------------------------------------
# Refusal and denominator
# --------------------------------------------------------------------------


def test_an_empty_tree_is_refused_rather_than_reported_clean(tmp_path):
    """`0 of 0` would read as 'every law is enforced'."""
    with pytest.raises(UncalledModuleError) as excinfo:
        audit([tmp_path / "absent"])
    assert excinfo.value.code == "NO_MODULES_FOUND"


def test_coverage_is_reported_as_a_pair(tmp_path):
    tree(
        tmp_path,
        {
            "widget.py": "def go():\n    return 1\n",
            "app.py": "from widget import go\n",
            "lonely.py": "def f():\n    return 2\n",
            "tests/test_widget.py": "from widget import go\n",
            "tests/test_lonely.py": "from lonely import f\n",
        },
    )
    report = audit([tmp_path])
    unwired, scanned = report.coverage()
    assert (unwired, scanned) == (1, 3)
    assert "1 of 3 importable modules" in format_report(report)


def test_unparseable_source_does_not_abort_the_scan(tmp_path):
    """One broken file must not blind the audit to the rest of the tree."""
    tree(
        tmp_path,
        {
            "broken.py": "def (:\n",
            "widget.py": "def go():\n    return 1\n",
            "tests/test_widget.py": "from widget import go\n",
        },
    )
    report = audit([tmp_path])
    assert [f.stem for f in report.findings] == ["widget"]
