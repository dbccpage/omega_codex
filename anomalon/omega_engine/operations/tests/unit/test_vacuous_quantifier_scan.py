"""The vacuous quantifier scan.

Written after four consecutive sprints each produced a claim that was true
because nothing was examined. This module scans for the mechanically visible
form: `all(...)` over a collection that may be empty.

The scanner is a diagnostic, so most of what matters here is what it does *not*
assert: it never decides that an unguarded site is a defect, because vacuous
truth is sometimes exactly correct.
"""

from __future__ import annotations

import importlib.util
import sys
from pathlib import Path

import pytest

from anomalon.omega_engine.operations.domain.cicd.disk_binding import install_disk_ports
from anomalon.omega_engine.operations.infrastructure.cicd.filesystem_text import (
    FilesystemTextReader,
)

install_disk_ports(reader=FilesystemTextReader())

MODULE_PATH = (
    Path(__file__).resolve().parents[2] / "domain/cicd/vacuous_quantifier_scan.py"
)
SPEC = importlib.util.spec_from_file_location("vacuous_quantifier_scan_test", MODULE_PATH)
if SPEC is None or SPEC.loader is None:
    raise RuntimeError(f"cannot load {MODULE_PATH}")
scan = importlib.util.module_from_spec(SPEC)
sys.modules[SPEC.name] = scan
SPEC.loader.exec_module(scan)

REPO_ROOT = Path(__file__).resolve().parents[5]

UNGUARDED = """
def certify(items):
    return all(x > 0 for x in items)
"""

GUARDED_BY_LEN = """
def certify(items):
    if len(items) == 0:
        raise ValueError("nothing to certify")
    return all(x > 0 for x in items)
"""

GUARDED_BY_TRUTHINESS = """
def certify(items):
    if not items:
        raise ValueError("nothing to certify")
    return all(x > 0 for x in items)
"""


# --------------------------------------------------------------------------
# Detection
# --------------------------------------------------------------------------


def test_an_unguarded_quantifier_is_reported() -> None:
    sites = scan.scan_source("x.py", UNGUARDED)
    assert len(sites) == 1
    assert sites[0].quantifier == "all"
    assert sites[0].function == "certify"
    assert not sites[0].guarded


@pytest.mark.parametrize("source", [GUARDED_BY_LEN, GUARDED_BY_TRUTHINESS])
def test_a_guarded_quantifier_is_recorded_as_guarded(source: str) -> None:
    sites = scan.scan_source("x.py", source)
    assert len(sites) == 1
    assert sites[0].guarded


def test_the_site_carries_its_line_and_function() -> None:
    # "some file has an unguarded quantifier" is not actionable.
    sites = scan.scan_source("pkg/mod.py", UNGUARDED)
    assert sites[0].path == "pkg/mod.py"
    assert sites[0].line == 3
    assert sites[0].function == "certify"


def test_both_quantifiers_are_found() -> None:
    source = "def f(xs):\n    return all(xs) or any(xs)\n"
    found = {site.quantifier for site in scan.scan_source("x.py", source)}
    assert found == {"all", "any"}


def test_a_module_with_no_quantifiers_yields_no_sites() -> None:
    assert scan.scan_source("x.py", "def f():\n    return 1\n") == []


def test_quantifiers_outside_a_function_are_not_reported() -> None:
    # The guard analysis is per-function; a module-level call has no function to
    # analyse, and reporting it as unguarded would be a finding the tool cannot
    # substantiate.
    assert scan.scan_source("x.py", "TOTAL = all([1, 2])\n") == []


def test_unparseable_source_is_refused() -> None:
    with pytest.raises(scan.VacuousScanError) as excinfo:
        scan.scan_source("x.py", "def f(:\n")
    assert excinfo.value.code == "UNPARSEABLE"


# --------------------------------------------------------------------------
# Refusals -- including the one that would be embarrassing to get wrong
# --------------------------------------------------------------------------


def test_an_empty_file_list_is_refused() -> None:
    """The scanner must not commit the error it scans for.

    Reporting that zero of zero modules contain an unguarded quantifier is
    itself a claim true because nothing was examined.
    """
    with pytest.raises(scan.VacuousScanError) as excinfo:
        scan.scan_paths([], REPO_ROOT)
    assert excinfo.value.code == "EMPTY_INVENTORY"


def test_an_unreadable_file_is_refused(tmp_path: Path) -> None:
    with pytest.raises(scan.VacuousScanError) as excinfo:
        scan.scan_paths([tmp_path / "absent.py"], tmp_path)
    assert excinfo.value.code == "UNREADABLE"


# --------------------------------------------------------------------------
# Reporting
# --------------------------------------------------------------------------


def test_the_report_states_the_ratio_not_only_the_failures() -> None:
    sites = scan.scan_source("a.py", UNGUARDED) + scan.scan_source(
        "b.py", GUARDED_BY_LEN
    )
    report = scan.format_report(sites)
    assert "1 of 2 quantifier sites guard emptiness" in report
    assert "AuthorityEffect: None" in report


def test_the_report_refuses_to_call_an_unguarded_site_a_defect() -> None:
    """Vacuous truth is sometimes correct, and the tool must say so.

    `genesis.rs` depends on it: an empty observer context family *must* make
    every pair equivalent. A tool that reported such a site as a bug would be
    wrong, and a tool that pretended to tell the difference would be the
    unfalsifiable instrument this estate keeps finding.
    """
    report = scan.format_report(scan.scan_source("x.py", UNGUARDED))
    assert "question for a reviewer, not a defect" in report


def test_a_fully_guarded_scan_says_so_explicitly() -> None:
    report = scan.format_report(scan.scan_source("x.py", GUARDED_BY_LEN))
    assert "every quantifier site guards its empty case" in report


def test_unguarded_filters_to_the_actionable_sites() -> None:
    sites = scan.scan_source("a.py", UNGUARDED) + scan.scan_source(
        "b.py", GUARDED_BY_LEN
    )
    bare = scan.unguarded(sites)
    assert len(bare) == 1
    assert bare[0].path == "a.py"


# --------------------------------------------------------------------------
# The real tree
# --------------------------------------------------------------------------


def test_the_real_domain_tree_scans_clean_of_errors() -> None:
    """Pointed at the repository, not only at fixtures.

    Sprint 028's lesson: hermetic tests prove the mechanism, and only a test
    aimed at the shipped tree proves the tree. This asserts the scan *runs* over
    real source, not that the count is any particular number -- that count is a
    reviewer's business and will change.
    """
    target = REPO_ROOT / "anomalon/omega_engine/operations" / "domain"
    paths = sorted(target.rglob("*.py"))
    assert paths, "the domain tree has no Python files"

    sites = scan.scan_paths(paths, REPO_ROOT)
    report = scan.format_report(sites)
    assert "AuthorityEffect: None" in report
    for site in sites:
        assert site.line > 0
        assert site.path.endswith(".py")


def test_this_scanner_guards_its_own_quantifiers() -> None:
    """The scanner is subject to its own rule.

    A tool that scans for unguarded quantifiers while containing one would be
    the joke version of this whole finding.
    """
    module = REPO_ROOT / "anomalon/omega_engine/operations" / "domain" / "cicd" / (
        "vacuous_quantifier_scan.py"
    )
    sites = scan.scan_paths([module], REPO_ROOT)
    assert scan.unguarded(sites) == []
