"""The census-literal detector, held to the law it exists to enforce.

Every absence assertion below is paired with a positive control proving the
query finds the thing when it is present -- the rule sprint 019 put into the
shared law after writing two queries for one question that were wrong in
opposite directions. A detector that reported nothing would satisfy every
"no false positive" test ever written, so those tests are worthless alone.
"""

from __future__ import annotations

import pathlib

import pytest

from anomalon.omega_engine.operations.domain.cicd.stale_census_audit import (
    CENSUS_FLOOR,
    StaleCensusError,
    audit,
    finding_key,
    format_report,
    load_baseline,
    ratchet,
    scan_file,
)

REPO_ROOT = pathlib.Path(__file__).resolve().parents[3]


def write(tmp_path: pathlib.Path, body: str) -> pathlib.Path:
    path = tmp_path / "test_probe.py"
    path.write_text(body, encoding="utf-8")
    return path


# --------------------------------------------------------------------------
# The detector fires -- positive controls
# --------------------------------------------------------------------------


def test_a_corpus_reader_compared_to_a_literal_is_found(tmp_path):
    path = write(tmp_path, "def test_x():\n    assert len(load_garden()) == 110\n")
    findings, examined = scan_file(path)
    assert examined == 1
    assert len(findings) == 1
    assert findings[0].literal == 110
    assert findings[0].test == "test_x"
    assert findings[0].line == 2


def test_the_literal_is_found_on_either_side_of_the_comparison(tmp_path):
    """`110 == len(...)` is the same defect written backwards."""
    path = write(tmp_path, "def test_x():\n    assert 110 == len(load_garden())\n")
    findings, _ = scan_file(path)
    assert len(findings) == 1
    assert findings[0].literal == 110


def test_a_count_carried_on_a_result_object_is_found(tmp_path):
    """The `result.total_skills == 142` shape, which reads no call at all."""
    path = write(tmp_path, "def test_x():\n    assert result.total_skills == 142\n")
    findings, _ = scan_file(path)
    assert len(findings) == 1
    assert findings[0].source == "...total_skills"


def test_the_enclosing_test_is_named_so_a_finding_can_be_run(tmp_path):
    body = (
        "def test_first():\n    assert True\n\n\n"
        "def test_second():\n    assert len(skill_packages()) == 692\n"
    )
    findings, _ = scan_file(write(tmp_path, body))
    assert len(findings) == 1
    assert findings[0].test == "test_second"


# --------------------------------------------------------------------------
# The detector holds its fire -- negative controls
# --------------------------------------------------------------------------


def test_a_fixture_literal_is_not_a_finding(tmp_path):
    """The law asks for exact assertions on fixtures. This must not punish them."""
    path = write(tmp_path, "def test_x():\n    assert len(parsed) == 3\n")
    findings, examined = scan_file(path)
    assert examined == 1, "the comparison must be examined, not skipped"
    assert findings == []


def test_a_small_corpus_count_is_below_the_floor(tmp_path):
    """A corpus reader compared to a single digit is a fixture, not a census."""
    path = write(tmp_path, "def test_x():\n    assert len(load_garden()) == 3\n")
    findings, _ = scan_file(path)
    assert findings == []


def test_the_floor_is_inclusive_and_one_below_it_is_not(tmp_path):
    """Pins the boundary, so moving `CENSUS_FLOOR` is a visible decision.

    Both sides are asserted. A test of the floor that only checked the flagged
    side would pass if the threshold were lowered to zero, which would turn
    every correct fixture assertion in the estate into a finding.
    """
    at_floor = write(
        tmp_path, f"def test_x():\n    assert len(load_garden()) == {CENSUS_FLOOR}\n"
    )
    assert len(scan_file(at_floor)[0]) == 1, "a value at the floor is a finding"

    below = tmp_path / "below"
    below.mkdir()
    just_under = below / "test_probe.py"
    just_under.write_text(
        f"def test_x():\n    assert len(load_garden()) == {CENSUS_FLOOR - 1}\n",
        encoding="utf-8",
    )
    assert scan_file(just_under)[0] == [], "a value below the floor is not"


def test_an_unrelated_call_compared_to_a_literal_is_not_a_finding(tmp_path):
    """`len(response.items) == 400` is not a repository measurement."""
    path = write(tmp_path, "def test_x():\n    assert len(fetch_rows()) == 400\n")
    findings, _ = scan_file(path)
    assert findings == []


def test_a_boolean_is_not_an_integer_census(tmp_path):
    """`True == 1` in Python; a bool must not be read as a count."""
    path = write(tmp_path, "def test_x():\n    assert result.skills == True\n")
    findings, _ = scan_file(path)
    assert findings == []


def test_an_inequality_is_not_examined(tmp_path):
    """`>=` is the weak-bound defect, which is a different law and a different tool."""
    path = write(tmp_path, "def test_x():\n    assert len(load_garden()) >= 110\n")
    findings, examined = scan_file(path)
    assert examined == 0
    assert findings == []


# --------------------------------------------------------------------------
# Refusal, and the denominator
# --------------------------------------------------------------------------


def test_an_empty_subject_is_refused_not_reported_clean(tmp_path):
    """`0 of 0` is the most dangerous green there is."""
    with pytest.raises(StaleCensusError) as excinfo:
        audit([tmp_path / "nothing-here"])
    assert excinfo.value.code == "NO_TESTS_FOUND"


def test_unparseable_source_is_refused_with_its_own_code(tmp_path):
    path = write(tmp_path, "def test_x(:\n")
    with pytest.raises(StaleCensusError) as excinfo:
        scan_file(path)
    assert excinfo.value.code == "UNPARSEABLE"


def test_the_report_carries_its_denominator(tmp_path):
    """A finding count nobody can size is the budget gate printing PASS over five."""
    body = (
        "def test_x():\n"
        "    assert len(load_garden()) == 110\n"
        "    assert len(parsed) == 3\n"
    )
    write(tmp_path, body)
    report = audit([tmp_path])
    assert len(report.findings) == 1
    assert report.examined == 2, "both comparisons examined, one reported"
    assert report.files == 1
    text = format_report(report)
    assert "2 equality comparisons" in text
    assert "1 census literals" in text


def test_a_clean_corpus_reports_clean_and_says_so(tmp_path):
    """The detector must be able to return the other answer."""
    write(tmp_path, "def test_x():\n    assert len(parsed) == 3\n")
    report = audit([tmp_path])
    assert report.is_clean
    assert "PASS" in format_report(report)
    assert "AuthorityEffect: None" in format_report(report)


# --------------------------------------------------------------------------
# The shrink-only ratchet
# --------------------------------------------------------------------------


def test_a_finding_absent_from_the_baseline_is_new(tmp_path):
    write(tmp_path, "def test_x():\n    assert len(load_garden()) == 110\n")
    report = audit([tmp_path])
    new, known = ratchet(report, frozenset(), tmp_path)
    assert len(new) == 1 and known == ()


def test_a_finding_recorded_in_the_baseline_is_known(tmp_path):
    write(tmp_path, "def test_x():\n    assert len(load_garden()) == 110\n")
    report = audit([tmp_path])
    baseline = frozenset({finding_key(report.findings[0], tmp_path)})
    new, known = ratchet(report, baseline, tmp_path)
    assert new == () and len(known) == 1


def test_bumping_the_literal_does_not_clear_the_entry(tmp_path):
    """The key ignores the literal's value, deliberately.

    Updating `110` to `112` is the repair this detector argues against. If the
    key included the value, that edit would read as "old finding gone, new
    finding appeared" -- the gate would fail on a change and then pass once the
    baseline was regenerated, rewarding exactly the wrong move.
    """
    first = write(tmp_path, "def test_x():\n    assert len(load_garden()) == 110\n")
    before = scan_file(first)[0][0]
    first.write_text(
        "def test_x():\n    assert len(load_garden()) == 112\n", encoding="utf-8"
    )
    after = scan_file(first)[0][0]
    assert before.literal != after.literal
    assert finding_key(before, tmp_path) == finding_key(after, tmp_path)


def test_moving_the_literal_to_another_test_is_a_new_finding(tmp_path):
    """The key is location-sensitive, so the ratchet cannot be dodged by moving."""
    a = write(tmp_path, "def test_first():\n    assert len(load_garden()) == 110\n")
    original = scan_file(a)[0][0]
    a.write_text(
        "def test_second():\n    assert len(load_garden()) == 110\n", encoding="utf-8"
    )
    moved = scan_file(a)[0][0]
    assert finding_key(original, tmp_path) != finding_key(moved, tmp_path)


def test_a_missing_baseline_file_is_empty_not_an_error(tmp_path):
    assert load_baseline(tmp_path / "absent.txt") == frozenset()


def test_the_baseline_ignores_comments_and_blank_lines(tmp_path):
    path = tmp_path / "baseline.txt"
    path.write_text("# a comment\n\n  \nreal/key::test_x::len(foo)\n", encoding="utf-8")
    assert load_baseline(path) == frozenset({"real/key::test_x::len(foo)"})


def test_a_shrinking_baseline_is_accepted_silently(tmp_path):
    """Repairing a literal must not fail the gate for 'the baseline is stale'."""
    write(tmp_path, "def test_x():\n    assert len(parsed) == 3\n")
    report = audit([tmp_path])
    new, known = ratchet(report, frozenset({"some/repaired/entry::t::len(x)"}), tmp_path)
    assert new == () and known == ()


# --------------------------------------------------------------------------
# The estate, not a fixture
# --------------------------------------------------------------------------


def test_the_repaired_suites_no_longer_carry_a_census_literal():
    """The three suites this detector was written from must now be clean.

    They were red on `origin/main` for twenty-five sprints. If a later change
    reintroduces a literal into any of them, this fails and names the file.
    """
    repaired = (
        REPO_ROOT / "anomalon/omega_engine/operads" / "tests" / "unit" / "test_planar_slot_laws.py",
        REPO_ROOT
        / "anomalon/omega_engine/operations"
        / "tests"
        / "packaging"
        / "test_oewas_002_partition_and_receipt.py",
        REPO_ROOT
        / "omega_engine_governance"
        / "tests"
        / "actor_corpus"
        / "test_actor_skill_binding_integrity.py",
    )
    for path in repaired:
        assert path.is_file(), f"{path} moved; this test's subject is gone"
        findings, examined = scan_file(path)
        assert examined > 0, f"{path.name}: no comparisons examined, scan is vacuous"
        assert not findings, f"{path.name} carries a census literal again: {findings}"
