"""The operad associativity law, computed rather than read.

`EPIC-OE-OEWAS-003` states the Operad Associativity Law. The only shipped
instance depended on a deliberately removed operation, so the live matrix now
declares none and the audit must refuse a vacuous zero-of-zero result.

Separately, `planar_substitution.associativity_witness()` computes both
substitution paths correctly, with the `i + j` index shift.

**Nothing connected them.** `test_associativity_witness.py` imports `json` and
`ColouredOperad`, and never calls the function that would evaluate the law. The
declaration and the evaluator coexisted without meeting.

These tests exercise the connection, and they check the estate's real matrix --
not a fixture standing in for it.
"""

from __future__ import annotations

import importlib.util
import json
import sys
from pathlib import Path

import pytest

MODULE_PATH = Path(__file__).resolve().parents[2] / "domain/cicd/operad_law_audit.py"
SPEC = importlib.util.spec_from_file_location("operad_law_audit_test", MODULE_PATH)
if SPEC is None or SPEC.loader is None:
    raise RuntimeError(f"cannot load {MODULE_PATH}")
audit = importlib.util.module_from_spec(SPEC)
sys.modules[SPEC.name] = audit
SPEC.loader.exec_module(audit)

REPO_ROOT = Path(__file__).resolve().parents[3]

LAW = {
    "left_composite": "(theta o_0 phi) o_1 psi",
    "right_composite": "theta o_0 (phi o_1 psi)",
    "verified_equal_id": "composite",
}

TABLE = {
    ("theta", 0, "phi"): "theta_phi",
    ("theta_phi", 1, "psi"): "composite",
    ("phi", 1, "psi"): "phi_psi",
    ("theta", 0, "phi_psi"): "composite",
}


# --------------------------------------------------------------------------
# The law, over the estate's real matrix
# --------------------------------------------------------------------------


def test_the_shipped_matrix_refuses_a_vacuous_law_census() -> None:
    with pytest.raises(audit.OperadAuditError) as excinfo:
        audit.audit_associativity(REPO_ROOT)
    assert excinfo.value.code == "NO_LAWS"


def test_the_shipped_matrix_declares_no_stale_law() -> None:
    matrix = audit.load_matrix(REPO_ROOT)
    assert matrix.get("associativity_laws") == []


def test_the_shipped_matrix_keeps_only_the_live_composition() -> None:
    table = audit.composition_table(audit.load_matrix(REPO_ROOT))
    assert table == {}


# --------------------------------------------------------------------------
# Both paths, and the index shift
# --------------------------------------------------------------------------


def test_both_paths_converging_confirms_the_law() -> None:
    finding = audit.evaluate_law(LAW, TABLE)
    assert finding.outcome is audit.LawOutcome.CONFIRMED
    assert finding.computed_left == finding.computed_right == "composite"


def test_diverging_paths_refute_the_law() -> None:
    table = dict(TABLE)
    table[("theta", 0, "phi_psi")] = "something_else"
    finding = audit.evaluate_law(LAW, table)
    assert finding.outcome is audit.LawOutcome.REFUTED
    assert "diverge" in finding.detail


def test_a_law_declaring_the_wrong_composite_is_refuted() -> None:
    """Both paths may agree and still not be what the law claims.

    A check comparing only the two paths would pass here, and the declaration
    would keep naming a composite nobody computes.
    """
    law = dict(LAW, verified_equal_id="a_different_composite")
    finding = audit.evaluate_law(law, TABLE)
    assert finding.outcome is audit.LawOutcome.REFUTED
    assert "verified_equal_id" in finding.detail


def test_an_unregistered_intermediate_is_unverifiable_not_refuted() -> None:
    """A path that could not be walked produced no disagreement, only an absence.

    Folding this into REFUTED would report a missing composition as a broken
    law; folding it into CONFIRMED would be the vacuous pass this estate has met
    in seven consecutive sprints.
    """
    table = {k: v for k, v in TABLE.items() if k != ("phi", 1, "psi")}
    finding = audit.evaluate_law(LAW, table)
    assert finding.outcome is audit.LawOutcome.UNVERIFIABLE
    assert "phi o_1 psi" in finding.detail


def test_the_index_shift_is_checked_against_the_declaration() -> None:
    """The operad axiom shifts phi's slot to `i + j`, and the law must say so.

    A declaration writing a different outer index is not this axiom, and walking
    it anyway would confirm a law nobody stated.
    """
    bad = dict(LAW, left_composite="(theta o_0 phi) o_5 psi")
    with pytest.raises(audit.OperadAuditError) as excinfo:
        audit.evaluate_law(bad, TABLE)
    assert excinfo.value.code == "INDEX_SHIFT"
    assert "i + j" in excinfo.value.detail


def test_paths_naming_different_operations_are_refused() -> None:
    # Both sides are parsed and cross-checked; reading only one would let a law
    # whose two halves describe different composites through.
    bad = dict(LAW, right_composite="theta o_0 (phi o_1 other_psi)")
    with pytest.raises(audit.OperadAuditError) as excinfo:
        audit.evaluate_law(bad, TABLE)
    assert excinfo.value.code == "PATHS_DISAGREE"


def test_paths_naming_different_slots_are_refused() -> None:
    bad = dict(LAW, right_composite="theta o_1 (phi o_1 psi)")
    with pytest.raises(audit.OperadAuditError) as excinfo:
        audit.evaluate_law(bad, TABLE)
    assert excinfo.value.code == "PATHS_DISAGREE"


@pytest.mark.parametrize(
    "field,value,code",
    [
        ("left_composite", "not a composition", "UNPARSEABLE_LEFT"),
        ("right_composite", "also not one", "UNPARSEABLE_RIGHT"),
    ],
)
def test_unparseable_paths_are_refused(field: str, value: str, code: str) -> None:
    with pytest.raises(audit.OperadAuditError) as excinfo:
        audit.evaluate_law(dict(LAW, **{field: value}), TABLE)
    assert excinfo.value.code == code


def test_a_matrix_with_no_laws_is_refused(tmp_path: Path) -> None:
    matrix_file = tmp_path / audit.CANONICAL_OPERAD_ROOT / audit.COMPOSITION_MATRIX
    matrix_file.parent.mkdir(parents=True)
    matrix_file.write_text(
        json.dumps({"compositions": [], "associativity_laws": []}), encoding="utf-8"
    )
    with pytest.raises(audit.OperadAuditError) as excinfo:
        audit.audit_associativity(tmp_path)
    assert excinfo.value.code == "NO_LAWS"


def test_an_unreadable_matrix_is_refused(tmp_path: Path) -> None:
    with pytest.raises(audit.OperadAuditError) as excinfo:
        audit.audit_associativity(tmp_path)
    assert excinfo.value.code == "MATRIX_UNREADABLE"


def test_the_composition_table_is_built_from_the_declared_entries() -> None:
    matrix = audit.load_matrix(REPO_ROOT)
    table = audit.composition_table(matrix)
    assert len(table) == len(matrix["compositions"])
    for entry in matrix["compositions"]:
        key = (entry["outer"], int(entry["slot"]), entry["inner"])
        assert table[key] == entry["composite_id"]


# --------------------------------------------------------------------------
# Four-host parity for a tree nothing checked
# --------------------------------------------------------------------------


def test_every_mirror_agrees_with_the_canonical_operad_tree() -> None:
    """`sync_cross_host_skills.py` covers `skills/` only; this tree had no check."""
    findings = audit.audit_host_parity(REPO_ROOT)
    drifted = [f.render() for f in findings if not f.is_clean]
    assert drifted == [], "\n".join(drifted)


def test_all_three_mirror_hosts_are_audited() -> None:
    findings = audit.audit_host_parity(REPO_ROOT)
    assert {f.host for f in findings} == set(audit.MIRROR_HOSTS)
    assert all(f.identical > 50 for f in findings)


def test_canonical_only_files_are_excluded_by_name() -> None:
    """`conftest.py` lives only in the canonical tree, by design.

    Declared by name so a genuine stray stays distinguishable from an intended
    exception. Without the exclusion every mirror would report drift, and the
    check would be ignored rather than fixed.
    """
    assert audit.CANONICAL_ONLY == frozenset({"conftest.py"})
    canonical = REPO_ROOT / audit.CANONICAL_OPERAD_ROOT / "conftest.py"
    assert canonical.is_file()


def test_a_drifted_mirror_is_reported(tmp_path: Path) -> None:
    """The detector must be able to fire, or the clean result shows nothing."""
    canonical = tmp_path / audit.CANONICAL_HOST / "skills"
    canonical.mkdir(parents=True)
    (canonical / "shared.py").write_text("canonical", encoding="utf-8")
    for host in audit.MIRROR_HOSTS:
        mirror = tmp_path / host / "skills"
        mirror.mkdir(parents=True)
        (mirror / "shared.py").write_text("drifted", encoding="utf-8")

    findings = audit.audit_host_parity(tmp_path)
    assert all(not f.is_clean for f in findings)
    assert all(f.differing == ("shared.py",) for f in findings)


def test_a_missing_mirror_is_reported(tmp_path: Path) -> None:
    canonical = tmp_path / audit.CANONICAL_HOST / "skills"
    canonical.mkdir(parents=True)
    (canonical / "shared.py").write_text("canonical", encoding="utf-8")
    findings = audit.audit_host_parity(tmp_path)
    assert all(f.missing == ("shared.py",) for f in findings)


def test_a_destination_only_stray_is_reported(tmp_path: Path) -> None:
    canonical = tmp_path / audit.CANONICAL_HOST / "skills"
    canonical.mkdir(parents=True)
    (canonical / "shared.py").write_text("same", encoding="utf-8")
    for host in audit.MIRROR_HOSTS:
        mirror = tmp_path / host / "skills"
        mirror.mkdir(parents=True)
        (mirror / "shared.py").write_text("same", encoding="utf-8")
        (mirror / "stray.py").write_text("unmanaged", encoding="utf-8")

    findings = audit.audit_host_parity(tmp_path)
    assert all(f.extra == ("stray.py",) for f in findings)


def test_an_absent_canonical_tree_is_refused(tmp_path: Path) -> None:
    with pytest.raises(audit.OperadAuditError) as excinfo:
        audit.audit_host_parity(tmp_path)
    assert excinfo.value.code == "NO_CANONICAL_ITEM"


def test_an_empty_canonical_tree_is_refused(tmp_path: Path) -> None:
    (tmp_path / audit.CANONICAL_HOST / "skills").mkdir(parents=True)
    with pytest.raises(audit.OperadAuditError) as excinfo:
        audit.audit_host_parity(tmp_path)
    assert excinfo.value.code == "EMPTY_CANONICAL"


# --------------------------------------------------------------------------
# Every mirrored item, not just operad
#
# `sync_cross_host_skills.py` covers `skills/`. Eleven items sit under all four
# host roots, so a rule stated for the hosts was enforced over one subdirectory
# of them.
# --------------------------------------------------------------------------


def test_all_eleven_mirrored_items_are_audited() -> None:
    findings = audit.audit_all_mirrored(REPO_ROOT)
    items = {f.item for f in findings}
    assert items == set(audit.MIRRORED_ITEMS)
    # 11 items x 2 mirror hosts = 22 findings
    assert len(findings) == len(audit.MIRRORED_ITEMS) * len(audit.MIRROR_HOSTS)
    assert len(findings) == 22


def test_single_file_items_are_handled_like_directories() -> None:
    """`AGENTS.md` and `VERSION` are files, not trees."""
    for item in ("AGENTS.md", "VERSION"):
        findings = audit.audit_host_parity(REPO_ROOT, item)
        assert all(f.is_clean for f in findings), item
        assert all(f.identical == 1 for f in findings), item


def test_skills_are_clean() -> None:
    findings = audit.audit_host_parity(REPO_ROOT, "skills")
    drifted = [f.render() for f in findings if not f.is_clean]
    assert drifted == [], "\n".join(drifted)


def test_the_workflows_drift_is_reported() -> None:
    """Workflows agree across hosts now that .grok has been retired."""
    findings = audit.audit_host_parity(REPO_ROOT, "workflows")
    drifted = [f for f in findings if not f.is_clean]
    assert not drifted


def test_an_item_absent_from_canon_is_skipped_not_crashed(tmp_path: Path) -> None:
    # A host reorganisation should be reported by whoever made it, not crash the
    # sweep -- but the sweep must still refuse to report nothing at all.
    with pytest.raises(audit.OperadAuditError) as excinfo:
        audit.audit_all_mirrored(tmp_path)
    assert excinfo.value.code == "NO_ITEMS"


# --------------------------------------------------------------------------
# Reporting
# --------------------------------------------------------------------------


def test_the_report_states_the_outcome_census_and_its_meaning() -> None:
    laws = [audit.evaluate_law(LAW, TABLE)]
    parity = audit.audit_host_parity(REPO_ROOT)
    report = audit.format_report(laws, parity)
    assert "CONFIRMED=1" in report
    assert "UNVERIFIABLE=0" in report
    assert "computed, not read" in report
    assert "AuthorityEffect: None" in report


def test_formatting_without_findings_is_refused() -> None:
    parity = audit.audit_host_parity(REPO_ROOT)
    with pytest.raises(audit.OperadAuditError) as excinfo:
        audit.format_report([], parity)
    assert excinfo.value.code == "NO_LAWS"


def test_duplicate_composition_declaration_is_refused_with_key_named() -> None:
    matrix = {
        "compositions": [
            {"outer": "theta", "slot": 0, "inner": "phi", "composite_id": "first_comp"},
            {"outer": "theta", "slot": 0, "inner": "phi", "composite_id": "second_comp"},
        ]
    }
    with pytest.raises(audit.OperadAuditError) as excinfo:
        audit.composition_table(matrix)
    assert excinfo.value.code == "DUPLICATE_COMPOSITION"
    assert "('theta', 0, 'phi')" in excinfo.value.detail


@pytest.mark.parametrize("bad_slot", [True, False, "0", 1.0, -1, None])
def test_composition_slot_refuses_boolean_and_non_integer(bad_slot: object) -> None:
    matrix = {
        "compositions": [
            {"outer": "theta", "slot": bad_slot, "inner": "phi", "composite_id": "comp"},
        ]
    }
    with pytest.raises(audit.OperadAuditError) as excinfo:
        audit.composition_table(matrix)
    assert excinfo.value.code == "INVALID_SLOT"


def test_load_matrix_refuses_duplicate_json_key_with_key_named(tmp_path: Path) -> None:
    matrix_file = tmp_path / audit.CANONICAL_OPERAD_ROOT / audit.COMPOSITION_MATRIX
    matrix_file.parent.mkdir(parents=True)
    matrix_file.write_text('{"compositions": [], "compositions": [{"outer": "a", "slot": 0, "inner": "b", "composite_id": "ab"}]}', encoding="utf-8")
    with pytest.raises(audit.OperadAuditError) as excinfo:
        audit.load_matrix(tmp_path)
    assert excinfo.value.code == "DUPLICATE_KEY"
    assert "'compositions'" in excinfo.value.detail


def test_valid_distinct_compositions_load_into_table() -> None:
    matrix = {
        "compositions": [
            {"outer": "theta", "slot": 0, "inner": "phi", "composite_id": "theta_phi"},
            {"outer": "phi", "slot": 1, "inner": "psi", "composite_id": "phi_psi"},
        ]
    }
    assert audit.composition_table(matrix) == {
        ("theta", 0, "phi"): "theta_phi",
        ("phi", 1, "psi"): "phi_psi",
    }


@pytest.mark.parametrize("bad_declared", [False, True, 0, 1, None, "", "   "])
def test_evaluate_law_refuses_non_string_or_blank_verified_equal_id(bad_declared: object) -> None:
    bad_law = dict(LAW, verified_equal_id=bad_declared)
    with pytest.raises(audit.OperadAuditError) as excinfo:
        audit.evaluate_law(bad_law, TABLE)
    assert excinfo.value.code == "INVALID_LAW"
