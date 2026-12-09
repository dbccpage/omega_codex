"""The skill frontmatter and lossless-roundtrip audit.

`EPIC-OE-OEWAS-002` states the Lossless Roundtrip Law.
`SkillBytePartition` is the named byte partition. There is no
`LosslessSkillParser` class. A repository-wide search for `round_trips` found
no caller outside the parser's own module. The law held as a property of a
function nobody pointed at anything.

These tests point it at the shipped garden, which is where sprint 028's lesson
says the proof actually is.
"""

from __future__ import annotations

from pathlib import Path

import pytest

import anomalon.omega_engine.operations.infrastructure.skill_parser_registration  # noqa: F401
from anomalon.omega_engine.operations.domain.packaging import skill_frontmatter_audit as audit

REPO_ROOT = Path(__file__).resolve().parents[3]

GOOD = b"""---
name: probe
description: "A probe."
operad_source_colours: ["Code"]
operad_target_colour: "Audit"
operad_arity: 1
operad_residual: "unknown"
---

# Probe
"""


def _with(line_from: bytes, line_to: bytes) -> bytes:
    return GOOD.replace(line_from, line_to)


# --------------------------------------------------------------------------
# The Lossless Roundtrip Law, over the shipped garden
# --------------------------------------------------------------------------


def test_every_shipped_skill_round_trips_byte_for_byte() -> None:
    """The law, aimed at the estate rather than at a fixture."""
    findings = audit.audit_garden(REPO_ROOT)
    broken = [f.package for f in findings if not f.round_trips]
    assert broken == [], f"documents that do not round trip: {broken}"


def test_the_garden_is_not_empty() -> None:
    # Otherwise the test above is a claim true because nothing was examined.
    findings = audit.audit_garden(REPO_ROOT)
    assert len(findings) >= 100


def test_every_shipped_skill_passes_the_whole_audit() -> None:
    findings = audit.audit_garden(REPO_ROOT)
    bad = audit.violations(findings)
    assert bad == [], "\n".join(f.render() for f in bad)


def test_a_byte_identical_document_round_trips() -> None:
    finding = audit.audit_document("probe", GOOD)
    assert finding.round_trips
    assert finding.is_clean


def test_crlf_line_endings_survive_the_roundtrip() -> None:
    # The parser records the line ending rather than normalising it; a normaliser
    # would silently rewrite every CRLF document it touched.
    finding = audit.audit_document("probe", GOOD.replace(b"\n", b"\r\n"))
    assert finding.round_trips


@pytest.mark.parametrize("replacement", [b'"true"', b'"not-json"', b'1'])
def test_typed_metadata_cannot_hide_an_invalid_arity(replacement: bytes) -> None:
    raw = b'''---
name: probe
description: A probe
metadata:
  omega-generated: oewas.typed-capability.v1
  omega-source-colours: '["Code"]'
  omega-target-colour: Audit
  omega-arity: "1"
  omega-residual: unknown
---
'''
    assert audit.audit_document("probe", raw).is_clean
    changed = raw.replace(b'omega-arity: "1"', b"omega-arity: " + replacement)
    assert not audit.audit_document("probe", changed).is_clean


def test_typed_metadata_and_legacy_signature_cannot_disagree() -> None:
    changed = GOOD.replace(
        b'operad_arity: 1',
        b'operad_arity: 1\nmetadata:\n  omega-generated: oewas.typed-capability.v1\n  omega-arity: "2"',
    )
    finding = audit.audit_document("probe", changed)
    assert not finding.is_clean
    assert any("disagrees" in problem for problem in finding.type_problems)


# --------------------------------------------------------------------------
# The operad schema
# --------------------------------------------------------------------------


def test_the_four_required_fields_are_required() -> None:
    for field in audit.REQUIRED_OPERAD_FIELDS:
        stripped = b"\n".join(
            line for line in GOOD.splitlines() if not line.startswith(field.encode())
        )
        finding = audit.audit_document("probe", stripped + b"\n")
        assert field in finding.missing_required, field


def test_families_is_optional_and_its_absence_is_not_a_violation() -> None:
    # Measured, not assumed: 53 of 133 tracked skills declare it. Requiring it
    # would reject most of the garden.
    finding = audit.audit_document("probe", GOOD)
    assert not finding.declares_families
    assert finding.is_clean


def test_families_is_type_checked_when_it_is_declared() -> None:
    with_families = GOOD.replace(
        b'operad_residual: "unknown"', b'operad_residual: "unknown"\nfamilies: ["code"]'
    )
    finding = audit.audit_document("probe", with_families)
    assert finding.declares_families
    assert finding.is_clean

    bad = GOOD.replace(
        b'operad_residual: "unknown"', b'operad_residual: "unknown"\nfamilies: "code"'
    )
    assert audit.audit_document("probe", bad).type_problems


@pytest.mark.parametrize(
    "replacement",
    [
        b"operad_arity: -1",
        b'operad_arity: "one"',
        b"operad_arity: true",
    ],
)
def test_a_malformed_arity_is_reported(replacement: bytes) -> None:
    finding = audit.audit_document("probe", _with(b"operad_arity: 1", replacement))
    assert finding.type_problems


def test_a_boolean_arity_is_refused_despite_being_an_int_in_python() -> None:
    # `True` is an `int` in Python and is not an arity.
    finding = audit.audit_document("probe", _with(b"operad_arity: 1", b"operad_arity: true"))
    assert any("arity" in problem for problem in finding.type_problems)


def test_a_source_colour_outside_the_closed_vocabulary_is_reported() -> None:
    """The gap that let a real defect through.

    Sprint 035's schema type-checked colours as *strings* and never compared them
    to the vocabulary. `techne-unfalsifiable-gate-auditor` declared `"Governance"`
    -- not one of the ten -- passed that audit, and crashed `load_garden()` in
    sprint 037. Checking the type without checking the domain is how it got
    through.
    """
    finding = audit.audit_document(
        "probe",
        _with(b'operad_source_colours: ["Code"]', b'operad_source_colours: ["Governance"]'),
    )
    assert finding.type_problems
    assert any("closed vocabulary" in p for p in finding.type_problems)


def test_a_target_colour_outside_the_closed_vocabulary_is_reported() -> None:
    finding = audit.audit_document(
        "probe",
        _with(b'operad_target_colour: "Audit"', b'operad_target_colour: "Governance"'),
    )
    assert any("closed vocabulary" in p for p in finding.type_problems)


def test_the_vocabulary_holds_exactly_ten_colours() -> None:
    # Closed, and pinned: `EPIC-OE-OEWAS-RUST-001` names "Ten colours" and lists
    # reordering, omitting, or adding one as the decisive mutation.
    assert len(audit.OPERAD_COLOURS) == 10
    assert "Governance" not in audit.OPERAD_COLOURS


def test_every_shipped_skill_uses_only_vocabulary_colours() -> None:
    findings = audit.audit_garden(REPO_ROOT)
    offenders = [
        f.package
        for f in findings
        if any("closed vocabulary" in p for p in f.type_problems)
    ]
    assert offenders == [], f"colours outside the vocabulary: {offenders}"


def test_an_empty_target_colour_is_reported() -> None:
    finding = audit.audit_document(
        "probe", _with(b'operad_target_colour: "Audit"', b'operad_target_colour: ""')
    )
    assert finding.type_problems


# --------------------------------------------------------------------------
# The arity agreement, discovered by running the audit on real data
# --------------------------------------------------------------------------


def test_arity_must_equal_the_number_of_source_colours() -> None:
    """The convention the garden holds, found by measurement not by the epic.

    110 of 112 skills satisfied it when first measured. The two that did not
    were the two added earlier in the same session that wrote this check, each
    declaring two source colours with arity 1 -- the audit found its author's
    own defect, which is the argument for pointing it at the estate.
    """
    finding = audit.audit_document(
        "probe",
        _with(b'operad_source_colours: ["Code"]', b'operad_source_colours: ["Code", "Audit"]'),
    )
    assert any("operad_arity is 1" in problem for problem in finding.type_problems)


def test_a_nullary_skill_may_declare_no_source_colours() -> None:
    """`ooutwire` declares `[]` with arity 0, and it is correct.

    The first version of this schema demanded a non-empty list and reported that
    skill as a violation. The audit was wrong, not the garden.
    """
    nullary = GOOD.replace(b'operad_source_colours: ["Code"]', b"operad_source_colours: []")
    nullary = nullary.replace(b"operad_arity: 1", b"operad_arity: 0")
    finding = audit.audit_document("probe", nullary)
    assert finding.is_clean, finding.render()


def test_the_shipped_garden_holds_the_arity_agreement() -> None:
    findings = audit.audit_garden(REPO_ROOT)
    offenders = [
        f.package
        for f in findings
        if any("operad_arity" in problem for problem in f.type_problems)
    ]
    assert offenders == [], f"arity disagrees with source colours: {offenders}"


# --------------------------------------------------------------------------
# Refusals and exclusions
# --------------------------------------------------------------------------


def test_meta_packages_are_excluded_by_name_not_by_silence() -> None:
    # `_shared` and `_templates` carry no SKILL.md by design. A skipped package
    # and an excluded one look identical in a summary, and only one is intended.
    names = {package.name for package in audit.skill_packages(REPO_ROOT)}
    assert "_shared" not in names
    assert "_templates" not in names
    assert audit.META_PACKAGES == frozenset({"_shared", "_templates"})


def test_an_untracked_cache_directory_is_not_a_phantom_skill(tmp_path: Path) -> None:
    root = tmp_path / audit.CANONICAL_SKILLS_ROOT
    (root / "orphan").mkdir(parents=True)
    with pytest.raises(audit.FrontmatterAuditError) as excinfo:
        audit.audit_garden(tmp_path)
    assert excinfo.value.code == "EMPTY_GARDEN"


def test_a_missing_declared_entrypoint_is_a_finding(tmp_path: Path) -> None:
    root = tmp_path / audit.CANONICAL_SKILLS_ROOT
    (root / "orphan").mkdir(parents=True)
    findings = audit.audit_garden(
        tmp_path,
        tracked_entrypoints=("anomalon/omega_engine/operads/skills/orphan/SKILL.md",),
    )
    assert len(findings) == 1
    assert findings[0].package == "orphan"
    assert not findings[0].is_clean
    assert "no SKILL.md" in findings[0].type_problems


def test_an_empty_garden_is_refused(tmp_path: Path) -> None:
    (tmp_path / audit.CANONICAL_SKILLS_ROOT).mkdir(parents=True)
    with pytest.raises(audit.FrontmatterAuditError) as excinfo:
        audit.audit_garden(tmp_path)
    assert excinfo.value.code == "EMPTY_GARDEN"


def test_a_missing_skills_root_is_refused(tmp_path: Path) -> None:
    with pytest.raises(audit.FrontmatterAuditError) as excinfo:
        audit.audit_garden(tmp_path)
    assert excinfo.value.code == "NO_SKILLS_ROOT"


def test_unparseable_frontmatter_is_reported_not_raised() -> None:
    finding = audit.audit_document("probe", b"no frontmatter at all\n")
    assert not finding.is_clean
    assert finding.type_problems


# --------------------------------------------------------------------------
# Reporting
# --------------------------------------------------------------------------


def test_the_report_states_the_families_coverage_as_a_pair() -> None:
    # A pair rather than a percentage: 53 of 133 stays reproducible.
    findings = audit.audit_garden(REPO_ROOT)
    declared, total = audit.families_coverage(findings)
    assert 0 < declared < total
    report = audit.format_report(findings)
    assert f"declared by {declared} of {total}" in report
    assert "a measurement, not a requirement" in report
    assert "AuthorityEffect: None" in report


def test_the_report_leads_with_violations_when_there_are_any() -> None:
    findings = [audit.audit_document("bad", b"nothing"), audit.audit_document("ok", GOOD)]
    report = audit.format_report(findings)
    assert "VIOLATION bad" in report


def test_formatting_no_findings_is_refused() -> None:
    with pytest.raises(audit.FrontmatterAuditError) as excinfo:
        audit.format_report([])
    assert excinfo.value.code == "EMPTY_GARDEN"
