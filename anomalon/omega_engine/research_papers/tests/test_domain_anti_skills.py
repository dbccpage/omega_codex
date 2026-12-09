"""Tests for the active research paper anti-skills register."""

from __future__ import annotations

from anomalon.omega_engine.research_papers.domain.models.anti_skills import (
    ACTIVE_ANTI_SKILLS,
    get_anti_skill_by_id,
    get_anti_skill_by_number,
    total_anti_skills_count,
)


def test_anti_skills_total_count() -> None:
    """The registry is complete, ordered, and free of duplicate identities."""
    assert total_anti_skills_count() == len(ACTIVE_ANTI_SKILLS)
    assert [skill.number for skill in ACTIVE_ANTI_SKILLS] == list(
        range(1, len(ACTIVE_ANTI_SKILLS) + 1)
    )
    assert len({skill.id for skill in ACTIVE_ANTI_SKILLS}) == len(ACTIVE_ANTI_SKILLS)
    assert get_anti_skill_by_number(86).id == "ANTI-DEPENDENCY-TREE-LEAN-POLLUTION"
    assert get_anti_skill_by_number(87).id == "ANTI-MD004-ASTERISK-LIST-STYLE"


def test_anti_skills_lookup() -> None:
    """Verifies lookup by ID and number."""
    sk1 = get_anti_skill_by_id("ANTI-MATRIX-PSD-FALLACY")
    assert sk1 is not None
    assert sk1.number == 1
    assert sk1.severity == "BLOCKER"

    sk66 = get_anti_skill_by_id("ANTI-NOTEBOOK-OUTPUT-DRIFT")
    assert sk66 is not None
    assert sk66.number == 66
    assert sk66.severity == "BLOCKER"

    sk79 = get_anti_skill_by_number(79)
    assert sk79 is not None
    assert sk79.id == "ANTI-SINGLE-SHOT-REVIEW-RUNNER"
    assert sk79.severity == "BLOCKER"

    sk80 = get_anti_skill_by_id("ANTI-CFF-SCHEMA-VIOLATION")
    assert sk80 is not None
    assert sk80.number == 80
    assert sk80.severity == "MAJOR"

    sk81 = get_anti_skill_by_id("ANTI-ZERO-DIM-BOUNDARY-REJECTION")
    assert sk81 is not None
    assert sk81.number == 81
    assert sk81.severity == "MAJOR"

    sk82 = get_anti_skill_by_id("ANTI-MUTABLE-FROZEN-DATACLASS-FIELD")
    assert sk82 is not None
    assert sk82.number == 82
    assert sk82.severity == "MAJOR"


def test_anti_skills_authority_effect() -> None:
    """Verifies that all anti-skills have AuthorityEffect: None."""
    for sk in ACTIVE_ANTI_SKILLS:
        assert sk.authority_effect == "None"
        assert sk.severity in ("BLOCKER", "MAJOR", "MINOR")
