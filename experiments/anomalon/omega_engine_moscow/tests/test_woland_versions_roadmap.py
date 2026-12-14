"""W-014 roadmap contract. T-W014-001.

AuthorityEffect: None.

Reads the archived roadmap at
experiments/anomalon/omega_engine_moscow/_archive/woland_versions/roadmap_v004_v100.md.
Versions after v012 are not assigned. A later milestone needs the four
questions. authority_effect stays None and authorized_by stays null.
The file is not a receipt, not a V1.0RC, and not an assignment of v014
through v100.
"""

from __future__ import annotations

import re
import pathlib

REPO_ROOT = pathlib.Path(__file__).resolve().parents[4]
ROADMAP = (
    REPO_ROOT
    / "experiments"
    / "anomalon"
    / "omega_engine_moscow"
    / "_archive"
    / "woland_versions"
    / "roadmap_v004_v100.md"
)
TITLE = "# Woland design v004\u2013v100"
FOUR_QUESTIONS = (
    "What obstruction currently stops a specified run?",
    "What new operation or structure addresses it?",
    "Which positive example now succeeds that previously could not?",
    "Which near miss does the implementation reject, and what evidence explains the rejection?",
)
_HEADING_VERSION = re.compile(r"^#{1,6}[ \t]+v(\d{3})\b", re.MULTILINE)
_TABLE_VERSION = re.compile(r"^[ \t]*\|[ \t]*v(\d{3})[ \t]*\|", re.MULTILINE)
_PROSE_IS = re.compile(r"\bv(\d{3})\b[ \t]+is\b")
_VERSION_TOKEN = re.compile(r"\bv(\d{3})\b")
_DENIAL = "This file is not a receipt and not a V1.0RC."
_STAGE_RECEIPT_ROW = "| `stage_9_receipt.yaml` | 1, 5, 7 | host | none |"


def _roadmap_text() -> str:
    text = ROADMAP.read_text(encoding="utf-8")
    return text.replace("\r\n", "\n").replace("\r", "\n")


def _version_id(number: str) -> str:
    return f"v{int(number):03d}"


def _assigned_versions(text: str) -> set[str]:
    """Versions this draft assigns, not the title span v004-v100."""
    found: set[str] = set()
    for pattern in (_HEADING_VERSION, _TABLE_VERSION, _PROSE_IS):
        found.update(_version_id(number) for number in pattern.findall(text))
    return found


def test_versions_after_v012_are_not_assigned() -> None:
    text = _roadmap_text()
    assert "Versions after v012 are not assigned." in text
    assert "No further version is assigned." in text
    assert "This draft does not pre-count those milestones" in text
    assigned = _assigned_versions(text)
    assert assigned == {f"v{number:03d}" for number in range(4, 13)}, sorted(assigned)
    assert sorted(name for name in assigned if int(name[1:]) > 12) == []


def test_later_milestone_needs_the_four_questions() -> None:
    text = _roadmap_text()
    assert (
        "A later milestone is added only when the four answers below can be written for it."
        in text
    )
    assert "Each milestone after v010 answers four questions:" in text
    start = text.index("## Milestone rule")
    end = text.index("## Lists that stay separate")
    numbered = re.findall(r"^\d+\. (.+)$", text[start:end], re.MULTILINE)
    assert numbered == list(FOUR_QUESTIONS)
    assert (
        "A later milestone starts only when its four answers name an obstruction, "
        "a new operation, a positive example that previously failed, and a near miss "
        "with the evidence for the refusal."
        in text
    )


def test_authority_effect_stays_none_and_authorized_by_stays_null() -> None:
    lines = _roadmap_text().splitlines()
    assert lines[2] == "**AuthorityEffect:** None"
    assert lines[3] == "**authorized_by:** null"
    text = "\n".join(lines)
    assert "`authority_effect` stays `None`." in text
    assert "`authorized_by` stays null." in text
    assert re.findall(r"AuthorityEffect:\**[ \t]+(\S+)", text) == ["None"]
    assert re.findall(r"authorized_by:\**[ \t]+(\S+)", text) == ["null"]


def test_reading_as_receipt_v10rc_or_v014_through_v100_is_a_failure() -> None:
    text = _roadmap_text()
    lines = text.splitlines()
    assert lines[0] == TITLE
    assert _DENIAL in text
    without_denial = text.replace(_DENIAL, "", 1)
    assert "V1.0RC" not in without_denial
    assert re.search(r"\bis a receipt\b", without_denial, re.IGNORECASE) is None
    receipt_lines = [
        line
        for line in without_denial.splitlines()
        if re.search(r"receipt", line, re.IGNORECASE)
    ]
    assert receipt_lines == [_STAGE_RECEIPT_ROW]
    assigned = _assigned_versions(text)
    v014_through_v100 = {f"v{number:03d}" for number in range(14, 101)}
    assert assigned.isdisjoint(v014_through_v100)
    body_tokens = {
        _version_id(number)
        for number in _VERSION_TOKEN.findall("\n".join(lines[1:]))
        if int(number) >= 14
    }
    assert body_tokens == set()
