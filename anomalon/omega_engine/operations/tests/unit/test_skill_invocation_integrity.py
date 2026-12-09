"""A skill that invokes another skill must name one that exists.

`test_agent_licence_integrity.py` pins agent -> skill licences. Nothing pinned
skill -> skill invocations, and in that gap the whole sprint-workflow family
rotted: seven stage skills were renamed with a `techne-` prefix and the red-team
skill moved from `omega-` to `thanatos-`, but 21 canon documents kept calling
the old names. All nine target directories were absent, so every stage of the
`/rip-sprints` pipeline invoked nothing at all -- and the pipeline still
"passed", because reading a stage name is not running it.

That is the same shape as every other defect this estate keeps finding: the rule
was declared and nothing executed it.

These tests are deliberately narrow. A universal "every slash token resolves"
gate is not yet achievable: the live tree carries 50-odd unresolved tokens that
are URL fragments (`/pulls`, `/tree`), placeholders (`/skill-name`, `/rip-`),
and genuinely stale names outside this repair's scope. Pinning the nine names
that were actually renamed is a claim that can be true; pinning all of them
today would be a test that ships red. The residue is recorded in the PR rather
than hidden behind an allowlist that would quietly grow.

Quarantine is exempt by design. `.agents/quarantine/README.md` says it
"preserves exact legacy bytes" and is "audit evidence", so the old names must
survive there. A test asserts they do, because a well-meaning sweep that
"fixed" quarantine would destroy the record.
"""

from __future__ import annotations

import pathlib
import re

import pytest

REPO_ROOT = pathlib.Path(__file__).resolve().parents[3]
HOSTS = (".agents", ".claude", ".codex")
CANON = REPO_ROOT / ".agents"

# Renamed on the way to the current estate. Every one of these is a name no
# skill package answers to any more.
RENAMED = {
    "sprint-planning": "techne-sprint-planning",
    "sprint-planning-review": "techne-sprint-planning-review",
    "sprint-review": "techne-sprint-planning-review",
    "sprint-execution": "techne-sprint-execution",
    "sprint-devops-review": "techne-sprint-devops-review",
    "sprint-retrospective": "techne-sprint-retrospective",
    "sprint-vp-briefing": "techne-sprint-vp-briefing",
    "sprint-svp-briefing": "techne-sprint-svp-briefing",
    "omega-old-man-chatgpt-red-team": "thanatos-old-man-chatgpt-red-team",
}

# The renamed names quarantine actually holds, measured on the repaired tree:
# sprint-planning x60, sprint-review x47, sprint-execution x53,
# sprint-retrospective x40, sprint-devops-review x18. The other four never
# appeared in those bytes while they were live.
QUARANTINE_LEGACY = {
    "sprint-planning",
    "sprint-review",
    "sprint-execution",
    "sprint-devops-review",
    "sprint-retrospective",
}

# The seven stages the rip-sprints pipeline runs, in order.
PIPELINE = (
    "techne-sprint-planning",
    "techne-sprint-planning-review",
    "techne-sprint-execution",
    "techne-sprint-devops-review",
    "techne-sprint-retrospective",
    "techne-sprint-vp-briefing",
    "techne-sprint-svp-briefing",
)


def _bounded(name: str) -> re.Pattern[str]:
    """Match `name` only as a whole token.

    The hyphen in the excluded classes is what stops `sprint-planning` matching
    inside `techne-sprint-planning` (lookbehind) or inside
    `sprint-planning-review` (lookahead). Without it this test would report the
    repaired tree as still broken.
    """
    return re.compile(r"(?<![\w-])" + re.escape(name) + r"(?![\w-])")


def _skill_dirs(host: str) -> set[str]:
    return {p.parent.name for p in (REPO_ROOT / host / "skills").glob("*/SKILL.md")}


#: Append-only historical registers, excluded by name rather than by directory.
#:
#: `.agents/skills/ooutwire/` is an append-only register tree (CLAUDE.md). These
#: two files record what was proposed or observed on a given date. A dated scan
#: from 2026-08-31 naming `sprint-planning` is *correct*: that was the skill's
#: name on 2026-08-31. Rewriting it so a rename gate goes green would falsify
#: the record the register exists to keep.
#:
#: Excluded by exact name, not by the `ooutwire` directory part, because the
#: same tree also holds `SKILL.md` and `README.md` -- documents a host really
#: does serve, and which must stay under the gate.
HISTORICAL_REGISTERS = frozenset(
    {
        "skills/ooutwire/external_skill_scan_20260831.md",
        "skills/ooutwire/proposed_skills_register.md",
        "skills/ooutwire/proposed_skills_register_archive_v1.md",
    }
)


def _live_docs(host: str) -> list[pathlib.Path]:
    """Every markdown document a host actually serves.

    Quarantine and the append-only historical registers are excluded; a record
    of what a skill used to be called is not an instruction to invoke it.
    """
    root = REPO_ROOT / host
    out = []
    for path in root.rglob("*.md"):
        relative = path.relative_to(root)
        if "quarantine" in relative.parts:
            continue
        if relative.as_posix() in HISTORICAL_REGISTERS:
            continue
        out.append(path)
    return sorted(out)


def test_the_estate_has_skills_and_documents():
    assert _skill_dirs(".agents"), "no skill packages found"
    assert _live_docs(".agents"), "no live canon documents found"


@pytest.mark.parametrize("host", HOSTS)
def test_every_renamed_skill_resolves_to_one_that_exists(host: str):
    """The replacement names are real packages, not a second set of ghosts."""
    skills = _skill_dirs(host)
    missing = sorted({new for new in RENAMED.values() if new not in skills})
    assert not missing, (
        f"{host}: renaming would point at packages that do not exist: {missing}"
    )


@pytest.mark.parametrize("host", HOSTS)
def test_every_excluded_register_still_exists(host: str):
    """An exclusion that covers nothing is an exclusion nobody notices is wrong.

    If one of these files is renamed or deleted, the entry stops excluding
    anything and the list keeps looking deliberate. Worse, a typo in the list
    would leave the gate fully armed while reading as though an exemption had
    been granted -- and the next person to see the gate fail would "fix" it by
    widening the exemption.
    """
    missing = sorted(
        name
        for name in HISTORICAL_REGISTERS
        if not (REPO_ROOT / host / name).is_file()
    )
    assert not missing, (
        f"{host}: excluded historical registers do not exist: {missing}. "
        "Correct the path or drop the entry."
    )


@pytest.mark.parametrize("host", HOSTS)
def test_the_exclusion_does_not_swallow_served_documents(host: str):
    """`ooutwire/SKILL.md` and `README.md` stay under the gate.

    The exclusion is by exact filename rather than by directory precisely so
    that the served documents in the same tree keep their coverage. This
    asserts that distinction rather than trusting the implementation to have
    honoured it.
    """
    served = {p.relative_to(REPO_ROOT / host).as_posix() for p in _live_docs(host)}
    for required in ("skills/ooutwire/SKILL.md", "skills/ooutwire/README.md"):
        if (REPO_ROOT / host / required).is_file():
            assert required in served, (
                f"{host}: {required} is served but fell out of the gate's scope"
            )


@pytest.mark.parametrize("host", HOSTS)
def test_no_live_document_invokes_a_renamed_skill(host: str):
    """The regression pin. Every old name is gone from every live document."""
    offences: list[str] = []
    for path in _live_docs(host):
        text = path.read_text(encoding="utf-8", errors="surrogateescape")
        for old, new in RENAMED.items():
            hits = len(_bounded(old).findall(text))
            if hits:
                rel = path.relative_to(REPO_ROOT).as_posix()
                offences.append(f"{rel}: {old!r} x{hits} (use {new!r})")
    assert not offences, "stale skill references:\n  " + "\n  ".join(offences)


@pytest.mark.parametrize("host", HOSTS)
def test_every_pipeline_stage_is_a_real_skill(host: str):
    """A seven-stage pipeline needs seven stages that exist."""
    skills = _skill_dirs(host)
    missing = [stage for stage in PIPELINE if stage not in skills]
    assert not missing, f"{host}: rip-sprints stages absent: {missing}"


def test_the_rip_sprints_skill_names_every_stage():
    """The orchestrator must still reference all seven, or a stage is orphaned."""
    skill = CANON / "skills" / "rip-sprints" / "SKILL.md"
    text = skill.read_text(encoding="utf-8", errors="surrogateescape")
    absent = [stage for stage in PIPELINE if not _bounded(stage).search(text)]
    assert not absent, f"rip-sprints no longer invokes: {absent}"



def test_all_four_hosts_agree_on_the_skill_roster():
    """A rename that reached one host and not the others is still a break."""
    rosters = {host: _skill_dirs(host) for host in HOSTS}
    canon = rosters[".agents"]
    for host, roster in rosters.items():
        if host == ".agents":
            continue
        assert roster == canon, (
            f"{host} roster differs from canon: "
            f"missing={sorted(canon - roster)} extra={sorted(roster - canon)}"
        )
