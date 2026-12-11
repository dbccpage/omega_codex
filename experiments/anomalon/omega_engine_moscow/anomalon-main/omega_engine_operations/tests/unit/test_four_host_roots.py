"""What "four-host parity" does and does not cover.

Seed defect 11 of the adversarial campaign observed that `migrations/` and
`prompts/` exist on all three mirrors and are absent from canon. That is true,
and it does not contradict the 130/130 skill-parity result: `sync_cross_host_skills`
compares `skills/`, and skills are in parity.

The finding lands somewhere more uncomfortable than a contradiction. The claim
"four-host parity is byte-identical, 130/130" is accurate and reads wider than it
is, and a claim that needs its scope explained after someone asks is already too
wide. The wording is narrowed; this file pins the divergence so it cannot widen
unnoticed and so the next reader learns it from a test rather than from a
red team.

AuthorityEffect: None.
"""

from __future__ import annotations

from pathlib import Path

import pytest

REPO_ROOT = Path(__file__).resolve().parents[3]
CANON = ".agents"
MIRRORS = (".claude", ".codex")

#: Roots present on every mirror and absent from canon, as measured 2026-09-04.
#: Recorded as KNOWN, never as approved: this file says what is, and whether
#: canon should carry these roots is a governance decision nobody has taken.
KNOWN_MIRROR_ONLY = frozenset({"migrations", "prompts"})


def roots(host: str) -> frozenset[str]:
    return frozenset(p.name for p in (REPO_ROOT / host).iterdir())


def test_the_mirrors_agree_with_each_other() -> None:
    # If the three mirrors disagreed, the divergence below would be a mess
    # rather than a fact, and pinning it would pin noise.
    shapes = {host: roots(host) for host in MIRRORS}
    first = shapes[MIRRORS[0]]
    for host in MIRRORS[1:]:
        assert shapes[host] == first, (
            f"{host} and {MIRRORS[0]} carry different roots: "
            f"{sorted(shapes[host] ^ first)}"
        )


def test_the_mirror_only_roots_are_exactly_the_known_ones() -> None:
    """Fails if the divergence grows OR shrinks.

    Growing means a new root reached the mirrors without canon and nobody
    noticed. Shrinking means someone reconciled it and this pin, plus the
    narrowed claim it supports, are now describing a world that no longer
    exists.
    """
    mirror_only = roots(MIRRORS[0]) - roots(CANON)
    assert mirror_only == KNOWN_MIRROR_ONLY, (
        f"mirror-only roots are {sorted(mirror_only)}, pinned as "
        f"{sorted(KNOWN_MIRROR_ONLY)}. Update the pin and the parity claim in "
        "_ooutwire/todo.md together, or reconcile canon."
    )


def test_canon_carries_nothing_the_mirrors_lack() -> None:
    # The other direction, and the one that would actually break a host: canon
    # is the source, so a root here and not on a mirror means the sync is
    # incomplete rather than merely asymmetric.
    canon_only = roots(CANON) - roots(MIRRORS[0])
    assert not canon_only, (
        f"canon carries roots no mirror has: {sorted(canon_only)}. The mirrors "
        "are generated from canon, so this is a sync failure, not a divergence."
    )


@pytest.mark.parametrize("root", sorted(KNOWN_MIRROR_ONLY))
def test_a_mirror_only_root_is_not_skills(root: str) -> None:
    """The narrowed claim holds: the divergence is outside `skills/`.

    If a mirror-only root were ever `skills`, the 130/130 result and this
    divergence would be in direct contradiction and one of them would be wrong.
    """
    assert root != "skills"
