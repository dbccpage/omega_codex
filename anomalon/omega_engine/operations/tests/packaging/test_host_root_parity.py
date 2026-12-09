"""Four-host parity, across every shared root rather than only `skills/`.

`EPIC-OE-GOV-005` invariant 1 names "governance rules, agent prompts, and
skills". `sync_cross_host_skills.py` checks skills and says so plainly; nothing
checked the other two, or the six further roots the hosts share.

Measured, **the invariant holds**: `rules/`, `agents/` and `skills/` are
bit-identical across all four hosts. That is worth asserting rather than
assuming, because it is the claim the epic actually makes and it is currently
true.

What was unmeasured is the rest, and there the estate is not symmetric:

- `.grok/workflows/labyrinth-of-scribes.rhai` exists on one mirror and nowhere
  else, canon included.
- Nine historical lock files remain on all three mirrors after their canonical
  copies were deliberately removed. They became visible to this comparison
  when a new canonical `locks/` root appeared; they are retained as custody,
  not promoted back into canon.
- `migrations/` and `prompts/` exist on all three mirrors and not in canon.
  `.agents/quarantine/README.md` names
  `.agents/migrations/inventory.json` as the binding record for every
  quarantined asset, and canon does not have it.

Neither is repaired here. Deleting a file from a host, or creating a root in
canon, is a decision about what the canonical host contains -- a governance
question, not a packaging one.

One asymmetry is deliberate and is protected in both directions:
`.agents/operad/conftest.py` is canon-only so the operad suite collects, and
`test_operad_suite_is_collectable.py` pins that the mirrors must not carry it. A
parity sweep that "repaired" it would break collection, so the comparison
exempts it explicitly and a test below asserts the exemption is still needed.
"""

from __future__ import annotations

import pathlib

import pytest

from anomalon.omega_engine.operations.use_cases.packaging import host_root_parity as parity
from anomalon.omega_engine.operations.use_cases.packaging.host_root_parity import (
    INVARIANT_ROOTS,
    KNOWN_CANON_ONLY,
    KNOWN_CONTENT_DIFFERS,
    KNOWN_MIRROR_ONLY,
    ROOTS_ABSENT_FROM_CANON,
    HostParityError,
    check,
    compare_all,
    compare_root,
    roots_missing_from_canon,
    shared_roots,
)

REPO_ROOT = pathlib.Path(__file__).resolve().parents[3]


@pytest.mark.parametrize("family", ["skills", "rules", "hooks", "registry", "patterns", "antibodies", "antiskills", "workflows"])
def test_equal_host_views_cannot_hide_a_different_owned_source(tmp_path, family):
    source = tmp_path / parity.SOURCE_OWNERS[family] / family / "example.md"
    source.parent.mkdir(parents=True)
    source.write_bytes(b"authored source")
    for host in parity.ALL_HOSTS:
        target = tmp_path / host / family / "example.md"
        target.parent.mkdir(parents=True)
        target.write_bytes(b"edited host projection")
    report = compare_root(family, tmp_path)
    assert not report.is_clean
    assert len(report.content_differs) == len(parity.ALL_HOSTS)


def test_missing_owned_source_does_not_promote_equal_host_views(tmp_path):
    (tmp_path / "anomalon/omega_engine/operads").mkdir()
    for host in parity.ALL_HOSTS:
        target = tmp_path / host / "rules/example.md"
        target.parent.mkdir(parents=True)
        target.write_bytes(b"host view")
    report = compare_root("rules", tmp_path)
    assert not report.is_clean
    assert len(report.mirror_only) == len(parity.ALL_HOSTS)

# The pins moved into the use-case module on 2026-09-04, when `--check` turned
# this reporter into a gate. They are imported rather than restated: a baseline
# written down twice is a baseline that stops agreeing with itself, and then
# neither the gate nor this suite is watching what it claims to watch.
#
# They are also root-qualified now (`locks/.claude:mcp.lock.json`, not
# `.claude:mcp.lock.json`), because `archive/` and `locks/` both contain a
# `README.md` and an unqualified pin would match either.


@pytest.fixture(scope="module")
def reports():
    return {report.root: report for report in compare_all()}


def test_the_hosts_share_roots(reports):
    assert len(reports) >= 8, "suspiciously few shared roots; is a host missing?"
    for root in INVARIANT_ROOTS:
        if root == "agents" and not any((REPO_ROOT / host / root).exists() for host in parity.ALL_HOSTS):
            continue
        assert root in reports, f"{root!r} is not a shared root at all"


# --------------------------------------------------------------------------
# The invariant the epic states
# --------------------------------------------------------------------------


@pytest.mark.parametrize("root", INVARIANT_ROOTS)
def test_the_roots_the_invariant_names_are_bit_identical(root, reports):
    """GOV-005 invariant 1, asserted rather than assumed.

    It is currently true, and it was never checked for two of the three roots.
    """
    if root == "agents" and root not in reports:
        assert not any((REPO_ROOT / host / root).exists() for host in parity.ALL_HOSTS)
        return
    report = reports[root]
    assert report.in_canon, f"{root} is absent from canon"
    assert len(report.present_in) == len(parity.ALL_HOSTS), f"{root} is not on all {len(parity.ALL_HOSTS)} hosts"
    assert report.is_clean, (
        f"{root} is not bit-identical across hosts: "
        f"canon_only={report.canon_only} mirror_only={report.mirror_only} "
        f"differs={report.content_differs}"
    )


def test_every_root_present_in_canon_is_on_all_active_hosts(reports):
    partial = [
        r.root for r in reports.values()
        if r.in_canon and len(r.present_in) != len(parity.ALL_HOSTS) and r.root not in parity.CANON_ONLY_ROOTS
    ]
    assert not partial, f"roots in canon but not on every host: {partial}"


# --------------------------------------------------------------------------
# The asymmetries, recorded and ratcheted
# --------------------------------------------------------------------------


def test_the_mirror_only_files_are_the_ones_already_known(reports):
    """Ratchet. The set may shrink; it may not grow.

    A mirror carrying a file its canon does not have inverts the relationship
    the word "mirror" describes. Delete, restore, or promote them only
    through a separate governance decision; this test blocks further growth.
    """
    found: set[str] = set()
    for report in reports.values():
        found.update(parity._qualified(report.root, report.mirror_only))
    new = sorted(found - KNOWN_MIRROR_ONLY)
    assert not new, f"new mirror-only files: {new}"


def test_the_roots_absent_from_canon_are_the_ones_already_known():
    """Roots absent from canon. Pinned as an exact set."""
    assert set(roots_missing_from_canon()) == ROOTS_ABSENT_FROM_CANON


# --------------------------------------------------------------------------
# The deliberate asymmetry, protected in both directions
# --------------------------------------------------------------------------


def test_the_content_lock_manifest_is_canon_only_because_its_reader_says_so():
    """Reclassified 2026-09-04 from recorded drift to deliberate asymmetry.

    `content_lock_gate.py` reads a hardcoded literal path under `.agents`. That
    is what makes canon-only correct here rather than merely current: a mirrored
    copy would be a lock manifest nothing consults, and a stale one is the
    material a later reader mistakes for authority.

    The exemption is grounded in the reader rather than in a constant, so if the
    gate ever learns to look per-host this fails and the classification should be
    revisited with it.
    """
    assert ("locks", "content_locks.json") in parity.INTENTIONAL_CANON_ONLY
    assert (REPO_ROOT / ".agents" / "locks" / "content_locks.json").is_file()
    for host in parity.MIRROR_HOSTS:
        assert not (REPO_ROOT / host / "locks" / "content_locks.json").exists(), (
            f"{host} now carries the content lock manifest; if locks became "
            "host-scoped, the exemption and content_lock_gate's LOCK_MANIFEST "
            "should move together"
        )
    gate = (
        REPO_ROOT
        / "anomalon/omega_engine/operations"
        / "use_cases"
        / "governance"
        / "content_lock_gate.py"
    ).read_text(encoding="utf-8")
    assert 'Path(".agents") / "locks" / "content_locks.json"' in gate, (
        "content_lock_gate no longer names the canon path literally; the "
        "canon-only exemption rested on that literal"
    )


# --------------------------------------------------------------------------
# `--check`: the gate, and proof that it can go red
# --------------------------------------------------------------------------


def _four_host_tree(tmp_path):
    """A synthetic estate that is clean in every root the invariant names."""
    for host in parity.ALL_HOSTS:
        for root in INVARIANT_ROOTS:
            d = tmp_path / host / root
            d.mkdir(parents=True)
            (d / "a.md").write_text("same\n", encoding="utf-8", newline="\n")
    return tmp_path


def test_check_is_green_on_this_tree():
    """The gate is at baseline now, which is the precondition for wiring it.

    A gate that ships red is a gate nobody reads. If this fails, either a real
    divergence appeared or one was resolved -- both are news, and the pins in
    `host_root_parity.py` are where the answer gets written down.
    """
    assert check() == []


def test_check_reports_a_new_mirror_only_file(tmp_path):
    """Negative control: the ratchet catches growth.

    Without this the green above is worthless -- a function that returns `[]`
    unconditionally would pass it.
    """
    _four_host_tree(tmp_path)
    (tmp_path / ".codex" / "rules" / "smuggled.md").write_text(
        "extra\n", encoding="utf-8", newline="\n"
    )
    violations = check(tmp_path)
    assert any("smuggled.md" in v for v in violations), violations


def test_check_reports_a_newly_differing_file(tmp_path):
    """Content drift outside the recorded pair was watched by nothing before."""
    _four_host_tree(tmp_path)
    (tmp_path / ".codex" / "skills" / "a.md").write_text(
        "tampered\n", encoding="utf-8", newline="\n"
    )
    violations = check(tmp_path)
    assert any("skills" in v and "differs" in v for v in violations), violations


def test_check_reports_a_canon_only_file(tmp_path):
    """Canon growing without a sync is drift in the other direction."""
    _four_host_tree(tmp_path)
    (tmp_path / ".agents" / "rules" / "only_canon.md").write_text(
        "new\n", encoding="utf-8", newline="\n"
    )
    violations = check(tmp_path)
    assert any("only_canon.md" in v for v in violations), violations


def test_check_does_not_read_an_empty_tree_as_a_pass(tmp_path):
    """The failure mode the whole register exists to prevent.

    A checker that returns clean when it read nothing is worse than absent: it
    manufactures a green.
    """
    for host in parity.ALL_HOSTS:
        (tmp_path / host).mkdir()
    violations = check(tmp_path)
    assert violations
    assert any("is not a shared root at all" in v for v in violations), violations


def test_the_baseline_may_not_cover_an_invariant_root():
    """The anti-silencing fence, asserted from both sides.

    `check` treats a pin over `rules/`, `agents/` or `skills/` as a violation,
    so the epic's invariant cannot be satisfied by widening the exemption that
    is supposed to be watching it. Asserted here on the real pins too, so the
    property is a fact about this tree and not only about the code path.
    """
    covered = KNOWN_MIRROR_ONLY | KNOWN_CANON_ONLY | KNOWN_CONTENT_DIFFERS
    offending = sorted(
        entry for entry in covered if entry.split("/", 1)[0] in INVARIANT_ROOTS
    )
    assert not offending, f"baseline silences invariant roots: {offending}"


def test_widening_the_baseline_over_an_invariant_root_is_itself_a_violation(
    tmp_path, monkeypatch
):
    """Proof the fence is load-bearing rather than a comment.

    Someone facing a red `skills/` could 'fix' it by pinning the file. That
    move has to fail, so it is exercised rather than asserted about.
    """
    _four_host_tree(tmp_path)
    monkeypatch.setattr(
        parity, "KNOWN_CONTENT_DIFFERS", frozenset({".codex:a.md", "skills/.codex:a.md"})
    )
    (tmp_path / ".codex" / "skills" / "a.md").write_text(
        "tampered\n", encoding="utf-8", newline="\n"
    )
    violations = check(tmp_path)
    assert any("may not be silenced by a pin" in v for v in violations), violations


def test_every_pinned_divergence_is_still_present(reports):
    """Anti-rot. A pin matching nothing is an exemption nobody is watching.

    The ratchets are allowed to shrink without permission, so `check` stays
    green when a divergence is resolved. This test is where that shows up, so
    resolving one means deliberately removing its pin rather than leaving a
    dead exemption behind that would silence a future recurrence.
    """
    observed: set[str] = set()
    for report in reports.values():
        observed |= parity._qualified(report.root, report.mirror_only)
        observed |= parity._qualified(report.root, report.canon_only)
        observed |= parity._qualified(report.root, report.content_differs)
    stale = sorted((KNOWN_MIRROR_ONLY | KNOWN_CANON_ONLY | KNOWN_CONTENT_DIFFERS) - observed)
    assert not stale, f"pins matching nothing on this tree; retire them: {stale}"


def test_every_pin_is_root_qualified():
    """An unqualified pin can match the wrong root's file of the same name.

    `archive/` and `locks/` both carry a `README.md`, so this is a live hazard
    rather than a hypothetical one.
    """
    for entry in KNOWN_MIRROR_ONLY | KNOWN_CANON_ONLY | KNOWN_CONTENT_DIFFERS:
        assert "/" in entry, f"pin is not root-qualified: {entry!r}"


def test_the_cli_check_mode_exits_nonzero_when_it_finds_something(monkeypatch, capsys):
    """The gate's exit code is what the stopping-point register consumes.

    A `check` that returns findings while `--check` still exits 0 would be
    wired into the battery and register a permanent PASS.
    """
    monkeypatch.setattr(parity, "check", lambda repo_root=None: ["a departure"])
    assert parity._check_main() == 1
    assert "a departure" in capsys.readouterr().out


def test_the_cli_check_mode_exits_zero_at_baseline(monkeypatch, capsys):
    monkeypatch.setattr(parity, "check", lambda repo_root=None: [])
    assert parity._check_main() == 0
    assert "at baseline" in capsys.readouterr().out


# --------------------------------------------------------------------------
# Refusals and the comparison's own honesty
# --------------------------------------------------------------------------


def test_a_tree_with_no_hosts_refuses(tmp_path):
    """An empty parse must not read as a perfectly parallel estate."""
    with pytest.raises(HostParityError, match="NO_HOSTS"):
        shared_roots(tmp_path)


def test_a_matching_pair_reports_clean(tmp_path):
    """The comparison can return agreement, so a difference means something."""
    # The declared source owner must exist: equal host views alone are not agreement.
    for host in (parity.SOURCE_OWNERS["rules"],) + parity.ALL_HOSTS:
        d = tmp_path / host / "rules"
        d.mkdir(parents=True)
        (d / "a.md").write_text("same\n", encoding="utf-8", newline="\n")
    report = compare_root("rules", tmp_path)
    assert report.is_clean
    assert len(report.present_in) == len(parity.ALL_HOSTS)


def test_one_differing_byte_is_reported(tmp_path):
    for host in parity.ALL_HOSTS:
        d = tmp_path / host / "rules"
        d.mkdir(parents=True)
        body = "same\n" if host != ".codex" else "different\n"
        (d / "a.md").write_text(body, encoding="utf-8", newline="\n")
    report = compare_root("rules", tmp_path)
    assert report.content_differs == (".codex:a.md",)
    assert not report.is_clean


def test_a_mirror_only_file_is_reported_as_mirror_only(tmp_path):
    for host in parity.ALL_HOSTS:
        d = tmp_path / host / "rules"
        d.mkdir(parents=True)
        (d / "a.md").write_text("same\n", encoding="utf-8", newline="\n")
    (tmp_path / ".codex" / "rules" / "extra.md").write_text(
        "extra\n", encoding="utf-8", newline="\n"
    )
    report = compare_root("rules", tmp_path)
    assert report.mirror_only == (".codex:extra.md",)
    assert report.canon_only == ()


def test_each_missing_mirror_is_reported_as_a_distinct_canon_only_entry(tmp_path):
    """A second mirror losing the same file must grow the ratchet."""
    for host in parity.ALL_HOSTS:
        d = tmp_path / host / "rules"
        d.mkdir(parents=True)
        (d / "a.md").write_text("same\n", encoding="utf-8", newline="\n")
    (tmp_path / ".claude" / "rules" / "a.md").unlink()
    (tmp_path / ".codex" / "rules" / "a.md").unlink()

    report = compare_root("rules", tmp_path)

    assert report.canon_only == (".claude:a.md", ".codex:a.md")


def test_quarantine_is_never_walked(tmp_path):
    """Quarantine preserves exact legacy bytes and is deliberately asymmetric."""
    (tmp_path / parity.SOURCE_OWNERS["rules"] / "rules").mkdir(parents=True)
    for host in parity.ALL_HOSTS:
        d = tmp_path / host / "rules" / "quarantine"
        d.mkdir(parents=True)
        (d / "old.md").write_text(f"{host}\n", encoding="utf-8", newline="\n")
    report = compare_root("rules", tmp_path)
    assert report.is_clean, "quarantine contents leaked into the comparison"


def test_retired_agents_cannot_reappear_on_one_mirror(tmp_path):
    for host in parity.ALL_HOSTS:
        (tmp_path / host).mkdir()
    mirror = tmp_path / ".claude" / "agents"
    mirror.mkdir()
    (mirror / "unexpected.md").write_text("unexpected agent\n", encoding="utf-8")
    report = compare_root("agents", tmp_path)
    assert not report.is_clean
    assert report.mirror_only == (".claude:unexpected.md",)


def test_missing_owner_directory_does_not_let_equal_host_trees_look_clean(tmp_path):
    # No anomalon/omega_engine/operads/ at all, yet every host carries an equal file.
    for host in parity.ALL_HOSTS:
        target = tmp_path / host / "rules/example.md"
        target.parent.mkdir(parents=True)
        target.write_bytes(b"host view")
    report = compare_root("rules", tmp_path)
    assert report.owner_missing
    assert not report.is_clean
