"""Gate four-host rules, skills, hooks and active agent roots against canonical bytes.

Agents may be retired on all four hosts. A root or file reappearing on only
one host is drift and must fail. Historical quarantine and archive contents
remain excluded; recorded asymmetric roots retain their existing ratchets.
AuthorityEffect: None.
"""

from __future__ import annotations

import hashlib
from dataclasses import dataclass
from pathlib import Path

ROOT_DIR = Path(__file__).resolve().parents[3]
CANON_HOST = ".agents"
MIRROR_HOSTS = (".claude", ".codex")
ALL_HOSTS = (CANON_HOST,) + MIRROR_HOSTS
SOURCE_OWNERS = {
    **dict.fromkeys(
        ("skills", "workflows", "rules", "registry", "hooks", "patterns"), "anomalon/omega_engine/operads"
    ),
    **dict.fromkeys(("antibodies", "antiskills"), "omega_engine_epistemic_immune_system"),
}

# Never walked: quarantine, archive, and teamwork preserve dormant or historical bytes / internal swarm run state as
# containment targets and are deliberately asymmetric; the rest are build or checkout artifacts.
SKIP_PARTS = frozenset(
    {
        "quarantine",
        "archive",
        "worktrees",
        "__pycache__",
        "node_modules",
        "target",
        ".git",
        "teamwork",
    }
)

# Paths that are canon-only by design. A parity sweep that "repaired" one of
# these would break the thing it is part of.
#
# - `.agents/operad/conftest.py` puts the operad suite on sys.path for
#   collection; the mirrors must NOT carry it, and
#   `test_operad_suite_is_collectable.py` asserts exactly that.
# - `.agents/locks/content_locks.json` is read by
#   `anomalon/omega_engine/operations/use_cases/governance/content_lock_gate.py`, whose
#   `LOCK_MANIFEST` is the hardcoded literal `.agents/locks/content_locks.json`.
#   It is a governance instrument consulted at one address, not host runtime
#   state. Mirroring it would create three copies nothing reads, and a stale
#   copy of a lock manifest is exactly the material a later reader mistakes for
#   authority. Reclassified from the recorded-drift baseline on 2026-09-04:
#   canon-only is its correct state, not a divergence awaiting repair.
INTENTIONAL_CANON_ONLY = frozenset({("locks", "content_locks.json")})

# Rules carry scoped frontmatter and participate in byte comparison on every host.
INTENTIONAL_HOST_ROOT_EXCLUSIONS: frozenset[tuple[str, str]] = frozenset()

# --------------------------------------------------------------------------
# The recorded baseline
#
# These pins are what makes `--check` a gate rather than a red light. They live
# here, not in the test module, because the CLI and the suite must read one set:
# a gate whose baseline is duplicated in a test file drifts from the test the
# first time either is edited, and then neither is watching what it claims.
#
# RECORDED, NEVER APPROVED. Every entry below is a divergence somebody has to
# decide about, and pinning it decides nothing. The pins exist because the
# alternative is worse: this is the only instrument watching the mirror surface,
# and an instrument that is red on arrival is an instrument nobody reads.
# --------------------------------------------------------------------------

#: The roots `EPIC-OE-GOV-005` invariant 1 actually names. These are checked
#: with **no baseline allowance at all** -- see `check`. Pinning one of them
#: would be silencing the epic's own claim, so doing that is itself a violation.
# Hooks are shared runtime templates and receive the same zero-drift policy.
INVARIANT_ROOTS = ("rules", "agents", "skills", "hooks")

#: Roots every mirror has and canon does not. Pinned as an exact set.
ROOTS_ABSENT_FROM_CANON: frozenset[str] = frozenset()

#: Roots canon has and mirrors do not, intentional by design.
CANON_ONLY_ROOTS: frozenset[str] = frozenset(
    {"locks", "antiskills", "antibodies", "skill_operads", "patterns", "documentation", "oeeis"}
)

MIRROR_ONLY_LOCK_FILES: frozenset[str] = frozenset()

#: Files a mirror has and canon does not. Ratchet: may shrink, may not grow.
KNOWN_MIRROR_ONLY: frozenset[str] = frozenset()

#: Files canon has and a mirror does not, outside `INTENTIONAL_CANON_ONLY`.
KNOWN_CANON_ONLY: frozenset[str] = frozenset()

#: Files present on all three hosts whose bytes disagree.
#:
#: Past content divergence pins (`archive/README.md` and
#: `workflows/cppms_commit_sync_workflow.json`) have been resolved.
#: Repeated steps in a workflow are ordinary composition; both canon and
#: mirrors now carry identical contents across all four host roots.
KNOWN_CONTENT_DIFFERS: frozenset[str] = frozenset()


class HostParityError(RuntimeError):
    """A host root could not be read as the comparison requires."""

    def __init__(self, code: str, message: str) -> None:
        super().__init__(f"{code}: {message}")
        self.code = code


@dataclass(frozen=True)
class RootReport:
    """How one shared root stands across the four hosts."""

    root: str
    present_in: tuple[str, ...]
    canon_only: tuple[str, ...]
    mirror_only: tuple[str, ...]
    content_differs: tuple[str, ...]
    #: The root has a declared source owner and that owner directory is absent.
    #: Equal host views then agree with each other but with no source at all.
    owner_missing: bool = False

    @property
    def in_canon(self) -> bool:
        return CANON_HOST in self.present_in

    @property
    def is_clean(self) -> bool:
        return not (
            self.owner_missing or self.canon_only or self.mirror_only or self.content_differs
        )


def _digest(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def _index(host: str, root: str, repo_root: Path) -> dict[str, str] | None:
    base = repo_root / host / root
    if not base.is_dir():
        return None
    found: dict[str, str] = {}
    for path in sorted(base.rglob("*")):
        from anomalon.omega_engine.operads.domain.ddc_execution.trace_contract import is_trace_runtime_name

        if is_trace_runtime_name(path.name):
            continue
        if not path.is_file():
            continue
        relative = path.relative_to(base)
        if SKIP_PARTS & set(relative.parts):
            continue
        found[relative.as_posix()] = _digest(path)
    return found


def shared_roots(repo_root: Path | None = None) -> tuple[str, ...]:
    """Every directory appearing directly under any host."""
    base = Path(repo_root) if repo_root is not None else ROOT_DIR
    names: set[str] = set()
    seen_any = False
    for host in ALL_HOSTS:
        host_dir = base / host
        if not host_dir.is_dir():
            continue
        seen_any = True
        for child in host_dir.iterdir():
            if child.is_dir() and child.name not in SKIP_PARTS:
                if host == CANON_HOST and (
                    child.name.startswith("teamwork") or child.name == "sentinel"
                ):
                    continue
                names.add(child.name)
    if not seen_any:
        raise HostParityError("NO_HOSTS", f"none of {ALL_HOSTS} is a directory under {base}")
    return tuple(sorted(names))


def compare_root(root: str, repo_root: Path | None = None) -> RootReport:
    base = Path(repo_root) if repo_root is not None else ROOT_DIR
    indexes = {host: _index(host, root, base) for host in ALL_HOSTS}
    present = tuple(host for host in ALL_HOSTS if indexes[host] is not None)

    owner = SOURCE_OWNERS.get(root)
    owned = owner is not None and (base / owner).is_dir()
    canon = (_index(owner, root, base) if owned else indexes[CANON_HOST]) or {}
    canon_only: set[str] = set()
    mirror_only: set[str] = set()
    differs: set[str] = set()

    for host in ALL_HOSTS if owned else MIRROR_HOSTS:
        if base == ROOT_DIR and (host, root) in INTENTIONAL_HOST_ROOT_EXCLUSIONS:
            continue
        other = indexes[host] or {}
        for key in set(canon) | set(other):
            in_canon = key in canon
            in_other = key in other
            if in_canon and not in_other:
                if (root, key) not in INTENTIONAL_CANON_ONLY and not (
                    base == ROOT_DIR and root in CANON_ONLY_ROOTS
                ):
                    canon_only.add(f"{host}:{key}")
            elif in_other and not in_canon:
                mirror_only.add(f"{host}:{key}")
            elif canon[key] != other[key]:
                differs.add(f"{host}:{key}")

    return RootReport(
        root=root,
        present_in=present,
        canon_only=tuple(sorted(canon_only)),
        mirror_only=tuple(sorted(mirror_only)),
        content_differs=tuple(sorted(differs)),
        owner_missing=owner is not None and not owned,
    )


def compare_all(repo_root: Path | None = None) -> tuple[RootReport, ...]:
    base = Path(repo_root) if repo_root is not None else ROOT_DIR
    return tuple(compare_root(root, base) for root in shared_roots(base))


def roots_missing_from_canon(repo_root: Path | None = None) -> tuple[str, ...]:
    """Roots every mirror has and canon does not.

    A mirror is a copy of a source. A root the mirrors carry and the source does
    not is not a parity failure in the usual direction -- it is a claim that the
    canonical host is not, for that root, canonical.
    """
    return tuple(
        report.root
        for report in compare_all(repo_root)
        if not report.in_canon and len(report.present_in) == len(MIRROR_HOSTS)
    )


def _qualified(root: str, entries: tuple[str, ...]) -> set[str]:
    """Root-qualify a report's entries so two roots cannot share a pin.

    `RootReport` names files relative to their root, so an unqualified
    `README.md` is ambiguous the moment a second root has one -- and `archive/`
    and `locks/` both do. A pin that matches the wrong root's file is a pin that
    silences something nobody looked at.
    """
    return {f"{root}/{entry}" for entry in entries}


def _append_invariant_pins(violations: list[str]) -> None:
    covered = KNOWN_MIRROR_ONLY | KNOWN_CANON_ONLY | KNOWN_CONTENT_DIFFERS
    for root in INVARIANT_ROOTS:
        pinned = sorted(entry for entry in covered if entry.split("/", 1)[0] == root)
        if pinned:
            violations.append(
                f"baseline covers invariant root {root!r}: {pinned} -- "
                "invariant 1 may not be silenced by a pin"
            )


def _append_invariant_report(violations: list[str], root: str, report: object) -> None:
    if root == "agents" and report is None:
        return  # Retired on every host; any reappearance is compared below.
    if report is None:
        violations.append(f"invariant root {root!r} is not a shared root at all")
        return
    if not report.in_canon:
        violations.append(f"invariant root {root!r} is absent from canon")
        return
    if len(report.present_in) != len(ALL_HOSTS):
        violations.append(
            f"invariant root {root!r} is on {len(report.present_in)} hosts, "
            f"not {len(ALL_HOSTS)}: present in {list(report.present_in)}"
        )
    if not report.is_clean:
        violations.append(
            f"invariant root {root!r} is not bit-identical: "
            f"canon_only={list(report.canon_only)} "
            f"mirror_only={list(report.mirror_only)} "
            f"differs={list(report.content_differs)}"
        )


def _divergence_sets(reports) -> tuple[set[str], set[str], set[str]]:
    new_mirror_only: set[str] = set()
    new_canon_only: set[str] = set()
    new_differs: set[str] = set()
    for report in reports:
        new_mirror_only |= _qualified(report.root, report.mirror_only)
        new_canon_only |= _qualified(report.root, report.canon_only)
        new_differs |= _qualified(report.root, report.content_differs)
    return new_mirror_only, new_canon_only, new_differs


def _append_ratchets(violations: list[str], reports) -> None:
    new_mirror_only, new_canon_only, new_differs = _divergence_sets(reports)
    for label, found, known in (
        ("mirror-only", new_mirror_only, KNOWN_MIRROR_ONLY),
        ("canon-only", new_canon_only, KNOWN_CANON_ONLY),
        ("differing", new_differs, KNOWN_CONTENT_DIFFERS),
    ):
        grown = sorted(found - known)
        if grown:
            violations.append(f"new {label} files: {grown}")


def _partial_canon_roots(reports) -> list[str]:
    return sorted(
        report.root
        for report in reports
        if report.in_canon
        and len(report.present_in) != len(ALL_HOSTS)
        and report.root not in CANON_ONLY_ROOTS
    )


def check(repo_root: Path | None = None) -> list[str]:
    """Every way this tree departs from the recorded baseline. Empty is a pass.

    Three polarities, and they are not interchangeable:

    - `INVARIANT_ROOTS` are checked with **no baseline allowance**. They are the
      claim `EPIC-OE-GOV-005` makes out loud, so the only acceptable state is
      bit-identical across three hosts. A baseline entry covering one of them is
      reported as a violation of its own: a gate you can satisfy by widening its
      own exemption is not a gate.
    - Mirror-only, canon-only and differing files are **ratchets**. The recorded
      sets may shrink; they may not grow. Shrinking means somebody resolved a
      divergence, which needs no permission.
    - `ROOTS_ABSENT_FROM_CANON` is an **equality**. A root leaving the set is as
      much news as one joining it, because the pin is the record of an open
      governance question and resolving it should retire the pin, not slip past
      it.

    Nothing here repairs anything, and nothing here decides what canon ought to
    contain. `AuthorityEffect: None`.
    """
    base = Path(repo_root) if repo_root is not None else ROOT_DIR
    reports = compare_all(base)
    by_root = {report.root: report for report in reports}
    violations: list[str] = []
    _append_invariant_pins(violations)
    for root in INVARIANT_ROOTS:
        _append_invariant_report(violations, root, by_root.get(root))
    _append_ratchets(violations, reports)
    absent = set(roots_missing_from_canon(base))
    if absent != ROOTS_ABSENT_FROM_CANON:
        violations.append(
            "roots absent from canon moved: "
            f"appeared={sorted(absent - ROOTS_ABSENT_FROM_CANON)} "
            f"resolved={sorted(ROOTS_ABSENT_FROM_CANON - absent)}"
        )
    partial = _partial_canon_roots(reports)
    if partial:
        violations.append(f"roots in canon but not on every host: {partial}")
    return violations


def _check_main() -> int:
    violations = check()
    if not violations:
        print("host-root parity: at baseline")
        print(f"  invariant roots identical across {len(ALL_HOSTS)} hosts: {list(INVARIANT_ROOTS)}")
        print(
            f"  recorded divergences held: "
            f"{len(KNOWN_MIRROR_ONLY)} mirror-only, "
            f"{len(KNOWN_CANON_ONLY)} canon-only, "
            f"{len(KNOWN_CONTENT_DIFFERS)} differing, "
            f"{len(ROOTS_ABSENT_FROM_CANON)} roots absent from canon"
        )
        print("AuthorityEffect: None. Held at baseline is not approved.")
        return 0
    print(f"host-root parity: {len(violations)} departure(s) from baseline")
    for violation in violations:
        print(f"  {violation}")
    print()
    print(
        "A departure is not automatically a defect -- but it is unrecorded, and "
        "the pins in host_root_parity.py are where it gets recorded or repaired."
    )
    return 1


def main() -> int:
    import argparse

    parser = argparse.ArgumentParser(description="Four-host parity across every shared root.")
    parser.add_argument(
        "--check",
        action="store_true",
        help="exit 1 on any departure from the recorded baseline",
    )
    args = parser.parse_args()
    if args.check:
        return _check_main()

    reports = compare_all()
    print(f"{'root':14s} {'hosts':>6s}  verdict")
    print("-" * 62)
    for report in reports:
        if not report.in_canon:
            verdict = "absent from canon"
        elif report.is_clean:
            verdict = "identical"
        else:
            parts = []
            if report.canon_only:
                parts.append(f"{len(report.canon_only)} canon-only")
            if report.mirror_only:
                parts.append(f"{len(report.mirror_only)} mirror-only")
            if report.content_differs:
                parts.append(f"{len(report.content_differs)} differing")
            verdict = ", ".join(parts)
        print(f"{report.root:14s} {len(report.present_in):6d}  {verdict}")
        for item in report.mirror_only:
            print(f"    mirror-only : {item}")
        for item in report.content_differs:
            print(f"    differs     : {item}")

    missing = roots_missing_from_canon()
    print()
    print(f"roots on every mirror but not in canon: {list(missing)}")
    print()
    print("AuthorityEffect: None. What canon ought to contain is a human decision.")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
