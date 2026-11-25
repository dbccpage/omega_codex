#!/usr/bin/env python3
"""Refuse new lake targets that cannot build. AuthorityEffect: None."""

from __future__ import annotations

import argparse
import pathlib
import sys
from collections.abc import Mapping, Sequence
from typing import TypeVar

from apps.codex_papers.domain.rop import Refusal, Result
from apps.codex_papers.domain.mechanization.target_resolution_models import (
    LakeLibSpec,
)
from apps.codex_papers.infrastructure.mechanization.filesystem_source import (
    FilesystemMechanizationSource,
)
from apps.codex_papers.use_cases.mechanization.target_resolution import (
    BaselineManager,
    LakefileParser,
    LeanTargetResolutionGate,
    TargetResolver,
)

BASELINE = "lean_target_resolution_baseline.json"
T = TypeVar("T")

_source = FilesystemMechanizationSource()
_parser = LakefileParser(_source)
_resolver = TargetResolver(_source, parser=_parser)
_baseline_mgr = BaselineManager(_source)
_gate = LeanTargetResolutionGate(
    _source,
    parser=_parser,
    resolver=_resolver,
    baseline_mgr=_baseline_mgr,
)


def _demand(result: Result[T, Refusal]) -> T:
    if result.is_err:
        print(result.unwrap_err().message, file=sys.stderr)
        raise SystemExit(2)
    return result.unwrap()


def repo_root() -> pathlib.Path:
    here = pathlib.Path(__file__).resolve()
    for parent in here.parents:
        if (parent / "lean4").is_dir() or (parent / "omega_engine" / "lean4").is_dir():
            return parent
    print(f"error: could not locate lean4 directory in any parent of {here}.", file=sys.stderr)
    raise SystemExit(2)


def parse_libs(lakefile: pathlib.Path) -> list[dict[str, object]]:
    return [lib.to_dict() for lib in _demand(_parser.parse(lakefile))]


def unresolvable(root_dir: pathlib.Path, lib: Mapping[str, object]) -> list[str]:
    raw_roots = lib.get("roots", ())
    roots = tuple(raw_roots) if isinstance(raw_roots, Sequence) and not isinstance(raw_roots, str) else ()
    spec = LakeLibSpec(
        name=str(lib["lib"]),
        src_dir=str(lib.get("srcDir", "")),
        roots=roots,
    )
    return list(_demand(_resolver.unresolvable(root_dir, spec)))


def declared_roots(root_dir: pathlib.Path) -> Mapping[str, tuple[str, ...]]:
    return _demand(_resolver.declared_roots(root_dir))


def collisions(root_dir: pathlib.Path) -> Mapping[str, tuple[str, ...]]:
    return _demand(_resolver.collisions(root_dir))


def measure(root_dir: pathlib.Path) -> Mapping[str, int]:
    return _demand(_resolver.measure(root_dir))


def compare_collisions(current: Mapping[str, Sequence[str]], base: set[str]) -> list[str]:
    """Collision names present now and absent from the baseline."""
    return _baseline_mgr.compare_collisions(current, base)


def compare(
    current: Mapping[str, int], base: Mapping[str, int]
) -> tuple[list[str], list[str], list[str]]:
    """Compute new, worse, and improved targets."""
    return _baseline_mgr.compare(current, base)


def self_test(root_dir: pathlib.Path) -> int:
    """Falsifiers for target resolution and ratchet logic."""
    checks: list[tuple[str, bool]] = []
    failed = 0

    import contextlib
    import tempfile

    @contextlib.contextmanager
    def _local_synthetic_tree():
        synthetic_lakefile = """\
lean_lib «GoodTarget» where
  srcDir := "good"
  roots := #[`«present_module»]

lean_lib «BrokenTarget» where
  srcDir := "good"
  roots := #[`«present_module», `«absent_module»]

lean_lib «TotallyBrokenTarget» where
  srcDir := "good"
  roots := #[`«also_absent»]

lean_lib «CollidingA» where
  srcDir := "dir_a"
  roots := #[`«shared_name»]

lean_lib «CollidingB» where
  srcDir := "dir_b"
  roots := #[`«shared_name»]
"""
        files = {
            "good/present_module.lean": "-- present\n",
            "dir_a/shared_name.lean": "-- A: 1 line\n",
            "dir_b/shared_name.lean": "-- B: different content\ntheorem t : True := trivial\n",
        }
        with tempfile.TemporaryDirectory(prefix="omega_lean_test_") as temporary:
            root = pathlib.Path(temporary)
            lean4 = root / "omega_engine" / "lean4"
            lean4.mkdir(parents=True)
            (lean4 / "lakefile.lean").write_text(synthetic_lakefile, encoding="utf-8", newline="\n")
            for rel, body in files.items():
                path = lean4 / rel
                path.parent.mkdir(parents=True, exist_ok=True)
                path.write_text(body, encoding="utf-8", newline="\n")
            yield root

    expect_broken = {"BrokenTarget": 1, "TotallyBrokenTarget": 1}
    expect_clean = {"GoodTarget", "CollidingA", "CollidingB"}
    expect_collision = "shared_name"

    with _local_synthetic_tree() as fake:
        found = measure(fake)
        checks.append(("FIXTURE: a target with an absent root IS flagged",
                       found.get("BrokenTarget") == expect_broken["BrokenTarget"]))
        checks.append(("FIXTURE: a target whose every root is absent IS flagged",
                       found.get("TotallyBrokenTarget") == expect_broken["TotallyBrokenTarget"]))
        checks.append(("FIXTURE: a target whose roots all resolve is NOT flagged",
                       not (expect_clean & set(found))))
        checks.append(("FIXTURE: the count is roots-missing, not roots-total",
                       found.get("BrokenTarget") == 1))
        found_collisions = collisions(fake)
        checks.append(("FIXTURE: one name from two srcDirs IS a collision",
                       expect_collision in found_collisions))
        checks.append(("FIXTURE: a name from ONE srcDir is not a collision",
                       "present_module" not in found_collisions))

    current_repo = measure(root_dir)
    checks.append(("REPO: no unbuildable targets remain after the clean sweep",
                   len(current_repo) == 0))

    located = _demand(_resolver.locate_lean4_dir(root_dir))
    lakefile = located / "lakefile.lean"
    libs = parse_libs(lakefile) if lakefile.is_file() else []
    checks.append(("lakefile parse finds >=1 lean_lib", len(libs) >= 1))
    checks.append(("every parsed lib has a name", all(lib_item["lib"] for lib_item in libs)))

    repo_collisions = collisions(root_dir)
    roots = declared_roots(root_dir)
    checks.append(("the collision set is not everything (would be vacuous)",
                   len(repo_collisions) <= len(roots)))
    shared = {name: lib_list for name, lib_list in roots.items() if len(lib_list) > 1}
    checks.append(("names shared from one srcDir are NOT called collisions",
                   all(name not in repo_collisions for name in shared) if shared else True))

    new, worse, better = compare({"X": 1}, {})
    checks.append(("a new broken target is BLOCKING", new == ["X"]))
    new, worse, better = compare({"X": 3}, {"X": 1})
    checks.append(("an existing target getting worse is BLOCKING", worse == ["X"]))
    new, worse, better = compare({"X": 1}, {"X": 3})
    checks.append(("an improvement is NOT blocking", not new and not worse and better == ["X"]))
    new, worse, better = compare({"X": 1}, {"X": 1})
    checks.append(("no change is NOT blocking", not new and not worse))

    checks.append(("an unbaselined collision is BLOCKING",
                   compare_collisions({"core": ["a", "b"]}, set()) == ["core"]))
    checks.append(("a baselined collision is NOT blocking",
                   compare_collisions({"core": ["a", "b"]}, {"core"}) == []))
    checks.append(("only the NEW collision is reported, not the baselined one",
                   compare_collisions({"core": ["a"], "seed": ["b"]}, {"core"}) == ["seed"]))
    checks.append(("a collision that disappeared does not block",
                   compare_collisions({}, {"core"}) == []))

    for label, ok in checks:
        print(f"  [{'ok ' if ok else 'XXX'}] {label}")
        failed += 0 if ok else 1
    print(f"\n{len(checks) - failed}/{len(checks)} falsifiers pass")
    return 1 if failed else 0


def main() -> int:
    argument_parser = argparse.ArgumentParser(description=__doc__)
    argument_parser.add_argument("--update-baseline", action="store_true")
    argument_parser.add_argument("--list-broken", action="store_true")
    argument_parser.add_argument(
        "--collisions",
        action="store_true",
        help="root names claimed by libs with different srcDirs",
    )
    argument_parser.add_argument("--test", action="store_true", help="run the falsifiers")
    args = argument_parser.parse_args()

    root = repo_root()
    if args.test:
        return self_test(root)

    baseline_path = pathlib.Path(__file__).parent / BASELINE
    current, found_collisions, comparison = _demand(_gate.run_check(root, baseline_path))

    if args.collisions:
        if not found_collisions:
            print("no root-name collisions across libs.")
            return 0
        print(
            f"{len(found_collisions)} root name(s) declared by libs with different srcDirs.\n"
            "Each builds to ONE .olean; the last build wins and imports get it silently.\n"
        )
        for name, libs in sorted(found_collisions.items()):
            print(f"  «{name}»")
            for lib_item in libs:
                print(f"      {lib_item}")
        return 0

    if args.list_broken:
        print(
            f"{len(current)} unbuildable target(s) "
            "-- `lake build <T>` fails with 'some modules have bad imports':\n"
        )
        for target, count in sorted(current.items(), key=lambda item: -item[1]):
            print(f"  {count:>4} unresolvable root(s)   {target}")
        return 0

    if args.update_baseline or not baseline_path.is_file():
        _demand(_baseline_mgr.write_baseline(baseline_path, current, found_collisions))
        print(f"baseline written: {len(current)} broken target(s) recorded.")
        return 0

    base_targets, _ignored = _demand(_baseline_mgr.load_baseline(baseline_path))
    print(
        f"lean_target_resolution: {len(current)} unbuildable target(s) "
        f"(baseline {len(base_targets)})"
    )

    if comparison.improved:
        shown = ", ".join(comparison.improved[:6])
        suffix = "..." if len(comparison.improved) > 6 else ""
        print(f"\n  {len(comparison.improved)} target(s) IMPROVED: {shown}{suffix}")
        print("  Run --update-baseline to tighten the ratchet.")

    for target in comparison.new_unbuildable:
        print(
            f"\n  [NEW_UNBUILDABLE] {target}\n"
            f"      {current[target]} declared root(s) resolve to no file. "
            f"`lake build {target}` will fail with 'some modules have bad imports'. "
            "Any receipt recording a result for it records a build that cannot run."
        )
    for target in comparison.regressed:
        print(
            f"\n  [REGRESSED] {target}\n"
            f"      unresolvable roots {base_targets.get(target, 0)} -> {current[target]}."
        )
    for name in comparison.new_collisions:
        print(
            f"\n  [NEW_COLLISION] `{name}`\n"
            "      declared as a root by libs with different srcDirs: "
            f"{', '.join(found_collisions[name])}.\n"
            f"      All compile to .lake/build/lib/lean/{name}.olean -- ONE "
            "path. The last build wins and a later import silently gets it, "
            "while lake exits 0 for every one of them."
        )

    if comparison.is_blocking:
        print(
            f"\nFAIL: {len(comparison.new_unbuildable)} new unbuildable, "
            f"{len(comparison.regressed)} regressed, {len(comparison.new_collisions)} new collision(s)."
        )
        return 1
    print("\nPASS (no regression against the baseline).")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
