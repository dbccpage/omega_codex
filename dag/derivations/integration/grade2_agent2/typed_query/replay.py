"""Replay the source fixtures and the missing-column controls on both contracts."""

import argparse
import json
import subprocess
import sys
from dataclasses import replace
from pathlib import Path


PFP_REVISION = "8050c66900899771766f33e8f5fdd200b7dd9120"


def check_source(root):
    paths = ("ops/operations/domain/level_engine_context.py",
             "ops/operations/use_cases/level_engine", "ops/governance/contracts/level_engine/v2",
             "pfp/infrastructure/tower_research/level_engine",
             "pfp/infrastructure/tower_evidence/level_engine/v1")
    git = ["git", "-C", str(root)]
    subprocess.run([*git, "diff", "--quiet", PFP_REVISION, "--", *paths], check=True)
    extra = subprocess.check_output([*git, "ls-files", "--others", "--exclude-standard", "--", *paths])
    if extra.strip():
        raise ValueError("Untracked files in the PFP replay inputs: " + extra.decode())


def check(actual, expected, label):
    if actual != expected:
        raise ValueError(f"{label}: expected {expected!r}, got {actual!r}")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("pfp", type=Path)
    parser.add_argument("vendor", type=Path)
    args = parser.parse_args()
    root = args.pfp.resolve()
    check_source(root)
    sys.path[1:1] = [str(root), str(root / "ops")]
    from operations.domain.level_engine_context import configure_context, configure_vendor_import_scope
    from pfp.infrastructure.tower_research.level_engine.context import installed_context
    from pfp.infrastructure.tower_research.level_engine.vendor_loading import vendor_import_scope

    configure_context(installed_context(governance_root=root / "ops/governance/contracts/level_engine/v2",
                                        vendor_root=args.vendor.resolve()))
    configure_vendor_import_scope(vendor_import_scope)
    from operations.use_cases.level_engine.research_engine import level
    import spec as corrected

    source = corrected.original
    payload = root / "pfp/infrastructure/tower_evidence/level_engine/v1/payload/typed_queries"
    fixtures = level.load_fixtures(payload)
    expected = json.loads((payload / "expect.json").read_text(encoding="utf-8"))
    pos = next(f for f in fixtures if f.fid == "pos")
    check({f.fid for f in fixtures}, set(expected), "source fixture IDs")

    def verdict(model, fixture):
        return level.decide_fixture(model, fixture).code

    for fixture in fixtures:
        old = verdict(source, fixture)
        new = verdict(corrected, fixture)
        check(old, expected[fixture.fid]["code"], fixture.fid)
        if fixture.fid == "own_neg":
            # The foreign column in this fixture also lacks its type.
            check(set(new.removeprefix("FAILS:").split(",")),
                  set(old.removeprefix("FAILS:").split(",")) | {"variable_column_typed"}, fixture.fid)
        else:
            check(new, old, fixture.fid)
        print(f"{fixture.fid}: {old} -> {new}")

    def control(name, tuples, failure):
        fixture = replace(pos, structure=replace(pos.structure, tuples=tuple(tuples)))
        check(source.found(fixture.structure), {(1,)}, name + " recomputed join")
        check(source.claimed(fixture.structure), {(1,)}, name + " claimed join")
        old, new = verdict(source, fixture), level.decide_fixture(corrected, fixture)
        check(old, "ACCEPT", name + " legacy")
        check(new.code, failure, name + " corrected")
        phase = "PASS" if failure == "ACCEPT" else "NOT_EVALUATED"
        check(dict(new.decoded)["answers_exact"], phase, name + " evaluation phase")
        print(f"{name}: {old} -> {new.code}, answers_exact={phase}")

    rows = pos.structure.tuples
    control("typed_join", rows, "ACCEPT")
    control("untyped_join", [r for r in rows if r[0] != "typed"],
            "FAILS:constant_column_typed,variable_column_typed")
    # Replace the first atom's ?y with b. Column 6 now occurs only as a
    # constant binding, and column 5 only as a variable binding. The join is a.
    split = [("binds_const", (9, 6, 2)) if r == ("binds_var", (9, 6, 12)) else r for r in rows]
    control("split_bindings", split, "ACCEPT")
    control("untyped_constant_only", [r for r in split if r != ("typed", (6, 0))],
            "FAILS:constant_column_typed")
    control("untyped_variable_only", [r for r in split if r != ("typed", (5, 0))],
            "FAILS:variable_column_typed")


if __name__ == "__main__":
    main()
