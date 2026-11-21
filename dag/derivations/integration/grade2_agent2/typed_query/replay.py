"""Replay the source fixtures and the missing-column controls on both contracts."""

import argparse
import json
import subprocess
import sys
from dataclasses import replace
from pathlib import Path


PFP_REVISION = "8050c66900899771766f33e8f5fdd200b7dd9120"


def check_source(root, payload):
    paths = {"ops/governance/contracts/level_engine/v2/PINS.json"}
    for name in ("instance.json", "mutation.json", "expect.json"):
        paths.add((payload / name).relative_to(root).as_posix())
    for name, module in sys.modules.copy().items():
        if name.split(".")[0] in {"pfp", "operations"} and getattr(module, "__file__", None):
            paths.add(Path(module.__file__).resolve().relative_to(root).as_posix())
    git = ["git", "-C", str(root)]
    pinned = subprocess.check_output([*git, "ls-tree", "-r", "--name-only", PFP_REVISION,
                                      "--", *sorted(paths)], text=True).splitlines()
    check(set(pinned), paths, "source paths in pinned PFP tree")
    subprocess.run([*git, "diff", "--quiet", PFP_REVISION, "--", *sorted(paths)], check=True)


def check(actual, expected, label):
    if actual != expected:
        raise ValueError(f"{label}: expected {expected!r}, got {actual!r}")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("pfp", type=Path)
    parser.add_argument("vendor", type=Path)
    args = parser.parse_args()
    root = args.pfp.resolve()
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
        if new.satisfied:
            check(corrected.describe(fixture.structure), {"answers": [[1]]}, name + " report")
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

    # Insert a second type immediately after type 0 in the finite carrier.
    # Both types contain a,b,c, so membership cannot account for either refusal.
    check(pos.structure.sorts[0], ("type", 1), "initial type carrier")
    sorts = (("type", 2), *pos.structure.sorts[1:])

    def two_types(name, bindings, typings, expected_code):
        tuples = [(rel, tuple(i + 1 if i else 0 for i in ids))
                  for rel, ids in bindings if rel != "typed"]
        tuples.extend(("member", (v, 1)) for v in (2, 3, 4))
        tuples.extend(("typed", pair) for pair in typings)
        fixture = replace(pos, structure=replace(pos.structure, sorts=sorts, tuples=tuple(tuples)))
        check(source.found(fixture.structure), {(2,)}, name + " recomputed join")
        for model in (source, corrected):
            check(verdict(model, fixture), expected_code, name)
        print(f"{name}: {expected_code}")

    separate = [(6, 0), (7, 1)]
    independent = [("binds_const", (10, 5, 2)) if r == ("binds_var", (10, 5, 12)) else r
                   for r in split]
    independent.append(("binds_var", (9, 6, 12)))
    two_types("distinct_variable_types", independent, separate, "ACCEPT")
    two_types("shared_variable_type_conflict", rows, separate, "FAILS:one_type")
    two_types("nonfunctional_column_types", rows, [(c, t) for c in (6, 7) for t in (0, 1)],
              "FAILS:one_typed")
    check_source(root, payload)


if __name__ == "__main__":
    main()
