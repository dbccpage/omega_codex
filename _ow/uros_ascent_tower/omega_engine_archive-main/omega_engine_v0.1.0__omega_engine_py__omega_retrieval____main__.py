"""CLI entry: `python -m omega_retrieval`.

Prints ONE JSON object on stdout for `retrieve`, so an IDE agent can capture and
parse it directly. UTF-8 is forced because the payload carries math glyphs and a
cp1252 Windows console would otherwise raise mid-write.
"""

from __future__ import annotations

import argparse
import json
import sys

from . import descent as _descent
from . import estate as _estate
from . import retrieve as _retrieve
from . import tree as _tree


def main(argv: list[str] | None = None) -> int:
    try:
        sys.stdout.reconfigure(encoding="utf-8")
    except Exception:
        pass

    ap = argparse.ArgumentParser(
        prog="omega_retrieval",
        description="Bounded frontier retrieval over an Anomalon estate. "
        "Returns what the opaque descent reached; it does not rank.",
    )
    sub = ap.add_subparsers(dest="cmd", required=True)

    sub.add_parser("estates", help="list indexable estates")

    pi = sub.add_parser("index", help="build the shard tree for an estate")
    pi.add_argument("--estate", required=True, choices=sorted(_estate.ESTATES))
    pi.add_argument(
        "--branch", type=int, default=_tree.DEFAULT_BRANCH, help="fan-out (>= 2)"
    )
    pi.add_argument(
        "--leaf", type=int, default=_tree.DEFAULT_LEAF, help="leaf capacity (>= 1)"
    )

    pr = sub.add_parser("retrieve", help="descend and return the reached frontier")
    pr.add_argument("--estate", required=True, choices=sorted(_estate.ESTATES))
    pr.add_argument("--query", required=True)
    pr.add_argument("--budget", type=int, default=6000, help="max tokens to load")
    pr.add_argument(
        "--max-leaves",
        type=int,
        default=_descent.DEFAULT_MAX_LEAVES,
        help="GLOBAL cap on leaves reached across the whole descent",
    )
    pr.add_argument(
        "--max-pages",
        type=int,
        default=_descent.DEFAULT_MAX_PAGES,
        help="GLOBAL cap on pages opened",
    )
    pr.add_argument(
        "--payload",
        action="store_true",
        help="include payload text (default: metadata only)",
    )

    args = ap.parse_args(argv)

    if args.cmd == "estates":
        for name in sorted(_estate.ESTATES):
            e = _estate.ESTATES[name]
            ok = (_estate.REPO_ROOT / e["root"]).is_dir()
            print(f"{'ok  ' if ok else 'MISS'} {name:<13} {e['kind']:<6} {e['root']}")
        return 0

    if args.cmd == "index":
        try:
            doc = _retrieve.build_index(args.estate, args.branch, args.leaf)
        except (_tree.TreeParamError, _estate.EstateRefusal) as exc:
            print(f"SCHEMA_INVALID: {exc}", file=sys.stderr)
            return 2
        c = doc["structural_checks"]
        m = c["metrics"]
        print(
            f"indexed '{args.estate}': {m['n']} loci -> {m['leaves']} leaves, depth {m['depth']}"
        )
        print(
            f"  structural: root={c['root_defined']} coverage={c['union_coverage']} "
            f"leaf_cap={c['leaf_capacity_respected']} fanout={c['fanout_respected']} "
            f"single_parent={c['single_parent']}"
        )
        print(
            f"  Def 007C.1 evaluated: {c['def_007c1_evaluated']} ({c['def_007c1_note']})"
        )
        print(f"  snapshot={doc['snapshot'][:16]}…  estate_root={doc['estate_root']}")
        return 0

    if args.cmd == "retrieve":
        out = _retrieve.retrieve(
            args.estate, args.query, args.budget, args.max_leaves, args.max_pages
        )
        if not args.payload:
            out = dict(out)
            out["payload"] = [
                {k: v for k, v in p.items() if k != "text"}
                for p in out.get("payload", [])
            ]
        print(json.dumps(out, indent=2, ensure_ascii=False))
        return 0
    return 1


if __name__ == "__main__":
    raise SystemExit(main())
