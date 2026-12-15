"""Thin argparse CLI over the enc_query interface: select / update / ingest.

Usage:
    enc_query select --paper 001 [--theorem SCP-001-02-015] [--category packets] [--gaps]
    enc_query update --paper 001 --sweep-id PO-001-001 --set enc_ref=ENC-0521
    enc_query update --paper 001 --lean-target PO-001-020 --set lean_status=compiled
    enc_query ingest --run <run_dir> | --paper 001
"""

from __future__ import annotations

import argparse
import json
import sys
from pathlib import Path
from typing import List, Optional

from . import paths
from .normalize import normalize
from .query import (
    select,
    update,
    EncWriteRefused,
    WRITABLE_FIELDS,
    _sweep_path,
    _write_json,
)


def _parse_set(items: Optional[List[str]]) -> dict:
    """Parse ``--set k=v`` pairs; refuse any non-allowlisted key (firewall)."""
    out: dict = {}
    for item in items or []:
        if "=" not in item:
            raise SystemExit(f"--set expects k=v, got {item!r}")
        key, _, val = item.partition("=")
        key = key.strip()
        val = val.strip()
        if key not in WRITABLE_FIELDS:
            raise EncWriteRefused(
                f"refusing --set {key!r}: only the sweep layer is writable "
                f"{sorted(WRITABLE_FIELDS)}"
            )
        out[key] = val
    return out


# --------------------------------------------------------------------------- #
# render
# --------------------------------------------------------------------------- #
def _render_select(rep: dict, gaps_only: bool = False) -> str:
    lines: List[str] = []
    if not gaps_only:
        lines.append(f"# Paper {rep['paper']} — sweep ∪ ENC  (run {rep['run_id']})")
        lines.append("")
        lines.append(f"## ENC entries ({len(rep['enc_entries'])})")
        for e in rep["enc_entries"]:
            lines.append(
                f"  {e['id']}  [{e['kind']}]  {e['status']}/{e['lean_status']}  {e['name']}"
            )
        lines.append("")
        lines.append(f"## Sweep packets ({len(rep['packets'])})")
        for p in rep["packets"]:
            ref = f"  -> {p['enc_ref']}" if p.get("enc_ref") else ""
            lines.append(f"  {p['id']}  {p['status']}/{p['strength']}{ref}")
        lines.append("")
        lines.append(f"## Obligations / lean targets ({len(rep['obligations'])})")
        lts = {lt["id"]: lt for lt in rep["lean_targets"]}
        for o in rep["obligations"]:
            lt = lts.get(o["id"], {})
            ref = f"  -> {o['enc_ref']}" if o.get("enc_ref") else ""
            lines.append(
                f"  {o['id']}  [{o['type']}]  lean={lt.get('lean_status', '-')}{ref}"
            )
        lines.append("")
        lines.append(f"## Killed atlas ({len(rep['killed'])})")
        for k in rep["killed"]:
            lines.append(f"  {k['id']}  {k['failure_mode']}")
        lines.append("")

    g = rep["gaps"]
    lines.append("## GAPS")
    lines.append(
        f"  sweep_without_enc ({len(g['sweep_without_enc'])}): "
        + ", ".join(g["sweep_without_enc"])
    )
    lines.append(
        f"  enc_without_sweep ({len(g['enc_without_sweep'])}): "
        + ", ".join(g["enc_without_sweep"])
    )
    lines.append(
        f"  stale_links ({len(g['stale_links'])}): " + ", ".join(g["stale_links"])
    )
    lines.append(
        f"  status_mismatches ({len(g['status_mismatches'])}): "
        + ", ".join(
            f"{m['sweep_id']}({m['strength']})!={m['enc_id']}({m['enc_status']})"
            for m in g["status_mismatches"]
        )
    )
    return "\n".join(lines)


# --------------------------------------------------------------------------- #
# subcommands
# --------------------------------------------------------------------------- #
def _cmd_select(args) -> int:
    rep = select(args.paper, theorem=args.theorem, category=args.category)
    if args.json:
        print(json.dumps(rep, indent=2))
    else:
        print(_render_select(rep, gaps_only=args.gaps))
    return 0


def _cmd_update(args) -> int:
    fields = _parse_set(args.set)
    res = update(
        args.paper,
        sweep_id=args.sweep_id,
        lean_target=args.lean_target,
        enc_ref=fields.get("enc_ref"),
        claim_id=fields.get("claim_id"),
        note=fields.get("note"),
        lean_status=fields.get("lean_status"),
    )
    print(json.dumps(res, indent=2))
    return 0


def _cmd_ingest(args) -> int:
    if args.run:
        run_dir = Path(args.run)
    elif args.paper:
        run_dir = paths.run_dir_for_paper(args.paper)
    else:
        raise SystemExit("ingest needs --run <dir> or --paper NNN")
    idx = normalize(run_dir)
    idx.validate()
    out = _sweep_path(idx.paper)
    _write_json(out, idx.to_dict())
    print(
        f"wrote {out}  ({len(idx.packets)} packets, {len(idx.obligations)} obligations)"
    )
    return 0


def build_parser() -> argparse.ArgumentParser:
    p = argparse.ArgumentParser(
        prog="enc_query", description="SELECT/UPDATE over the ENC sweep layer"
    )
    sub = p.add_subparsers(dest="cmd", required=True)

    sp = sub.add_parser("select", help="join sweep + crosswalk + ENC view")
    sp.add_argument("--paper", required=True)
    sp.add_argument("--theorem", default=None)
    sp.add_argument("--category", default=None)
    sp.add_argument("--gaps", action="store_true", help="print only the GAPS section")
    sp.add_argument("--json", action="store_true")
    sp.set_defaults(func=_cmd_select)

    up = sub.add_parser(
        "update", help="write the sweep layer (crosswalk / lean_status)"
    )
    up.add_argument("--paper", required=True)
    up.add_argument("--sweep-id", dest="sweep_id", default=None)
    up.add_argument("--lean-target", dest="lean_target", default=None)
    up.add_argument(
        "--set", action="append", help="k=v (allowlisted sweep-layer fields only)"
    )
    up.set_defaults(func=_cmd_update)

    ing = sub.add_parser("ingest", help="normalize a run -> paper_NNN.sweep.json")
    ing.add_argument("--run", default=None, help="run directory")
    ing.add_argument("--paper", default=None, help="known paper (resolves the run dir)")
    ing.set_defaults(func=_cmd_ingest)

    return p


def main(argv: Optional[List[str]] = None) -> int:
    # Windows consoles default to cp1252; the render uses non-ASCII glyphs
    # (e.g. the union symbol). Force UTF-8 so output never dies on encoding.
    for stream in (sys.stdout, sys.stderr):
        try:
            stream.reconfigure(encoding="utf-8")  # type: ignore[attr-defined]
        except (AttributeError, ValueError):
            pass
    args = build_parser().parse_args(argv)
    return args.func(args)


if __name__ == "__main__":  # pragma: no cover
    sys.exit(main())
