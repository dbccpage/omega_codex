#!/usr/bin/env python3
"""Unified CLI for governance-research-paper-edit-publish.

Commands:
  scaffold           Create a new canonical paper package from template
  align              Align an existing paper package with canonical tools
  rebuild            Harmonize derived artifacts (figures, census, manifests, zip)
  verify             Run full omega-paper-review-swarm review
  republication-gate Run Stage Ω 52-point republication gate
  publish            Harmonize and verify gate readiness for Zenodo deposit

AuthorityEffect: None.
"""

from __future__ import annotations

import argparse
import json
import sys
from pathlib import Path

from .rebuild import rebuild_package
from .scaffold import align_paper_package, scaffold_paper_package


def _configure_console_utf8() -> None:
    for stream in (sys.stdout, sys.stderr):
        reconfigure = getattr(stream, "reconfigure", None)
        if reconfigure is not None:
            try:
                reconfigure(encoding="utf-8")
            except (OSError, ValueError):
                pass


def main() -> int:
    _configure_console_utf8()
    parser = argparse.ArgumentParser(
        description="Unified CLI for Paper Edition, Harmonization, and Republication"
    )
    subparsers = parser.add_subparsers(dest="subcommand", required=True)

    # scaffold
    scaffold_p = subparsers.add_parser("scaffold", help="Scaffold a new paper package from template")
    scaffold_p.add_argument("--dest", required=True, help="Destination directory path")
    scaffold_p.add_argument("--slug", required=True, help="Paper slug (lowercase, e.g. coda_gtla)")
    scaffold_p.add_argument("--title", required=True, help="Full monograph title")
    scaffold_p.add_argument("--layer", default="FOC", help="CODA operational layer (default: FOC)")
    scaffold_p.add_argument("--subtitle", help="Descriptive subtitle")
    scaffold_p.add_argument("--date", help="Publication date YYYY-MM-DD")

    # align
    align_p = subparsers.add_parser("align", help="Align existing paper package with canonical tools")
    align_p.add_argument("--paper-path", required=True, help="Paper package directory")

    # rebuild
    rebuild_p = subparsers.add_parser("rebuild", help="Harmonize derived artifacts (figures, census, manifests, zip)")
    rebuild_p.add_argument("--paper-path", required=True, help="Paper package directory")
    rebuild_p.add_argument("--verbose", action="store_true", help="Print verbose execution log")

    # verify
    verify_p = subparsers.add_parser("verify", help="Run omega-paper-review-swarm review")
    verify_p.add_argument("--paper-path", required=True, help="Paper package directory")
    verify_p.add_argument("--output", help="Output path for review receipt JSON")

    # republication-gate
    gate_p = subparsers.add_parser("republication-gate", help="Run Stage Ω 52-point republication gate")
    gate_p.add_argument("--paper-path", required=True, help="Paper package directory")
    gate_p.add_argument("--output", help="Output path for gate receipt JSON")

    # publish
    publish_p = subparsers.add_parser("publish", help="Harmonize and verify readiness for deposit")
    publish_p.add_argument("--paper-path", required=True, help="Paper package directory")
    publish_p.add_argument("--output", help="Output path for publication envelope receipt JSON")

    args = parser.parse_args()

    if args.subcommand == "scaffold":
        dest = Path(args.dest)
        created = scaffold_paper_package(
            dest_dir=dest,
            slug=args.slug,
            title=args.title,
            layer=args.layer,
            subtitle=args.subtitle,
            publication_date=args.date,
        )
        print(f"OK: Scaffolded paper package '{args.slug}' at {dest} ({len(created)} files)")
        return 0

    elif args.subcommand == "align":
        paper_dir = Path(args.paper_path)
        synced = align_paper_package(paper_dir)
        print(f"OK: Aligned {paper_dir.name} ({len(synced)} actions)")
        for s in synced:
            print(f"  - {s}")
        return 0

    elif args.subcommand == "rebuild":
        paper_dir = Path(args.paper_path)
        res = rebuild_package(paper_dir, verbose=args.verbose)
        if not args.verbose:
            print(json.dumps(res, indent=2))
        return 0 if res["success"] else 1

    elif args.subcommand == "verify":
        # Import paper_review cli run_all
        from anomalon.omega_engine.research_papers.use_cases.paper_review.cli import run_all
        receipt = run_all(
            paper_path_input=args.paper_path,
            output_path=args.output,
            verbose=True,
        )
        return 0 if receipt.overall_status == "PASS" else 1

    elif args.subcommand == "republication-gate":
        from anomalon.omega_engine.research_papers.use_cases.paper_review.cli import (
            resolve_paper_paths,
            run_republication_gate,
        )
        paper_dir, monograph = resolve_paper_paths(args.paper_path)
        gate = run_republication_gate(paper_dir, monograph)
        print(json.dumps(gate.details, indent=2))
        return 0 if gate.status == "PASS" else 1

    elif args.subcommand == "publish":
        paper_dir = Path(args.paper_path)
        print(f"Step 1: Harmonizing derived release artifacts for {paper_dir.name}...")
        rebuild_res = rebuild_package(paper_dir, verbose=True)
        if not rebuild_res["success"]:
            print("FAIL: Rebuild and harmonization failed prior to gate.")
            return 1

        print("Step 2: Executing Stage Ω Severe Zenodo Republication Referee Gate...")
        from anomalon.omega_engine.research_papers.use_cases.paper_review.cli import (
            resolve_paper_paths,
            run_republication_gate,
        )
        p_dir, monograph = resolve_paper_paths(str(paper_dir))
        gate = run_republication_gate(p_dir, monograph)

        if gate.status != "PASS":
            print(f"FAIL: Republication gate rejected package: {gate.status}")
            for err in gate.errors:
                print(f"  - {err}")
            return 1

        print("Step 3: Emitting Zenodo publication envelope receipt...")
        receipt_data = {
            "receipt_schema": "omega.paper_publication_envelope.v1",
            "paper_dir": str(p_dir),
            "monograph": str(monograph),
            "gate_status": gate.status,
            "promotion_firewall": "READY_FOR_AUTHOR_SIGN_OFF",
            "authority_effect": "None",
        }
        if args.output:
            out_p = Path(args.output).resolve()
            out_p.parent.mkdir(parents=True, exist_ok=True)
            out_p.write_text(json.dumps(receipt_data, indent=2), encoding="utf-8")
            print(f"OK: Publication envelope receipt written to {out_p}")
        else:
            print(json.dumps(receipt_data, indent=2))

        print("HALTED at human-promotion-firewall: Deposit ready for human author review and Zenodo upload.")
        return 0

    return 0


if __name__ == "__main__":
    sys.exit(main())
