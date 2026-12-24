"""CLI for DDA and Algorithm Prime package."""

from __future__ import annotations

import argparse
import json

from .oeprmalg0 import Oeprmalg0Packet, run_oeprmalg0
from .dda_demos import ALL_DDA_DEMOS


def main(argv: list[str] | None = None) -> int:
    p = argparse.ArgumentParser(prog="omega_discreate_deformation_algebra")
    sub = p.add_subparsers(dest="cmd", required=True)

    sub.add_parser("list", help="List DDA and Prime demos")
    sub.add_parser("dda-demos", help="Run DDA fused-spec demos 1–9")
    sub.add_parser("oeprmalg0", help="Run a complete OEPRMALG0 toy packet")
    # Deprecated spelling, kept per ADR-009. Registered with no `help=` so it gets no
    # description row in --help while still dispatching. Note `help=argparse.SUPPRESS`
    # does NOT hide a subparser -- argparse prints the literal "==SUPPRESS==".
    sub.add_parser("prime000")
    sub.add_parser(
        "rabbit-intake", help="Run Rabbit prompt intake stack and DDA trace lowering"
    )

    args = p.parse_args(argv)

    if args.cmd == "list":
        print("dda demos: 1..9")
        print("oeprmalg0, rabbit-intake")
        return 0

    if args.cmd == "dda-demos":
        out = [fn() for fn in ALL_DDA_DEMOS]
        print(json.dumps(out, indent=2))
        return 0

    if args.cmd == "rabbit-intake":
        from .rabbit_intake import RabbitIntakePipeline

        pipeline = RabbitIntakePipeline()
        packets = pipeline.build_diagnostic_packet_bundle()
        engine, tape = pipeline.execute_admitted_dda_trace()
        print(
            json.dumps(
                {
                    "prompt": pipeline.prompt,
                    "diagnostic_packet_count": len(packets),
                    "emitted_families": [p.family_id for p in packets],
                    "dda_tape": tape,
                    "terminalized": engine.is_terminalized,
                    "authority_effect": "None",
                },
                indent=2,
            )
        )
        return 0

    if args.cmd in ("oeprmalg0", "prime000"):
        pkt = Oeprmalg0Packet(
            domain="demo",
            carrier="C_fin",
            primitive_difference="delta_0",
            zero_rel="exact_eq",
            justify_cochain=True,
            cochain_square_zero=True,
            phi1=0.0,
            gamma2=0.0,
            observer="obs_declared",
            witnesses=["w1"],
            literature_note="post-terminal only",
        )
        print(json.dumps(run_oeprmalg0(pkt), indent=2, default=str))
        return 0

    return 0
