"""
CLI for RIP PaperRunGraph + increment pad + program profiles + merge-apply.

  python -m omega_engine_woland.entrypoints.research.plan_cli plan <paper> [--program foc-po]
  python -m omega_engine_woland.entrypoints.research.plan_cli programs
  python -m omega_engine_woland.entrypoints.research.plan_cli increment <paper> --residual ID
  python -m omega_engine_woland.entrypoints.research.plan_cli adversary <pad>
  python -m omega_engine_woland.entrypoints.research.plan_cli merge-check <pad> [--accept]
  python -m omega_engine_woland.entrypoints.research.plan_cli merge-apply <pad> --accept

Research stages are retained workflows, not the seven-act Woland bout. Historical
receipt schemas remain unchanged. ACCEPT and apply stay fenced until P3-07D/P3-07A.

Origin: omega_engine_woland.entrypoints.research.plan_cli.
claim: this CLI orchestrates retained research workflows and does not grant ACCEPT or apply.
AuthorityEffect: None. Default --increment no.
"""

from __future__ import annotations

import argparse
import json
import sys
from pathlib import Path

from omega_engine_woland.domain.research.paper_run_graph import PaperRunGraphError
from omega_engine_woland.infrastructure.research.carrier_adapter import (
    archive_readiness_report,
    list_program_ids,
    load_skill_program_map,
    resolve_program_id,
)
from omega_engine_woland.infrastructure.research.increment_pad import (
    load_pad,
    open_or_plan,
    refuse_merge_unless_ready,
    run_py_adversary,
)
from omega_engine_woland.use_cases.research.code_plan import plan_software
from omega_engine_woland.use_cases.research.merge_apply import merge_apply
from omega_engine_woland.use_cases.research.paper_plan import plan_with_program


def _print_labeled(prefix: str, items) -> None:
    for item in items or []:
        print(f"{prefix}{item}")


def _print_program(program) -> None:
    if program:
        print(f"  program: {program.get('id')}")


def _print_pad(pad) -> None:
    if not pad:
        return
    print(f"  pad_id: {pad.get('pad_id')}")
    print(f"  pad_root: {pad.get('pad_root')}")
    print(f"  residual_id: {pad.get('residual_id')}")
    print(f"  lanes: {pad.get('lanes')}")
    print(f"  adversary_status: {pad.get('adversary_status')}")
    _print_labeled("  pad_note: ", pad.get("adversary_notes"))


def _plan_banner(increment_yes: bool) -> str:
    if increment_yes:
        return "RIP plan + increment pad"
    return "RIP plan (read-only)"


def _plan_footer(increment_yes: bool) -> str:
    if increment_yes:
        return "INCREMENT_PAD_OK"
    return "PLAN_OK"


def _print_plan_human(payload: dict) -> None:
    plan = payload.get("plan") or payload
    increment_yes = payload.get("increment") == "yes"
    print(_plan_banner(increment_yes))
    print(f"  increment: {payload.get('increment', 'no')}")
    _print_program(payload.get("program"))
    print(f"  carrier_hash: {plan.get('carrier_hash')}")
    graph = plan.get("graph") or {}
    print(f"  claims: {graph.get('claim_count')}")
    print(f"  obligations: {graph.get('obligation_count')}")
    print(f"  required_stages: {plan.get('required_stage_ids')}")
    print(f"  skipped_stages: {plan.get('skipped_stage_ids')}")
    print(f"  authority_effect: {plan.get('authority_effect')}")
    _print_labeled("  note: ", plan.get("uncovered_notes"))
    _print_pad(payload.get("pad"))
    print(_plan_footer(increment_yes))


def _reconfigure_stdout() -> None:
    try:
        sys.stdout.reconfigure(encoding="utf-8")
    except Exception:
        pass


def _build_parser() -> argparse.ArgumentParser:
    ap = argparse.ArgumentParser(
        prog="omega_engine_woland.entrypoints.research.plan_cli",
        description="RIP plan / increment / program / merge-apply (AuthorityEffect None).",
    )
    sub = ap.add_subparsers(dest="cmd", required=True)

    plan = sub.add_parser(
        "plan", help="Freeze carrier + plan; optional --program / --increment"
    )
    plan.add_argument("paper_path", type=Path)
    plan.add_argument("--rounds", type=int, default=1)
    plan.add_argument(
        "--program",
        default="",
        help="Host program profile id (e.g. foc-po, qm) — data not skills",
    )
    plan.add_argument("--increment", choices=("yes", "no"), default="no")
    plan.add_argument("--residual", default="")
    plan.add_argument("--lanes", default="prose,py")
    plan.add_argument("--no-adversary", action="store_true")
    plan.add_argument(
        "--dev-only",
        "--dev",
        action="store_true",
        help="Dev-only mode: skip paper-build (stage 5) and OMC red team (stage Ω)",
    )
    plan.add_argument("--json", action="store_true")
    plan.add_argument("-o", "--output", type=Path, default=None)

    sub.add_parser("programs", help="List known host program profile ids")
    sub.add_parser(
        "skill-map",
        help="Show rip-program-* skill → profile map",
    )
    sub.add_parser(
        "archive-readiness",
        help="Report whether rip-program skills have host twins (ARCHIVE only; never delete)",
    )
    sub.add_parser(
        "cull-readiness",
        help="Alias of archive-readiness (never deletes)",
    )

    inc = sub.add_parser("increment", help="plan --increment yes")
    inc.add_argument("paper_path", type=Path)
    inc.add_argument("--residual", required=True)
    inc.add_argument("--lanes", default="prose,py")
    inc.add_argument("--rounds", type=int, default=1)
    inc.add_argument("--no-adversary", action="store_true")
    inc.add_argument("--json", action="store_true")
    inc.add_argument("-o", "--output", type=Path, default=None)

    adv = sub.add_parser("adversary", help="Re-run py adversary on pad")
    adv.add_argument("pad_root", type=Path)
    adv.add_argument("--json", action="store_true")

    gate = sub.add_parser("merge-check", help="Gate only (no file copy)")
    gate.add_argument("pad_root", type=Path)
    gate.add_argument("--accept", action="store_true")

    apply = sub.add_parser(
        "merge-apply",
        help="Refused compatibility operation; canonical apply P3-07A is not delivered",
    )
    apply.add_argument("pad_root", type=Path)
    apply.add_argument("--accept", action="store_true", help="Required human/host ACCEPT")
    apply.add_argument("--lanes", default="", help="Optional subset; default = pad lanes")
    apply.add_argument("--operator-id", default="human")
    apply.add_argument("--json", action="store_true")
    return ap


def _cmd_programs(_args) -> int:
    ids = list_program_ids()
    shown = ", ".join(ids) if ids else "(none)"
    print("programs:", shown)
    return 0


def _cmd_skill_map(_args) -> int:
    data = load_skill_program_map()
    mappings = data.get("mappings") or {}
    print("skill_program_map:")
    for key in sorted(mappings):
        print(f"  {key} -> {mappings[key]}")
    return 0


def _print_archive_status(report) -> None:
    if report.get("all_archive_ready"):
        print("ARCHIVE_READY")
    else:
        print("ARCHIVE_NOT_READY")
    if report.get("skills_culled"):
        print("SKILLS_CULLED")
        return
    if report.get("delete_forbidden", True):
        print("DELETE_FORBIDDEN")


def _cmd_archive(_args) -> int:
    from omega_engine_woland.infrastructure.research.carrier_adapter import (
        guess_repo_root,
    )

    report = archive_readiness_report(
        skills_dir=guess_repo_root(Path.cwd()) / "omega_engine_operads" / "skills"
    )
    print(json.dumps(report, indent=2, sort_keys=True))
    _print_archive_status(report)
    return 0


def _write_or_print(text: str, output) -> None:
    if output:
        output.write_text(text + "\n", encoding="utf-8")
        return
    print(text)


def _print_code_plan(payload) -> None:
    plan = payload.get("plan") or {}
    print("CODE plan (software / ODASDS twin)")
    print(f"  program: {payload.get('program', {}).get('id')}")
    print(f"  target: {plan.get('target_path')}")
    print(f"  target_hash: {plan.get('target_hash')}")
    print(f"  required_stages: {plan.get('required_stage_ids')}")
    print(f"  authority_effect: {plan.get('authority_effect')}")
    _print_labeled("  note: ", plan.get("notes"))
    print("CODE_PLAN_OK")


def _emit_code_plan(args, payload) -> None:
    if args.json:
        _write_or_print(json.dumps(payload, indent=2, sort_keys=True), args.output)
        return
    _print_code_plan(payload)


def _resolved_program_id(program: str) -> str:
    try:
        return resolve_program_id(program)
    except PaperRunGraphError:
        return (program or "").strip().lower()


def _reject_software_increment(args) -> None:
    if args.increment == "yes":
        raise PaperRunGraphError(
            "software program does not support --increment yes "
            "(CODE path; use paper programs for increment pads)"
        )


def _maybe_software_plan(args):
    # SCALE-006: software specialization uses CODE plan (not paper freeze)
    if not args.program:
        return None
    if _resolved_program_id(args.program) != "software":
        return None
    _reject_software_increment(args)
    payload = plan_software(args.paper_path, program_id="software")
    _emit_code_plan(args, payload)
    return 0


def _plan_body(payload):
    return {key: value for key, value in payload.items() if key != "program"}


def _annotate_increment(args, payload):
    if not args.program:
        return payload
    prog = plan_with_program(args.paper_path, args.program, rounds=args.rounds)
    payload["program"] = prog.get("program")
    payload["plan"] = _plan_body(prog)
    return payload


def _plan_with_increment(args):
    payload = open_or_plan(
        args.paper_path,
        increment="yes",
        residual_id=args.residual,
        lanes=getattr(args, "lanes", "prose,py"),
        rounds=args.rounds,
        run_adversary=not getattr(args, "no_adversary", False),
        dev_only=args.dev_only,
    )
    return _annotate_increment(args, payload)


def _plan_program_only(args):
    payload = plan_with_program(args.paper_path, args.program, rounds=args.rounds)
    return {
        "increment": "no",
        "authority_effect": "None",
        "plan": _plan_body(payload),
        "program": payload.get("program"),
        "pad": None,
    }


def _plan_plain(args):
    return open_or_plan(
        args.paper_path,
        increment="no",
        residual_id="",
        lanes=getattr(args, "lanes", "prose,py"),
        rounds=args.rounds,
        run_adversary=False,
        dev_only=args.dev_only,
    )


def _cmd_plan(args):
    handled = _maybe_software_plan(args)
    if handled is not None:
        return handled
    if args.increment == "yes":
        return _plan_with_increment(args)
    if args.program:
        return _plan_program_only(args)
    return _plan_plain(args)


def _cmd_increment(args):
    return open_or_plan(
        args.paper_path,
        increment="yes",
        residual_id=args.residual,
        lanes=args.lanes,
        rounds=args.rounds,
        run_adversary=not args.no_adversary,
    )


def _cmd_adversary(args):
    pad = run_py_adversary(load_pad(args.pad_root))
    return {
        "increment": "yes",
        "pad": pad.to_dict(),
        "authority_effect": "None",
    }


def _cmd_merge_check(args) -> int:
    pad = load_pad(args.pad_root)
    refuse_merge_unless_ready(pad, authorizer_accept=bool(args.accept))
    if getattr(args, "json", False):
        print(json.dumps(
            {
                "merge_gate": "ok",
                "pad_id": pad.pad_id,
                "authority_effect": "None",
            },
            indent=2,
        ))
    else:
        print("MERGE_GATE_OK")
    return 0


def _merge_lanes(lanes: str):
    if not lanes:
        return None
    return [item.strip() for item in lanes.split(",") if item.strip()]


def _print_merge_apply(payload) -> None:
    copied = payload.get("files_copied") or []
    print(f"merge_apply target: {payload.get('target_dir')}")
    print(f"files_copied: {len(copied)}")
    _print_labeled("  ", copied)
    print("MERGE_APPLY_OK")


def _cmd_merge_apply(args) -> int:
    rec = merge_apply(
        args.pad_root,
        authorizer_accept=bool(args.accept),
        lanes=_merge_lanes(args.lanes),
        operator_id=str(args.operator_id),
    )
    payload = rec.to_dict()
    if args.json:
        print(json.dumps(payload, indent=2, sort_keys=True))
    else:
        _print_merge_apply(payload)
    return 0


_HANDLERS = {
    "programs": _cmd_programs,
    "skill-map": _cmd_skill_map,
    "archive-readiness": _cmd_archive,
    "cull-readiness": _cmd_archive,
    "plan": _cmd_plan,
    "increment": _cmd_increment,
    "adversary": _cmd_adversary,
    "merge-check": _cmd_merge_check,
    "merge-apply": _cmd_merge_apply,
}


def _dispatch(ap, args):
    handler = _HANDLERS.get(args.cmd)
    if handler is None:
        ap.error(f"unknown cmd {args.cmd}")
        return 2
    return handler(args)


def _normalize_plan_payload(args, payload):
    if args.cmd not in ("plan", "increment"):
        return payload
    if "plan" in payload:
        return payload
    if "carrier_hash" not in payload:
        return payload
    return {
        "increment": "no",
        "authority_effect": "None",
        "plan": payload,
        "pad": None,
    }


def _write_output(out, text: str) -> None:
    if not out:
        return
    out.parent.mkdir(parents=True, exist_ok=True)
    out.write_text(text + "\n", encoding="utf-8")


def _print_adversary(payload) -> int:
    pad = payload["pad"]
    status = pad.get("adversary_status")
    print(f"adversary_status: {status}")
    print(f"pad_root: {pad.get('pad_root')}")
    if status == "pass":
        print("ADVERSARY_OK")
    else:
        print("ADVERSARY_FAIL")
    if status in ("pass", "skipped"):
        return 0
    return 1


def _wants_machine_text(args, out) -> bool:
    if getattr(args, "json", False):
        return True
    return bool(out)


def _present(args, payload) -> int:
    payload = _normalize_plan_payload(args, payload)
    text = json.dumps(payload, indent=2, sort_keys=True)
    out = getattr(args, "output", None)
    _write_output(out, text)
    if _wants_machine_text(args, out):
        if not out:
            print(text)
        return 0
    if args.cmd == "adversary":
        return _print_adversary(payload)
    _print_plan_human(payload)
    return 0


def main(argv: list[str] | None = None) -> int:
    from omega_engine_woland.runtime import wire_research_protocols

    wire_research_protocols()
    _reconfigure_stdout()
    ap = _build_parser()
    args = ap.parse_args(argv)
    try:
        outcome = _dispatch(ap, args)
    except PaperRunGraphError as exc:
        print(f"RIP_FAIL: {exc}", file=sys.stderr)
        return 1
    if isinstance(outcome, int):
        return outcome
    return _present(args, outcome)


if __name__ == "__main__":
    raise SystemExit(main())
