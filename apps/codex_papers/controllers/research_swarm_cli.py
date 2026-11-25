"""Command-line interface for the Omega Engine Research Swarm.

The research swarm is a specialisation of the Woland base swarm, built by Woland's
composition root. ``run`` evaluates CODA and LGGR through the swarm's ports, runs a
native seven-act bout (a fixture bout unless ``--provider`` is given), and seals and
persists the evidence envelope. Any refusal exits with status 1.

AuthorityEffect: None.
"""

from __future__ import annotations

import argparse
import hashlib
import json
import sys
from datetime import datetime, timezone
from fractions import Fraction
from pathlib import Path

from apps.codex_papers.domain.rop.result import Err, Refusal


def parse_args(argv: list[str]) -> argparse.Namespace:
    parser = argparse.ArgumentParser(
        prog="python -m apps.codex_papers.controllers.research_swarm_cli",
        description="Single Point of Entry (SPOE) for the Omega Engine Research Swarm.",
    )
    parser.add_argument(
        "--repo-root", default=None, help="Intelligence root (default: the resolved repository root)"
    )
    parser.add_argument("--provider", default=None, help="Seat provider for a live bout")
    parser.add_argument("--model", default=None, help="Model override for a live bout")
    subparsers = parser.add_subparsers(dest="command", required=True)

    run_parser = subparsers.add_parser("run", help="Run CODA, LGGR and a Woland bout; seal the envelope.")
    run_parser.add_argument("--task-id", default="research_task_001", help="Unique identifier for research task")
    run_parser.add_argument("--objective", required=True, help="Research hypothesis or derivation objective")
    run_parser.add_argument("--carrier-type", default="cochain", help="Mathematical carrier structure")
    run_parser.add_argument("--vector", nargs="+", default=["2", "3", "0"], help="Input cochain vector over Q")
    run_parser.add_argument(
        "--local-red", action="store_true", help="Set every local evaluator to 0 (default: all 1)"
    )
    run_parser.add_argument("--global-evaluator", type=int, default=1, choices=[0, 1], help="Global evaluator outcome")

    coda_parser = subparsers.add_parser("audit-coda", help="Execute standalone CODA 9-layer exact rational evaluation.")
    coda_parser.add_argument("--vector", nargs="+", required=True, help="Input cochain vector over Q (e.g. 2 3 5)")

    lggr_parser = subparsers.add_parser("audit-lggr", help="Execute standalone LGGR gluing and detector adequacy check.")
    lggr_parser.add_argument("--local", nargs="+", required=True, help="Local evaluator names=values (e.g. e1=1 e2=1)")
    lggr_parser.add_argument("--global-val", type=int, required=True, choices=[0, 1], help="Global evaluator verdict")
    lggr_parser.add_argument(
        "--soundness", default=None,
        help="JSON file {\"d\": [[...]], \"q\": [[...]]} of exact rationals; decided by lggr_v::check_soundness",
    )

    return parser.parse_args(argv)


def _refused(refusal: Refusal) -> int:
    print(json.dumps({"status": "REFUSED", "error": {"code": refusal.code, "message": refusal.message}}))
    return 1


def _default_carrier(n: int):
    from fractions import Fraction
    d0 = [[Fraction(-1 if j == i else 1 if j == i + 1 else 0) for j in range(n + 1)] for i in range(n)]
    d1: list[list[Fraction]] = []
    return d0, d1


def main(argv: list[str] | None = None) -> int:
    args = parse_args(sys.argv[1:] if argv is None else argv)
    try:
        from omega_engine_woland.domain.swarm_models import ResearchTaskContractV1, str_to_fraction
        from omega_engine_woland.runtime import build_woland_swarm
        from omega_engine_woland.use_cases.base_swarm.specializations import RESEARCH_PROFILE_V01
        from omega_engine_woland.use_cases.base_swarm.woland_swarm import OmegaEngineWolandSwarm

        swarm = build_woland_swarm(
            OmegaEngineWolandSwarm,
            specialization=RESEARCH_PROFILE_V01,
            repo_root=args.repo_root,
            provider=args.provider,
            model=args.model,
        )
    except (ImportError, OSError, RuntimeError, TypeError, ValueError) as exc:
        code = getattr(exc, "code", "WOLAND_SWARM_UNAVAILABLE")
        return _refused(Refusal(str(code), str(exc), "research_swarm_cli"))

    if args.command == "run":
        contract = ResearchTaskContractV1(
            task_id=args.task_id,
            objective=args.objective,
            carrier_type=args.carrier_type,
            declared_regime="Reading_L",
            budget_max_steps=swarm.SPECIALIZATION.budget.compute_budget,
            created_timestamp=datetime.now(timezone.utc).isoformat(),
        )
        verdict = 0 if args.local_red else 1
        d0 = [[Fraction(1)], [Fraction(0)], [Fraction(0)]] if len(args.vector) == 3 else _default_carrier(len(args.vector))[0]
        d1 = [[Fraction(0), Fraction(0), Fraction(1)]] if len(args.vector) == 3 else _default_carrier(len(args.vector))[1]
        carrier = {
            "vertices": ["a", "b"],
            "edges": [["a", "b"], ["b", "a"]],
            "matrices": [[["1", "1"], ["0", "1"]], [["1", "0"], ["0", "1"]]],
            "cycle": [0, 1],
            "edge_threshold": "1",
            "cycle_threshold": "0",
        }
        sealed = swarm.run_research_envelope(
            contract,
            x_vector=[str_to_fraction(v) for v in args.vector],
            local_evaluators={"unit_1": verdict, "unit_2": verdict},
            global_evaluator=args.global_evaluator,
            coboundary_d0=d0,
            coboundary_d1=d1,
            lggr_carrier=carrier,
            fixture_mode=args.provider is None,
        )
        if isinstance(sealed, Err):
            return _refused(sealed.error)
        envelope = sealed.value
        print(json.dumps(envelope.to_dict(), indent=2, sort_keys=True))
        return 0

    if args.command == "audit-coda":
        d0, d1 = _default_carrier(len(args.vector))
        binding = {
            "source_id": "cli:audit-coda",
            "candidate_id": hashlib.sha256(" ".join(args.vector).encode("utf-8")).hexdigest(),
            "question": "Is the rational cochain vector bounded under CODA-FOC?",
            "operation_id": "woland.coda-finite-evaluate.v1",
            "checker_id": "coda_audit.v1",
        }
        coda = swarm.evaluate_coda(
            "coda_audit",
            [str_to_fraction(v) for v in args.vector],
            coboundary_d0=d0,
            coboundary_d1=d1,
            binding=binding,
        )
        if isinstance(coda, Err):
            return _refused(coda.error)
        print(json.dumps(coda.value.to_dict(), indent=2))
        return 0

    if args.command == "audit-lggr":
        local: dict[str, int] = {}
        for item in args.local:
            name, value = item.split("=", 1)
            local[name.strip()] = int(value.strip())
        options = {}
        if args.soundness is not None:
            raw = Path(args.soundness).read_bytes()
            options = {"soundness": json.loads(raw), "binding": {
                "source_id": "file:" + args.soundness, "candidate_id": hashlib.sha256(raw).hexdigest(),
                "question": "Is im(D) disjoint from the joint observer kernel ker(Q)?",
                "operation_id": "woland.lggr-joint-kernel.v1", "checker_id": "independent-rational-replay.v1"}}
        lggr = swarm.evaluate_lggr(local_evaluators=local, global_evaluator=args.global_val, **options)
        if isinstance(lggr, Err):
            return _refused(lggr.error)
        print(json.dumps(lggr.value.to_dict(), indent=2))
        return 0

    return 1


if __name__ == "__main__":
    sys.exit(main())
