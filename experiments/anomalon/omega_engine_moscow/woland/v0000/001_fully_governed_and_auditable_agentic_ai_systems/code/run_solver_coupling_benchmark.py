"""
coda_atlas.F004_papers.000_genesis_alpha_program.007_fully_governed_and_auditable_agentic_ai_systems.code.run_solver_coupling_benchmark

CLI executable running the live OpenRouter benchmark comparing:
  - Baseline unassisted LLM proposal generator
  - Solver-coupled LLM proposal worker (augmented with exact rational DDA tools)
across 4 complex multi-step repair graphs.

AuthorityEffect: None.
"""

from __future__ import annotations

import asyncio
import json
import sys
from pathlib import Path

current_dir = Path(__file__).resolve().parent
if str(current_dir) not in sys.path:
    sys.path.insert(0, str(current_dir))

from run_openrouter_stress import prepare_benchmark_run, turn_record  # noqa: E402
from solver_coupled_swarm_runner import SolverCoupledSwarmBenchmark  # noqa: E402
from solver_coupled_swarm_runner import get_complex_graph_benchmark_tasks  # noqa: E402


async def main(argv=None) -> int:
    args, gateway, output = prepare_benchmark_run(argv,
        objective=[{"graph_id": task.graph_id, "vertices": task.vertices,
            "edges": task.edges, "defect": [[list(edge), str(value)] for edge, value in task.defect.items()],
            "op_type": task.op_type, "locus": task.locus}
            for task in get_complex_graph_benchmark_tasks()],
        description="Governed baseline/solver comparison through one accounted PFP gateway")
    model = args.model or "meta-llama/llama-3.2-3b-instruct"

    print("=" * 80)
    print("DDA EXACT RATIONAL SOLVER COUPLING BENCHMARK")
    print("=" * 80)
    print(f"[*] Target Model    : {model}")
    print(f"[*] Execution Mode  : {args.mode}")
    print("[*] Benchmark Suite : 4 Complex Multi-Step Repair Graphs")
    print("=" * 80)

    benchmark = SolverCoupledSwarmBenchmark(
        api_key="" if args.mode == "mock" else None,
        model=model,
        gateway=gateway,
        max_output_tokens=args.max_output_tokens,
    )

    print("\n[*] Executing comparative evaluations (Baseline vs Solver-Coupled)...")
    summary = await benchmark.execute_benchmark()

    print("\n" + "=" * 95)
    print(
        f"{'Graph ID':<18} | {'Baseline Verdict':<26} | {'Coupled Verdict':<24} | {'Solver (us)':<11} | {'Verify (us)'}"
    )
    print("=" * 95)

    for d in summary.details:
        print(
            f"{d.graph_id:<18} | {d.baseline_verdict:<26} | {d.coupled_verdict:<24} | {d.coupled_solver_us:<11.2f} | {d.coupled_verify_us:.2f}"
        )

    print("=" * 95)
    print("\nSUMMARY COMPARISON")
    print("=" * 80)
    print(f"Total Graphs Selected         : {summary.total_tasks}")
    print(f"Operational Refusals          : {summary.operational_refusals}")
    baseline_rate = summary.baseline_admission_rate_pct if summary.baseline_evaluated else None
    coupled_rate = summary.coupled_admission_rate_pct if summary.coupled_evaluated else None
    print(
        f"Baseline Admission Rate       : {baseline_rate if baseline_rate is not None else 'unavailable'} ({summary.baseline_admitted}/{summary.baseline_evaluated} judged proposals admitted)"
    )
    print(
        f"Solver-Coupled Admission Rate : {coupled_rate if coupled_rate is not None else 'unavailable'} ({summary.coupled_admitted}/{summary.coupled_evaluated} judged proposals admitted)"
    )
    print(f"Mean Solver Execution Time    : {summary.avg_solver_latency_us:.2f} us")
    print(f"Mean Perimeter Verify Time    : {summary.avg_perimeter_verify_us:.2f} us")
    print(f"Cryptographic Tape Valid      : {summary.tape_hash_valid}")
    print(f"Committed Tape Length         : {summary.tape_length}")

    out_json = output / "solver_coupling_metrics.json"

    data = {
        "model": model,
        "live_api": args.mode == "live",
        "schema_version": "governed-coupling-accounted.v2",
        "max_output_tokens": args.max_output_tokens,
        "evidence_grade": summary.evidence_grade,
        "baseline_evaluated": summary.baseline_evaluated,
        "coupled_evaluated": summary.coupled_evaluated,
        "operational_refusals": summary.operational_refusals,
        "stopped": summary.stopped,
        "stop_reason": summary.stop_reason,
        "turns": [{"graph_id": row["graph_id"], "arm": row["arm"],
            "result": turn_record(row["result"])} for row in summary.turns],
        "total_graphs": summary.total_tasks,
        "baseline_admitted": summary.baseline_admitted,
        "baseline_refused": summary.baseline_refused,
        "baseline_admission_rate_pct": baseline_rate,
        "coupled_admitted": summary.coupled_admitted,
        "coupled_refused": summary.coupled_refused,
        "coupled_admission_rate_pct": coupled_rate,
        "mean_solver_latency_us": round(summary.avg_solver_latency_us, 2),
        "mean_perimeter_verify_us": round(summary.avg_perimeter_verify_us, 2),
        "tape_hash_valid": summary.tape_hash_valid,
        "tape_length": summary.tape_length,
        "tasks": [
            {
                "graph_id": d.graph_id,
                "description": d.description,
                "baseline_verdict": d.baseline_verdict,
                "baseline_admitted": d.baseline_admitted,
                "baseline_net_ms": round(d.baseline_net_ms, 2),
                "coupled_verdict": d.coupled_verdict,
                "coupled_admitted": d.coupled_admitted,
                "coupled_solver_us": round(d.coupled_solver_us, 2),
                "coupled_net_ms": round(d.coupled_net_ms, 2),
                "coupled_verify_us": round(d.coupled_verify_us, 2),
                "witness_id": d.witness_id,
            }
            for d in summary.details
        ],
    }

    with out_json.open("x", encoding="utf-8") as f:
        json.dump(data, f, indent=2, ensure_ascii=True, allow_nan=False)
    print(f"\n[+] Saved metrics JSON to: {out_json}")
    return 2 if summary.operational_refusals or summary.stopped else 0


if __name__ == "__main__":
    raise SystemExit(asyncio.run(main()))
