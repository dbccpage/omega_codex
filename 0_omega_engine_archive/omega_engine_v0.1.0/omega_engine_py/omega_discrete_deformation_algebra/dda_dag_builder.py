from __future__ import annotations

import json
from pathlib import Path
from typing import Any, Dict, List, Optional

from omega_discrete_deformation_algebra.trajectory_recorder import verify_trajectory_chain


def _get_default_trace_dir() -> Path:
    repo_root = Path(__file__).resolve().parents[2]
    trace_dir = repo_root / ".agents" / "dda_traces"
    trace_dir.mkdir(parents=True, exist_ok=True)
    return trace_dir


def build_dda_dag(trace_dir: Optional[Path] = None) -> Dict[str, Any]:
    target_dir = Path(trace_dir) if trace_dir else _get_default_trace_dir()
    jsonl_files = list(target_dir.glob("*.jsonl"))

    runs: Dict[str, List[Dict[str, Any]]] = {}
    for jf in jsonl_files:
        lines = [line.strip() for line in jf.read_text("utf-8").splitlines() if line.strip()]
        records = [json.loads(line) for line in lines]
        if records:
            r_id = records[0].get("run_id") or jf.stem
            runs[r_id] = records

    dag_nodes: List[Dict[str, Any]] = []
    dag_edges: List[Dict[str, Any]] = []
    structure_built_count = 0
    obstructions_removed_count = 0
    terminal_count = 0

    for r_id, records in runs.items():
        ok, detail = verify_trajectory_chain(records)
        runner_id = records[0].get("runner_id", "unknown")

        for idx, step in enumerate(records):
            letter = step.get("letter", "")
            step_id = step.get("step_id", f"STEP_{idx}")
            node_id = f"{runner_id}_{r_id}_{step_id}"

            if letter in ("C", "I", "Λ", "L", "D"):
                structure_built_count += 1
            elif letter in ("E", "R", "M"):
                obstructions_removed_count += 1
            elif letter == "T":
                terminal_count += 1

            dag_nodes.append({
                "node_id": node_id,
                "runner_id": runner_id,
                "run_id": r_id,
                "letter": letter,
                "action_name": step.get("action_name", ""),
                "input_state": step.get("input_state", ""),
                "output_state": step.get("output_state", ""),
                "witness": step.get("witness", ""),
                "residual_energy": step.get("residual_energy", 0.0),
                "chain_valid": ok,
            })

            if idx > 0:
                prev_step = records[idx - 1]
                prev_node_id = f"{runner_id}_{r_id}_{prev_step.get('step_id', f'STEP_{idx-1}')}"
                dag_edges.append({
                    "from_node": prev_node_id,
                    "to_node": node_id,
                    "transition_letter": letter,
                    "action_name": step.get("action_name", ""),
                })

    summary_data: Dict[str, Any] = {
        "total_runs": len(runs),
        "total_steps": len(dag_nodes),
        "structure_built_steps": structure_built_count,
        "obstructions_removed_steps": obstructions_removed_count,
        "terminal_steps": terminal_count,
        "nodes": dag_nodes,
        "edges": dag_edges,
    }

    json_path = target_dir / "dda_dag.json"
    json_path.write_text(json.dumps(summary_data, indent=2), encoding="utf-8")

    md_lines: List[str] = [
        "# DDA Trajectory DAG Summary",
        "",
        f"- Total Executed Runs: {len(runs)}",
        f"- Total DDA Steps: {len(dag_nodes)}",
        f"- Structure Built Steps (C/I/Λ/D): {structure_built_count}",
        f"- Obstructions Removed Steps (E/R/M): {obstructions_removed_count}",
        f"- Terminal Steps (T): {terminal_count}",
        "",
        "## Sequence DAG",
        "",
        "```mermaid",
        "graph TD",
    ]

    for edge in dag_edges:
        src = edge["from_node"].replace("-", "_")
        dst = edge["to_node"].replace("-", "_")
        lbl = f"{edge['transition_letter']}: {edge['action_name']}"
        md_lines.append(f"  {src} -->|\"{lbl}\"| {dst}")

    md_lines.extend(["```", ""])

    md_path = target_dir / "dda_dag_summary.md"
    md_path.write_text("\n".join(md_lines), encoding="utf-8")

    return summary_data
