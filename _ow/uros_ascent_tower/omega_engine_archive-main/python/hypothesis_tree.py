"""Persistent hypothesis tree with held-out merge gate (diagnostic only).

Schema: omega.hypothesis_tree.v1
AuthorityEffect: None

Dev evaluator may guide search. Only the held-out evaluator admits merges.
Merge does not mint proof eligibility, paper ACCEPT, or release authority.
"""

from __future__ import annotations

import json
import subprocess
from datetime import datetime, timezone
from pathlib import Path
from typing import Any, Callable, Mapping, Optional, Sequence

SCHEMA_VERSION = "omega.hypothesis_tree.v1"
AUTHORITY_EFFECT = "None"
DEFAULT_MAX_NODES = 32

EvaluatorFn = Callable[[Mapping[str, Any]], float]


class HypothesisTreeError(RuntimeError):
    """Typed refusal at the lib-hypothesis-tree boundary."""


def _utc_now() -> str:
    return (
        datetime.now(timezone.utc)
        .replace(microsecond=0)
        .isoformat()
        .replace("+00:00", "Z")
    )


def _require_str(value: Any, label: str) -> str:
    if not isinstance(value, str) or not value.strip():
        raise HypothesisTreeError(f"{label} must be a non-empty string")
    return value


def _load_tree(path: Path) -> dict[str, Any]:
    if not path.is_file():
        raise HypothesisTreeError(f"tree not found: {path}")
    try:
        data = json.loads(path.read_text(encoding="utf-8"))
    except json.JSONDecodeError as exc:
        raise HypothesisTreeError(f"invalid tree JSON: {exc}") from exc
    if data.get("schema_version") != SCHEMA_VERSION:
        raise HypothesisTreeError(
            f"schema_version must be {SCHEMA_VERSION}, got {data.get('schema_version')!r}"
        )
    if data.get("authority_effect") != AUTHORITY_EFFECT:
        raise HypothesisTreeError("authority_effect must be None")
    return data


def _write_tree(path: Path, tree: Mapping[str, Any]) -> None:
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(json.dumps(tree, indent=2, sort_keys=True) + "\n", encoding="utf-8")


def create_tree(
    path: Path,
    *,
    tree_id: str,
    artifact_paths: Sequence[str],
    base_git_rev: str,
    objective_name: str,
    objective_direction: str,
    objective_description: str,
    dev_evaluator: Mapping[str, Any],
    held_out_evaluator: Mapping[str, Any],
    max_nodes: int = DEFAULT_MAX_NODES,
) -> dict[str, Any]:
    if objective_direction not in {"maximize", "minimize"}:
        raise HypothesisTreeError("objective.direction must be maximize|minimize")
    if max_nodes < 1:
        raise HypothesisTreeError("max_nodes must be >= 1")
    if not artifact_paths:
        raise HypothesisTreeError("artifact.paths must be non-empty")
    if path.exists():
        raise HypothesisTreeError(f"tree already exists: {path}")

    tree: dict[str, Any] = {
        "schema_version": SCHEMA_VERSION,
        "authority_effect": AUTHORITY_EFFECT,
        "tree_id": _require_str(tree_id, "tree_id"),
        "artifact": {
            "paths": list(artifact_paths),
            "base_git_rev": _require_str(base_git_rev, "base_git_rev"),
        },
        "objective": {
            "name": _require_str(objective_name, "objective.name"),
            "direction": objective_direction,
            "description": objective_description or "",
        },
        "evaluators": {
            "dev": dict(dev_evaluator),
            "held_out": dict(held_out_evaluator),
            "held_out_fingerprint": _evaluator_fingerprint(held_out_evaluator),
        },
        "budget": {
            "max_nodes": max_nodes,
            "max_executor_failures": 5,
        },
        "nodes": [
            {
                "id": "n0",
                "parent_id": None,
                "hypothesis": "Baseline: current artifact state",
                "status": "pending",
                "insight": "",
                "artifact_ref": {"git_rev": base_git_rev, "worktree": None},
                "dev_score": None,
                "held_out_score": None,
                "evidence_paths": [],
                "created_at": _utc_now(),
            }
        ],
        "frontier": ["n0"],
        "merge_log": [],
        "disclaimers": [
            "Dev score guides search only.",
            "Merge requires held-out non-regression/improvement.",
            "No AuthorityEffect; does not create proof eligibility or release authority.",
        ],
    }
    _write_tree(path, tree)
    return tree


def _evaluator_fingerprint(spec: Mapping[str, Any]) -> str:
    import hashlib

    canonical = json.dumps(spec, sort_keys=True, separators=(",", ":"))
    return hashlib.sha256(canonical.encode("utf-8")).hexdigest()


def _node_map(tree: Mapping[str, Any]) -> dict[str, dict[str, Any]]:
    return {n["id"]: n for n in tree["nodes"]}


def _better(direction: str, candidate: float, baseline: float) -> bool:
    if direction == "maximize":
        return candidate > baseline
    return candidate < baseline


def _non_regress(direction: str, candidate: float, baseline: float) -> bool:
    if direction == "maximize":
        return candidate >= baseline
    return candidate <= baseline


def propose_child(
    path: Path,
    *,
    parent_id: str,
    hypothesis: str,
    node_id: Optional[str] = None,
) -> dict[str, Any]:
    tree = _load_tree(path)
    nodes = _node_map(tree)
    if parent_id not in nodes:
        raise HypothesisTreeError(f"unknown parent_id: {parent_id}")
    if len(tree["nodes"]) >= int(tree["budget"]["max_nodes"]):
        raise HypothesisTreeError("budget.max_nodes exhausted")
    nid = node_id or f"n{len(tree['nodes'])}"
    if nid in nodes:
        raise HypothesisTreeError(f"node_id already exists: {nid}")
    node = {
        "id": nid,
        "parent_id": parent_id,
        "hypothesis": _require_str(hypothesis, "hypothesis"),
        "status": "pending",
        "insight": "",
        "artifact_ref": {"git_rev": None, "worktree": None},
        "dev_score": None,
        "held_out_score": None,
        "evidence_paths": [],
        "created_at": _utc_now(),
    }
    tree["nodes"].append(node)
    tree["frontier"].append(nid)
    _write_tree(path, tree)
    return tree


def record_scores(
    path: Path,
    *,
    node_id: str,
    dev_score: Optional[float],
    held_out_score: Optional[float],
    evidence_paths: Sequence[str],
    insight: str = "",
    git_rev: Optional[str] = None,
    score_failed: bool = False,
) -> dict[str, Any]:
    tree = _load_tree(path)
    nodes = _node_map(tree)
    if node_id not in nodes:
        raise HypothesisTreeError(f"unknown node_id: {node_id}")
    node = nodes[node_id]
    if score_failed:
        node["status"] = "rejected"
        node["insight"] = insight or "score_failed"
        node["dev_score"] = None
        node["held_out_score"] = None
        node["evidence_paths"] = list(evidence_paths)
        _write_tree(path, tree)
        return tree
    if dev_score is None or held_out_score is None:
        raise HypothesisTreeError(
            "dev_score and held_out_score required unless score_failed"
        )
    if not evidence_paths:
        raise HypothesisTreeError("evidence_paths required for scored nodes")
    node["dev_score"] = float(dev_score)
    node["held_out_score"] = float(held_out_score)
    node["evidence_paths"] = list(evidence_paths)
    node["insight"] = insight or node.get("insight") or ""
    if git_rev:
        node["artifact_ref"]["git_rev"] = git_rev
    if node["status"] == "pending":
        node["status"] = "pending"  # still needs merge gate for non-baseline children
    _write_tree(path, tree)
    return tree


def try_merge(path: Path, *, node_id: str) -> dict[str, Any]:
    """Admit node only if dev improves vs parent AND held-out non-regresses."""
    tree = _load_tree(path)
    # Held-out fingerprint immutability
    current_fp = _evaluator_fingerprint(tree["evaluators"]["held_out"])
    frozen_fp = tree["evaluators"].get("held_out_fingerprint")
    if frozen_fp and current_fp != frozen_fp:
        raise HypothesisTreeError(
            "held_out evaluator changed mid-tree; tree_reset_required — create a new tree"
        )

    nodes = _node_map(tree)
    if node_id not in nodes:
        raise HypothesisTreeError(f"unknown node_id: {node_id}")
    node = nodes[node_id]
    if node["dev_score"] is None or node["held_out_score"] is None:
        raise HypothesisTreeError("node missing scores; call record_scores first")

    direction = tree["objective"]["direction"]
    parent_id = node.get("parent_id")
    if parent_id is None:
        # Baseline: mark merged when scored.
        node["status"] = "merged"
        tree["merge_log"].append(
            {
                "node_id": node_id,
                "result": "merged",
                "reason": "baseline",
                "at": _utc_now(),
            }
        )
        _write_tree(path, tree)
        return tree

    parent = nodes.get(parent_id)
    if parent is None:
        raise HypothesisTreeError(f"missing parent node: {parent_id}")
    if parent["dev_score"] is None or parent["held_out_score"] is None:
        raise HypothesisTreeError("parent must be scored before child merge")

    dev_ok = _better(direction, float(node["dev_score"]), float(parent["dev_score"]))
    held_ok = _non_regress(
        direction, float(node["held_out_score"]), float(parent["held_out_score"])
    )

    if dev_ok and held_ok:
        node["status"] = "merged"
        tree["merge_log"].append(
            {
                "node_id": node_id,
                "result": "merged",
                "reason": "dev_improved_and_held_out_non_regress",
                "dev_score": node["dev_score"],
                "held_out_score": node["held_out_score"],
                "parent_dev": parent["dev_score"],
                "parent_held_out": parent["held_out_score"],
                "at": _utc_now(),
            }
        )
    else:
        node["status"] = "rejected"
        reasons = []
        if not dev_ok:
            reasons.append("dev_did_not_improve")
        if not held_ok:
            reasons.append("held_out_regressed")
        tree["merge_log"].append(
            {
                "node_id": node_id,
                "result": "rejected",
                "reason": "+".join(reasons),
                "dev_score": node["dev_score"],
                "held_out_score": node["held_out_score"],
                "parent_dev": parent["dev_score"],
                "parent_held_out": parent["held_out_score"],
                "at": _utc_now(),
            }
        )
    _write_tree(path, tree)
    return tree


def summarize(path: Path) -> dict[str, Any]:
    tree = _load_tree(path)
    statuses: dict[str, int] = {}
    for n in tree["nodes"]:
        statuses[n["status"]] = statuses.get(n["status"], 0) + 1
    return {
        "schema_version": SCHEMA_VERSION,
        "authority_effect": AUTHORITY_EFFECT,
        "tree_id": tree["tree_id"],
        "node_count": len(tree["nodes"]),
        "status_counts": statuses,
        "merged_nodes": [n["id"] for n in tree["nodes"] if n["status"] == "merged"],
        "frontier": list(tree.get("frontier") or []),
        "merge_log_len": len(tree.get("merge_log") or []),
        "disclaimers": tree.get("disclaimers") or [],
    }


def run_command_evaluator(spec: Mapping[str, Any], cwd: Optional[Path] = None) -> float:
    """Run a command evaluator that prints a single float on stdout."""
    if spec.get("kind") != "command":
        raise HypothesisTreeError("only kind=command evaluators supported in v1")
    cmd = spec.get("spec")
    if not isinstance(cmd, str) or not cmd.strip():
        raise HypothesisTreeError("evaluator.spec must be a shell command string")
    # Prefer list form via shell=False when possible is hard; use shell carefully for Windows.
    completed = subprocess.run(
        cmd,
        shell=True,
        cwd=str(cwd) if cwd else None,
        capture_output=True,
        text=True,
        check=False,
    )
    if completed.returncode != 0:
        raise HypothesisTreeError(
            f"evaluator failed rc={completed.returncode}: {completed.stderr[:300]}"
        )
    text = completed.stdout.strip().splitlines()
    if not text:
        raise HypothesisTreeError("evaluator produced no stdout")
    try:
        return float(text[-1].strip())
    except ValueError as exc:
        raise HypothesisTreeError(
            f"evaluator stdout not a float: {text[-1]!r}"
        ) from exc
