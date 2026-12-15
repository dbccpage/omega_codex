"""Tests for omega.hypothesis_tree.v1 held-out merge gate."""

from __future__ import annotations

from pathlib import Path

import pytest

from omega_pipelines.hypothesis_tree import (
    AUTHORITY_EFFECT,
    SCHEMA_VERSION,
    HypothesisTreeError,
    create_tree,
    propose_child,
    record_scores,
    summarize,
    try_merge,
)


def _mk_tree(tmp: Path) -> Path:
    path = tmp / "tree.json"
    create_tree(
        path,
        tree_id="ht-test-1",
        artifact_paths=["omega_engine_py/omega_research_engine"],
        base_git_rev="deadbeef",
        objective_name="score",
        objective_direction="maximize",
        objective_description="unit test",
        dev_evaluator={"kind": "command", "spec": "echo 0"},
        held_out_evaluator={"kind": "command", "spec": "echo 0"},
        max_nodes=8,
    )
    return path


def test_baseline_and_authority(tmp_path: Path) -> None:
    path = _mk_tree(tmp_path)
    record_scores(
        path,
        node_id="n0",
        dev_score=1.0,
        held_out_score=1.0,
        evidence_paths=["logs/n0.txt"],
    )
    tree = try_merge(path, node_id="n0")
    assert tree["authority_effect"] == AUTHORITY_EFFECT
    assert tree["schema_version"] == SCHEMA_VERSION
    assert tree["nodes"][0]["status"] == "merged"


def test_better_dev_worse_held_out_cannot_merge(tmp_path: Path) -> None:
    path = _mk_tree(tmp_path)
    record_scores(
        path,
        node_id="n0",
        dev_score=1.0,
        held_out_score=2.0,
        evidence_paths=["logs/n0.txt"],
    )
    try_merge(path, node_id="n0")
    propose_child(path, parent_id="n0", hypothesis="hack dev metric", node_id="n1")
    record_scores(
        path,
        node_id="n1",
        dev_score=9.0,
        held_out_score=1.0,  # regressed vs parent 2.0
        evidence_paths=["logs/n1.txt"],
    )
    tree = try_merge(path, node_id="n1")
    node = next(n for n in tree["nodes"] if n["id"] == "n1")
    assert node["status"] == "rejected"
    assert tree["merge_log"][-1]["result"] == "rejected"
    assert "held_out_regressed" in tree["merge_log"][-1]["reason"]


def test_budget_exhaustion(tmp_path: Path) -> None:
    path = tmp_path / "tree.json"
    create_tree(
        path,
        tree_id="ht-budget",
        artifact_paths=["x"],
        base_git_rev="abc",
        objective_name="s",
        objective_direction="maximize",
        objective_description="",
        dev_evaluator={"kind": "command", "spec": "echo 0"},
        held_out_evaluator={"kind": "command", "spec": "echo 0"},
        max_nodes=2,
    )
    propose_child(path, parent_id="n0", hypothesis="child", node_id="n1")
    with pytest.raises(HypothesisTreeError, match="max_nodes"):
        propose_child(path, parent_id="n0", hypothesis="too many", node_id="n2")


def test_held_out_change_refuses_merge(tmp_path: Path) -> None:
    path = _mk_tree(tmp_path)
    record_scores(
        path,
        node_id="n0",
        dev_score=1.0,
        held_out_score=1.0,
        evidence_paths=["e"],
    )
    try_merge(path, node_id="n0")
    propose_child(path, parent_id="n0", hypothesis="ok", node_id="n1")
    record_scores(
        path,
        node_id="n1",
        dev_score=2.0,
        held_out_score=2.0,
        evidence_paths=["e2"],
    )
    # Mutate held_out evaluator in place (simulates mid-tree edit)
    import json

    data = json.loads(path.read_text(encoding="utf-8"))
    data["evaluators"]["held_out"]["spec"] = "echo 99"
    path.write_text(json.dumps(data), encoding="utf-8")
    with pytest.raises(HypothesisTreeError, match="held_out evaluator changed"):
        try_merge(path, node_id="n1")


def test_summary_authority(tmp_path: Path) -> None:
    path = _mk_tree(tmp_path)
    summary = summarize(path)
    assert summary["authority_effect"] == "None"
    assert summary["node_count"] == 1
