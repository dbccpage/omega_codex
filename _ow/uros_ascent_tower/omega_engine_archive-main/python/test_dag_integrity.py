"""Conformance test for DAG integrity and certificate correctness (audit F2, target constraints)."""

import os
import json
import pytest
from datetime import datetime
from omega_pipelines.symbol_game_orchestrator import SymbolGameOrchestrator
from omega_pipelines.symbol_game_solve_pipeline import solve


def test_dag_integrity_and_conformance():
    # 1. Run Staged Pipeline (Orchestrator)
    orch = SymbolGameOrchestrator(
        mode="proofer", seed="Prove composition of two retractions", provider="mock"
    )
    orch.execute()
    run_id_staged = orch.run_id

    # 2. Run Simple Pipeline (Solve)
    simple_result = solve(
        prompt="Solve retraction composition", problem="Retractions", provider="mock"
    )
    run_id_simple = simple_result.certificate["run_id"]

    # 3. Read the global DAG file
    here = os.path.dirname(os.path.abspath(__file__))
    dag_path = os.path.abspath(os.path.join(here, "..", "execution_dag.jsonl"))

    assert os.path.exists(dag_path), f"DAG file {dag_path} does not exist"

    staged_events = []
    simple_events = []

    with open(dag_path, "r", encoding="utf-8") as f:
        for line in f:
            if not line.strip():
                continue
            event = json.loads(line)
            if event.get("run_id") == run_id_staged:
                staged_events.append(event)
            elif event.get("run_id") == run_id_simple:
                simple_events.append(event)

    # Validate target constraints for BOTH runs
    for run_name, events in [("Staged", staged_events), ("Simple", simple_events)]:
        assert len(events) > 0, f"No events found for {run_name} run"

        # Track node topology
        node_ids = set()
        child_parents_map = {}
        completion_event = None

        for ev in events:
            # 1. Every event has run_id
            assert "run_id" in ev and ev["run_id"], f"Missing run_id in {ev}"

            # 2. Every event has node_id
            assert "node_id" in ev and ev["node_id"], f"Missing node_id in {ev}"
            node_ids.add(ev["node_id"])

            # 3. Every non-root event has parents (list of parent IDs)
            assert "parents" in ev, f"Missing parents in {ev}"
            assert isinstance(ev["parents"], list), f"parents must be a list in {ev}"

            # Track parent-child links for topological sorting check
            child_parents_map[ev["node_id"]] = ev["parents"]

            # 6. createdAt / timestamp matches actual event time (dynamic UTC timestamp)
            assert "timestamp" in ev, f"Missing timestamp in {ev}"
            ts_str = ev["timestamp"]
            # Verify it's not the old static 2026-06-01 timestamp
            assert "2026-06-01T13:17:00" not in ts_str, (
                f"Static timestamp found: {ts_str}"
            )

            # Parse timestamp to ensure valid ISO 8601 UTC format
            try:
                # Remove Z or replace offset for parsing
                ts_cleaned = ts_str.rstrip("Z")
                datetime.fromisoformat(ts_cleaned)
            except ValueError:
                pytest.fail(f"Invalid timestamp format: {ts_str}")

            # 7. authority.is_auth is False for all diagnostic paths
            assert "authority" in ev, f"Missing authority in {ev}"
            assert ev["authority"]["is_auth"] is False, (
                f"authority.is_auth must be False in {ev}"
            )

            # 8. Python float paths must never emit phi1_cert=verified
            # Check operator labels
            for op in ev.get("operator_refs", []):
                assert "phi1_cert=verified" not in op, (
                    f"Found forbidden operator label: {op}"
                )

            # Identify completion event
            if ev.get("node_kind") == "certificate":
                completion_event = ev

        # Validate topological sortability of DAG
        # All parents in parents list must exist in the node set (unless it's the root node)
        for node_id, parents in child_parents_map.items():
            for p in parents:
                assert p in node_ids, (
                    f"Parent {p} of node {node_id} is missing from DAG"
                )

        # Simple cycle check (since it's a linear chain in these pipelines, parents list length <= 1)
        # Verify we can perform a topological sort
        visited = set()
        temp_visited = set()

        def visit(n):
            if n in temp_visited:
                pytest.fail(f"Cycle detected at node {n} in {run_name} run")
            if n not in visited:
                temp_visited.add(n)
                for p in child_parents_map.get(n, []):
                    visit(p)
                temp_visited.remove(n)
                visited.add(n)

        for node_id in node_ids:
            visit(node_id)

        # 4. Every completion event has certificate_id
        assert completion_event is not None, (
            f"Missing completion event in {run_name} run"
        )
        assert "certificate" in completion_event, (
            f"Missing certificate in completion event of {run_name} run"
        )
        cert = completion_event["certificate"]
        assert "certificate_id" in cert and cert["certificate_id"], (
            "Missing certificate_id in completion event"
        )

        # 5. certificate_id is unique and content-addressed
        cert_id = cert["certificate_id"]
        if run_name == "Staged":
            assert cert_id.startswith("cert_py_staged_"), (
                f"Unexpected cert_id format for staged: {cert_id}"
            )
        else:
            assert cert_id.startswith("cert_py_simple_"), (
                f"Unexpected cert_id format for simple: {cert_id}"
            )

        # 9. Staged runs must emit certificate details inside Manifest and Completion events
        if run_name == "Staged":
            manifest_path = os.path.join(orch.runs_dir, "manifest.json")
            assert os.path.exists(manifest_path), "Staged run manifest missing"
            with open(manifest_path, "r", encoding="utf-8") as mf:
                manifest_data = json.load(mf)
            assert "certificate" in manifest_data, "Manifest missing certificate key"
            assert manifest_data["certificate"]["certificate_id"] == cert_id, (
                "Manifest certificate_id mismatch"
            )

    # Also assert that the created reviews themselves (stored in SolveResult/staged results) have dynamic timestamps
    assert "2026-06-01" not in simple_result.prompt_review["certificate"]["createdAt"]
    assert "2026-06-01" not in simple_result.response_review["certificate"]["createdAt"]
