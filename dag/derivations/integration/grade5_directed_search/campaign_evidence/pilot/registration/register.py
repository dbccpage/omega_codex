"""Register the checked pilot and its six input bindings together without opening a model lane."""
import argparse
import json
from pathlib import Path

from audit import HERE, live, pilot, private_record
from dag.derivations.integration.grade5_directed_search.coordinator.__main__ import add_evidence, index_entries
from dag.derivations.integration.grade5_directed_search.coordinator.packet import encode, get_graph
from dag.derivations.integration.grade5_directed_search.coordinator.state import authoritative_db, bind_input

def register(state_dir):
    graph_hash, _, jobs = get_graph(live.ROOT)
    path = HERE / "index.json"
    entries = pilot.load_json(path)
    expected = ["PFP-" + letter for letter in "ABCDEF"]
    if [item["job"] for item in entries] != expected:
        raise ValueError("expected the six 05-C pilot stages in dependency order")
    with authoritative_db(state_dir / "journal.sqlite", graph_hash) as db:
        db.execute("BEGIN IMMEDIATE")
        try:
            for row, (job, content, receipt) in zip(entries, index_entries(path, live.ROOT), strict=True):
                if len(jobs[job]["required_inputs"]) != 1 or row["input"]["mathematical_leaf"] != "05-C":
                    raise ValueError(f"input binding differs from the pilot contract: {job}")
                if job == "PFP-F":
                    # Replay on the same open transaction that binds the receipt.
                    # An identical re-registration still needs the private evidence.
                    actual = [private_record(db, case, arm) for case, arm in live.ARMS]
                    expected = json.loads(content, object_pairs_hook=pilot.object_without_duplicates)
                    if len(actual) != 4 or any(r["provider_input_verified"] is not True or
                                              r["verdict"] != "FINITE_CHECKED" for r in actual):
                        raise ValueError("four verified and accepted private pilot arms required")
                    if pilot.canonical(actual) != pilot.canonical(expected):
                        raise ValueError("private pilot replay differs from the registration artifact")
                bind_input(db, jobs, job, 0, "05-C", encode(row["input"]))
                add_evidence(db, jobs, graph_hash, job, content, receipt)
            db.execute("COMMIT")
        except BaseException:
            db.execute("ROLLBACK")
            raise
    print("Registered six scoped 05-C receipts and six mathematical input bindings.")

if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--state-dir", type=Path, required=True, help="existing authoritative campaign journal directory")
    register(parser.parse_args().state_dir)
