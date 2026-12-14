"""Domain checks for classical campaign."""
from pathlib import Path
import json


def read_json(path):
    return json.loads(path.read_bytes())


def validate_classical_campaign(root, graph, sources):
    from support.review_classical_campaign import LOCAL
    from support.review_classical_campaign import PREFIX
    from support.review_classical_campaign import RECORD
    from custody import tagged_digest as digest
    from support.review_classical_campaign import read_archive

    if graph["classical_campaign_evidence"] != RECORD:
        raise ValueError("campaign evidence pointer differs")
    record = read_json(root / RECORD)
    regenerated = read_archive(graph, sources)
    if (any(record.get(k) != value for k, value in regenerated.items())
            or record["guide_revision"] != graph["guide"]["repository_revision"]
            or record["local_sha256"] != {p: digest((root / p).read_bytes()) for p in LOCAL}):
        raise ValueError("campaign source or receipt differs")
    inventory = {s["path"]: s for s in sources}
    from subprocess import check_output
    import re

    pinned = record["der35_rust"]
    path = "code/rust/src/spine/succession/relational_retention.rs"
    revision = graph["guide"]["repository_revision"]
    rust_source = check_output(["git", "cat-file", "blob", revision + ":" + path], cwd=graph["source_root"])
    named_tests = sorted(re.findall(r"#\[test\]\s+fn (\w+)", rust_source.decode()))
    if (pinned["path"] != path or pinned["revision"] != revision or pinned["source_sha256"] != digest(rust_source)
            or pinned["tests"] != named_tests or len(named_tests) != 6):
        raise ValueError("DER-35 Rust reference differs")
    kernel = PREFIX + "lean4/ClassicalComputationDefinitive.lean"
    audit = PREFIX + "evidence/lean_axiom_audit.json"
    run = PREFIX + "runs/w3_lean_sol62/"
    if set(record["kernel_sources"]) != {kernel, audit, run + "Candidate.lean", run + "lean_receipt.json"}:
        raise ValueError("campaign kernel source set differs")
    for path, binding in record["kernel_sources"].items():
        row = inventory[path]
        if (binding != {"source_id": row["id"], "sha256": row["sha256"]}
                or digest(Path(row["location"]).read_bytes()) != "sha256:" + binding["sha256"]):
            raise ValueError("changed campaign theorem source: " + path)
    archive = read_json(Path(inventory[PREFIX + "evidence/lean_axiom_audit.json"]["location"]))
    if record["archived_declarations"] != {k: sorted(v) for k, v in archive["theorems"].items()}:
        raise ValueError("campaign kernel dependencies differ")
    node = next(n for n in graph["nodes"] if n["id"] == "CMP-008")
    le, rs = node["evidence"]["lean"], node["evidence"]["rust"]
    names = {"Continuation." + n for n in ("futureEq_stable", "stable_preserves_futures", "record_suffices_iff")}
    if (record["local_declarations"] != {n: ["propext"] for n in names} or set(le["declarations"]) != names
            or le["source"] != "lean/ComputationReview/Continuation.lean" or rs["source"] != "rust/src/continuation.rs" or le["receipt"] != RECORD or rs["receipt"] != RECORD
            or rs["tests"] != record["rust_controls"]):
        raise ValueError("continuation evidence differs")
    for node in graph["nodes"]:
        review = node.get("classical_campaign_review")
        if review and (review["source_id"] != inventory[PREFIX + "lean4/ClassicalComputationDefinitive.lean"]["id"]
                       or review["source_id"] not in node["source_refs"] or review["receipt"] != RECORD
                       or not set(review["declarations"]).issubset(record["archived_declarations"])):
            raise ValueError("campaign theorem attribution differs: " + node["id"])
    return len(regenerated["attempts"])
