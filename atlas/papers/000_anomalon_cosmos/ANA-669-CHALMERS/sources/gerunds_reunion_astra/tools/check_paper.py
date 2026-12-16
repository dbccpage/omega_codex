"""Check the reunion claim register and the current evidence bindings, offline."""

import argparse
import hashlib
import json
import re
import subprocess
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
EVIDENCE = ROOT / "docs" / "evidence"


def load_claims():
    claims = []
    seen = set()
    for line in (ROOT / "paper_claim_ledger.md").read_text(encoding="utf-8").splitlines():
        if not line.startswith("| GR-"):
            continue
        fields = line.strip("|").strip().split(" | ")
        if len(fields) != 5 or any(not cell.strip() for cell in fields):
            raise ValueError(f"Incomplete ledger row: {line[:70]}")
        identity, statement, status, evidence, limit = fields
        match = re.fullmatch(r'(GR-[A-Z0-9-]+) <a id="([^"]+)"></a>', identity)
        if not match or match[1].lower() != match[2] or match[1] in seen:
            raise ValueError(f"Missing or repeated ledger anchor: {identity}")
        seen.add(match[1])
        claims.append(dict(id=match[1], claim=statement, status=status,
                           evidence=evidence, limitation=limit))
    if not claims:
        raise ValueError("No claim rows found")
    return claims


def current_index_entries(node):
    """Historical entries identify their own revisions; the migration has a separate base."""
    if isinstance(node, list):
        for item in node:
            yield from current_index_entries(item)
    elif isinstance(node, dict) and "revision" not in node:
        if "sha256" in node and ("path" in node or "file" in node):
            yield node.get("path", node.get("file")), node["sha256"]
        for key, item in node.items():
            if key != "migration_addendum":
                yield from current_index_entries(item)


BASELINE = "89d49482917f2dd71230c7fa04dc7e04040895ed"
PACKAGE_PATH = "experiments/gerunds_reunion_astra"
VERBATIM = {
    "t01_verbatim.lean": "T01Verbatim.lean",
    "t03_verbatim.lean": "T03Verbatim.lean",
    "t06_verbatim.lean": "T06Verbatim.lean",
}


def check_git_blob(revision, relative, expected):
    spec = f"{revision}:{relative}"
    result = subprocess.run(["git", "-C", str(ROOT), "cat-file", "blob", spec], capture_output=True)
    if result.returncode:
        raise ValueError(f"Historical Git blob unavailable: {spec}")
    if hashlib.sha256(result.stdout).hexdigest() != expected:
        raise ValueError(f"Historical digest mismatch: {spec}")


def verify_evidence(verify_history=False):
    index = json.loads((EVIDENCE / "next_ten_evidence_index.json").read_bytes())
    checked = {}

    def check(relative, expected):
        path = (ROOT / relative).resolve()
        if not path.is_relative_to(ROOT):
            raise ValueError(f"Current source outside this package: {relative}")
        if path not in checked:
            checked[path] = hashlib.sha256(path.read_bytes()).hexdigest()
        if expected != checked[path]:
            raise ValueError(f"Digest mismatch: {relative}")

    for relative, expected in current_index_entries(index):
        check(relative, expected)
    encounter = json.loads((EVIDENCE / "encounter_module_replay.json").read_bytes())
    decision = json.loads((EVIDENCE / "lamp_module_replay.json").read_bytes())
    review_entry = index["decision_review"]
    review_path = "docs/evidence/decision_review_replay.json"
    if review_entry["receipt"]["path"] != review_path:
        raise ValueError("Missing index binding for the decision review receipt")
    review = json.loads((ROOT / review_path).read_bytes())
    check("docs/evidence/lamp_module_replay.json", review["baseline_receipt_sha256"])

    suite_files = {"code/rust/tests/living_decision.rs", "code/rust/tests/lamp_and_reserve.rs"}
    expected_inputs = suite_files | {"code/python/replay.py", "code/python/test_replay.py",
                                     "scripts/replay_decision_review.py"}
    if set(review["source_sha256"]) != expected_inputs:
        raise ValueError("Unexpected decision review inputs")
    for relative, digest in review["source_sha256"].items():
        check(relative, digest)

    core = review["core"]
    if core != {"path": decision["core_box_path"], "sha256": decision["core_box_sha256"],
                "revision": decision["core_revision"]}:
        raise ValueError("The review and baseline use different binary-box sources")
    if verify_history:
        check_git_blob(core["revision"], core["path"], core["sha256"])

    gates = ((encounter, index["encounter"]["lean"]["gate"]),
             (decision, review_entry["combined_gate"]))
    for receipt, entry in gates:
        origin = entry["recorded_source"]
        if (origin["revision"] != BASELINE or origin["sha256"] != receipt["gate_sha256"]
                or f"{PACKAGE_PATH}/{origin['path']}" != receipt["gate_path"]
                or entry["path"] != f"scripts/{Path(origin['path']).name}"):
            raise ValueError(f"Gate provenance mismatch: {entry['path']}")
        if verify_history:
            check_git_blob(BASELINE, receipt["gate_path"], receipt["gate_sha256"])

    for run in encounter["runs"]:
        original = run["file"]
        check("lean4/" + VERBATIM.get(original, original), run["sha256"])
        if verify_history:
            check_git_blob(BASELINE, f"{PACKAGE_PATH}/lean4/{original}", run["sha256"])
    for relative, digest in decision["inputs"].items():
        if relative not in suite_files:
            check(relative, digest)
        if verify_history:
            check_git_blob(BASELINE, f"{PACKAGE_PATH}/{relative}", digest)
    return len(checked)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--claims-json", action="store_true", help="print the current claim rows as JSON")
    parser.add_argument("--verify-history", action="store_true",
                        help="also verify the original gates, formal inputs and Rust sources from local Git")
    args = parser.parse_args()
    try:
        claims = load_claims()
        count = verify_evidence(args.verify_history)
    except (OSError, ValueError, KeyError) as error:
        parser.exit(1, f"Paper check failed: {error}\n")
    if args.claims_json:
        print(json.dumps(claims, indent=2))
    else:
        print(f"Verified {len(claims)} claim rows and {count} files bound by the index or receipts.")
        if args.verify_history:
            print("Verified the recorded Lean and Rust inputs, original gates and binary-box core against Git.")


if __name__ == "__main__":
    main()
