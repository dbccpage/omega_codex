"""Domain checks for support calibration."""
from custody import digest, tagged_digest
from pathlib import Path
import json


def validate_support_calibration(_root, graph, sources):
    from itertools import product

    inventory = {row["id"]: row for row in sources}
    task = next(n["support_calibration"] for n in graph["nodes"] if n["id"] == "CMP-022")
    pairs = list(product((False, True), repeat=2))
    expected = []
    for label, combine in [("Bool_OR", lambda a, b: a or b), ("F2_XOR", lambda a, b: a ^ b)]:
        cancellations = [(a, b) for a, b in pairs if (a or b) and not combine(a, b)]
        support = all(combine(a, b) == (a or b) for a, b in pairs)
        x, y = cancellations[0] if cancellations else (None, None)
        expected.append(dict(id=label, zero_sum_free=not cancellations, faithful_support_exists=support,
                             cex_x=x, cex_y=y))

    def canonical(obj):
        return json.dumps(obj, sort_keys=True, separators=(",", ":"), ensure_ascii=False, allow_nan=False).encode()

    attempts = set()
    for bundle in task["attempts"]:
        raw = {}
        for name, source_id in bundle.items():
            row = inventory[source_id]
            path = Path(row["location"])
            raw[name] = path.read_bytes()
            if Path(row["path"]).name != name or digest(raw[name]) != row["sha256"]:
                raise ValueError(f"unbound calibration source: {source_id}")
        manifest = json.loads(raw["replay_manifest.json"])
        host = json.loads(raw["host_receipt.json"])
        prompt = json.loads(raw["rendered_prompt.json"])
        meta = json.loads(raw["provider_meta.json"])
        run = manifest["run_name"]
        verdict = canonical(json.loads(raw["raw_output.txt"] or b"{}").get("results", [])) == canonical(expected)
        if (run in attempts or any(Path(inventory[i]["path"]).parent.name != run for i in bundle.values())
                or run != prompt["run_name"] or run != meta["run_name"]
                or manifest["provider"] != prompt["provider"] or manifest["provider"] != meta["provider"]
                or host["task_id"] != task["task"] or prompt["task_id"] != task["task"] or manifest["task_id"] != task["task"]
                or manifest["prompt_sha256"] != tagged_digest(raw["rendered_prompt.json"])
                or manifest["raw_reply_sha256"] != tagged_digest(raw["raw_output.txt"])
                or manifest["receipt_digest"] != tagged_digest(canonical(host))
                or manifest["checker_digest"] != host["checker_sha256"] or host["authority_effect"] != "None"
                or host["accepted"] is not verdict or manifest["host_accepted"] is not verdict):
            raise ValueError(f"calibration outcome or source differs: {run}")
        attempts.add(run)
    inventoried = {Path(row["path"]).parent.name for row in sources
                   if "/runs/" in row["path"] and row["path"].endswith("cal_01_semiring_pair/replay_manifest.json")}
    if not inventoried or attempts != inventoried or task["authority_effect"] != "None":
        raise ValueError("calibration attempt coverage differs")
    return len(attempts)
