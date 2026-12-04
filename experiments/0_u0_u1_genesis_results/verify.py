"""Verify the recorded bytes for one collection without contacting providers."""
from collections import Counter
import hashlib
import json
from pathlib import Path
import sys


def sha256(data):
    return hashlib.sha256(data).hexdigest()


def require(condition, message):
    if not condition:
        raise ValueError(message)


def verify(index_path):
    root = index_path.resolve().parent
    batch = json.loads(index_path.read_bytes())
    outcomes = Counter()
    response_ids = set()
    agents = batch["agents"]
    for folder, input_hash in batch["prompts"].items():
        work = root / folder
        prompt = (work / "prompt.md").read_bytes()
        require(sha256(prompt) == input_hash, f"{folder}: prompt digest mismatch")
        for agent, spec in agents.items():
            receipts = sorted((work / "receipts").glob(f"{agent}-[0-9][0-9].json"))
            require(receipts, f"{folder}/{agent}: missing attempt")
            final = None
            for n, path in enumerate(receipts, start=1):
                require(path.stem == f"{agent}-{n:02}", f"{path}: missing attempt")
                record = json.loads(path.read_bytes())
                require(record["prompt"] == folder and record["prompt_sha256"] == input_hash,
                        f"{path}: wrong input")
                for key in ("provider", "requested_model", "reasoning_effort", "mode"):
                    require(record[key] == spec[key], f"{path}: mismatch in {key}")
                request = {
                    "model": record["requested_model"],
                    "reasoning": {"effort": record["reasoning_effort"]},
                    "input": prompt.decode("utf-8"),
                    "max_output_tokens": record["max_output_tokens"],
                    record["mode"]: True,
                }
                wire = json.dumps(request, ensure_ascii=False, separators=(",", ":")).encode()
                require(sha256(wire) == record["request_sha256"], f"{path}: wrong request")
                if response_id := record.get("response_id"):
                    require(response_id not in response_ids, f"{path}: reused response ID")
                    response_ids.add(response_id)
                if record["state"] == "limited":
                    require(record.get("http_status") == 429 and record.get("provider_error"),
                            f"{path}: missing rate-limit rejection")
                if "answer_file" in record:
                    answer = (work / record["answer_file"]).read_bytes()
                    require(len(answer) == record["answer_bytes"] and
                            sha256(answer) == record["answer_sha256"], f"{path}: wrong answer")
                if record["state"] == "completed":
                    require(final is None and path == receipts[-1],
                            f"{path}: multiple completions or a later attempt")
                    require(record.get("provider_status") == "completed" and
                            record.get("response_id") and record.get("answer_bytes", 0) > 0 and
                            record.get("answer_file") == f"{agent}.md" and
                            record.get("returned_model") in spec["reported_models"],
                            f"{path}: incomplete identity or output")
                    final = record
            require(bool(final) == (work / f"{agent}.md").is_file(),
                    f"{folder}/{agent}: final answer and completion receipt disagree")
            outcomes["completed" if final else record["state"]] += 1
    return outcomes


if __name__ == "__main__":
    batch_file = Path(sys.argv[1]) if len(sys.argv) > 1 else Path(__file__).with_name("batch.json")
    totals = verify(batch_file)
    print(", ".join(f"{count} {status}" for status, count in sorted(totals.items())))
    raise SystemExit(0 if set(totals) == {"completed"} else 1)
