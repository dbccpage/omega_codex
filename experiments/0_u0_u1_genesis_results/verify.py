"""Verify the recorded bytes for one collection without contacting providers."""
from collections import Counter
import hashlib
import json
import re
from pathlib import Path
import sys


def sha256(data):
    return hashlib.sha256(data).hexdigest()


def require(condition, message):
    if not condition:
        raise ValueError(message)


def request_bytes(record, prompt):
    mode = record["mode"]
    model = record["requested_model"]
    cap = record["max_output_tokens"]
    require(type(cap) is int and cap > 0, "invalid output limit")
    if mode == "chat_stream":
        require(record["reasoning_effort"] is None, "chat request has no effort override")
        request = {
            "model": model,
            "messages": [{"role": "user", "content": prompt}],
            "max_tokens": cap,
            "stream": True,
            "stream_options": {"include_usage": True},
        }
    else:
        require(mode in ("background", "stream"), f"unknown request mode: {mode}")
        request = {
            "model": model,
            "reasoning": {"effort": record["reasoning_effort"]},
            "input": prompt,
            "max_output_tokens": cap,
            mode: True,
        }
    return json.dumps(request, ensure_ascii=False, separators=(",", ":")).encode()


def verify(index_path):
    root = index_path.resolve().parent
    batch = json.loads(index_path.read_bytes())
    outcomes = Counter()
    response_ids = set()
    agents = batch["agents"]
    require(agents and all(re.fullmatch(r"[A-Za-z0-9_-]+", agent) for agent in agents),
            "invalid or empty agent index")
    folders = {p.name for p in root.iterdir()
               if (p / "prompt.md").is_file() or (p / "receipts").is_dir()}
    require(folders and folders == set(batch["prompts"]), "prompt folder inventory mismatch")
    for folder, input_hash in batch["prompts"].items():
        work = root / folder
        prompt = (work / "prompt.md").read_bytes()
        require(sha256(prompt) == input_hash, f"{folder}: prompt digest mismatch")
        expected_receipts = set()
        expected_texts = {"prompt.md"}
        for agent, spec in agents.items():
            receipts = sorted((work / "receipts").glob(f"{agent}-[0-9][0-9].json"))
            require(receipts, f"{folder}/{agent}: missing attempt")
            final = None
            for n, path in enumerate(receipts, start=1):
                require(path.stem == f"{agent}-{n:02}", f"{path}: missing attempt")
                expected_receipts.add(path.name)
                record = json.loads(path.read_bytes())
                require(record["prompt"] == folder and record["prompt_sha256"] == input_hash,
                        f"{path}: wrong input")
                for key in ("provider", "requested_model", "reasoning_effort", "mode"):
                    require(record[key] == spec[key], f"{path}: mismatch in {key}")
                wire = request_bytes(record, prompt.decode("utf-8"))
                require(sha256(wire) == record["request_sha256"], f"{path}: wrong request")
                if response_id := record.get("response_id"):
                    require(response_id not in response_ids, f"{path}: reused response ID")
                    response_ids.add(response_id)
                if record["state"] == "limited":
                    require(record.get("http_status") == 429 and record.get("provider_error"),
                            f"{path}: missing rate-limit rejection")
                if "answer_file" in record:
                    if record["state"] == "completed":
                        expected_texts.add(f"{agent}.md")
                        answer_file = f"{agent}.md"
                    else:
                        partial = path.stem + "-partial.md"
                        expected_receipts.add(partial)
                        answer_file = "receipts/" + partial
                    require(record["answer_file"] == answer_file, f"{path}: unexpected answer path")
                    answer = (work / answer_file).read_bytes()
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
                    if spec["mode"] == "chat_stream":
                        require(record.get("finish_reason") == "stop" and
                                record.get("stream_done") is True,
                                f"{path}: missing successful completion of chat stream")
                    final = record
            require(bool(final) == (work / f"{agent}.md").is_file(),
                    f"{folder}/{agent}: final answer and completion receipt disagree")
            outcomes["completed" if final else record["state"]] += 1
        actual_receipts = {p.name for p in (work / "receipts").iterdir() if p.is_file()}
        actual_texts = {p.name for p in work.glob("*.md") if p.is_file()}
        require(actual_receipts == expected_receipts, f"{folder}: receipt inventory mismatch")
        require(actual_texts == expected_texts, f"{folder}: answer inventory mismatch")
    return outcomes


if __name__ == "__main__":
    batch_file = Path(sys.argv[1]) if len(sys.argv) > 1 else Path(__file__).with_name("batch.json")
    totals = verify(batch_file)
    print(", ".join(f"{count} {status}" for status, count in sorted(totals.items())))
    raise SystemExit(0 if set(totals) == {"completed"} else 1)
