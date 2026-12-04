"""Validate the computation DAG or replay its registered evidence."""
import argparse
import hashlib
import json
import os
import sys
from pathlib import Path

import checkout_sources
from custody import ROOT as HERE, load_context
from registry import run


def read_json(path):
    return json.loads(path.read_bytes())


def show(root, source_id, start, count):
    if source_id.startswith("CHECKOUT-"):
        rows = checkout_sources.entries(read_json(root / "computation_dag.json"))
        row = next(s for s in rows if s["id"] == source_id)
        raw = checkout_sources.read(row)
    else:
        graph, sources = load_context(root)
        origin, _, revision = source_id.partition("@")
        row = next(s for s in sources if s["id"] == origin)
        if revision:
            from support.reader_sources import version_bytes
            supplement = read_json(root / graph["source_snapshot_supplement"])
            if revision != supplement["revision"]:
                raise ValueError("unrecognized source revision")
            version = next(v for v in supplement["changed_versions"] if v["original_source_id"] == origin)
            raw = version_bytes(graph, version)
            row = {**row, **version}
        else:
            raw = Path(row["location"]).read_bytes()
    if hashlib.sha256(raw).hexdigest() != row["sha256"]:
        raise ValueError("source changed since inventory")
    text = raw.decode("utf-8-sig")
    with_controls = row.get("format") == "utf8_text_with_controls"
    if "\x00" in text and not with_controls:
        raise ValueError("binary file requires format-specific review")
    lines = text.splitlines()
    end = min(len(lines), start + count - 1)
    print(json.dumps({"id": source_id, "sha256": row["sha256"], "start": start, "end": end, "total_lines": len(lines)}))
    for number in range(start, end + 1):
        line = lines[number - 1]
        if with_controls:
            line = json.dumps(line, ensure_ascii=False)
        print(f"{number}: {line}")
    # Display alone does not set reviewed status.

def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("command", choices=("validate", "replay", "record", "queue", "show"))
    parser.add_argument("--check-pdf-blobs", action="store_true", help="verify all linked OpenAI PDF Git blobs")
    parser.add_argument("--source")
    parser.add_argument("--start", type=int, default=1)
    parser.add_argument("--count", type=int, default=120)
    parser.add_argument("--source-root", type=Path, help="checkout containing the research corpus")
    parser.add_argument("--cache", type=Path)
    parser.add_argument("--formal-math", type=Path)
    parser.add_argument("--openai-math", type=Path)
    args = parser.parse_args()
    for option, variable in ((args.source_root, "COMPUTATION_SOURCE_ROOT"), (args.cache, "COMPUTATION_CACHE"),
                             (args.formal_math, "COMPUTATION_FORMAL_MATH"), (args.openai_math, "COMPUTATION_OPENAI_MATH")):
        if option is not None:
            os.environ[variable] = str(option.resolve())
    if args.command in {"validate", "replay", "record"}:
        print(json.dumps(run(args.command, check_pdf_blobs=args.check_pdf_blobs)))
    elif args.command == "queue":
        rows = [json.loads(line) for line in (HERE / "source_inventory.jsonl").read_text(encoding="utf-8").splitlines()]
        for row in sorted(rows, key=lambda s: (s["priority"], s["path"])):
            if row["review_status"] != "reviewed_in_full":
                print(json.dumps({key: row[key] for key in ("id", "path", "priority", "review_status", "size_bytes")}))
        graph = read_json(HERE / "computation_dag.json")
        supplement = read_json(HERE / graph["source_snapshot_supplement"])
        for version in supplement["changed_versions"]:
            if version["review_status"] == "pending":
                print(json.dumps(dict(id=version["original_source_id"] + "@" + supplement["revision"],
                                      path=version["path"], priority=1, review_status="pending_version",
                                      size_bytes=version["size_bytes"])))
        for row in checkout_sources.entries(graph):
            if row["review_status"] != "reviewed_in_full":
                paths = sorted({p for group in row["paths"].values() for p in group})
                print(json.dumps(dict(id=row["id"], path=paths[0], paths=paths, priority=2,
                                      review_status=row["review_status"] + "_checkout_version",
                                      size_bytes=row["size_bytes"])))
    else:
        if not args.source or args.start < 1 or args.count < 1:
            parser.error("show requires --source and positive line bounds")
        show(HERE, args.source, args.start, args.count)

if __name__ == "__main__":
    sys.stdout.reconfigure(encoding="utf-8")
    main()
