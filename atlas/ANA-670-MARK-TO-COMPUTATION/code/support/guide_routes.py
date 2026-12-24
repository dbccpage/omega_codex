"""Pinned source and receipt helpers for guide routes."""
from custody import require
from pathlib import Path
import hashlib
import json


def unique_object(pairs):
    result = dict(pairs)
    require(len(pairs) == len(result), "repeated key in guide JSON")
    return result


def read_guide(graph, rows):
    ref = graph["guide"]
    row = next(r for r in rows if r["path"] == ref["path"])
    raw = Path(row["location"]).read_bytes()
    require(hashlib.sha256(raw).hexdigest() == ref["sha256"] == row["sha256"], ref["path"])
    return json.loads(raw, object_pairs_hook=unique_object)
