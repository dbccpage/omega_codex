"""Pinned source and receipt helpers for grid patterns."""
from custody import digest
from custody import require
from pathlib import Path
from support.external_imports import header
import hashlib
import json


REV = "11b6c7e3c927df2658f513b6b68ea7f8929c62c5"


PREFIX = "experiments/anthropic_math_ideas/eth/proof/"


STATEMENT = "statements/EightSquareStatement"


def pinned_sources(root, graph, sources, modules, note, reading_field):
    rel = json.loads((root / graph["external_complexity_evidence"]).read_bytes())
    ledger = (root / rel["imports"]).read_bytes()
    require(rel["revision"] == REV and rel["imports_sha256"] == digest(ledger), "import ledger")
    imports = {e["source_id"]: e for e in map(json.loads, ledger.splitlines())}
    rows = {r["path"]: r for r in sources}
    result = {}
    for name in modules:
        module = name if name == STATEMENT else "networks/" + name
        row = rows[PREFIX + module + ".lean"]
        raw = Path(row["location"]).read_bytes()
        src = raw.decode("utf-8-sig")
        blob = hashlib.sha1(b"blob " + str(len(raw)).encode("ascii") + bytes([0]) + raw).hexdigest()
        snap = row["git_snapshot"]
        require(row["review_status"] == "reviewed_in_full" and row["authority_effect"] == "None"
                and row["reviewed_ranges"] == [[1,len(src.splitlines())]] and row["line_count"] == len(src.splitlines())
                and len(raw) == row["size_bytes"] and row["sha256"] == digest(raw)
                and snap["revision"] == REV and snap["blob"] == blob and snap["path"] == "eth/proof/" + module + ".lean", name)
        entry = imports[row["id"]]
        prelude, observed = header(src)
        expected_module = name.split("/")[-1] if name == STATEMENT else name.replace("/", ".")
        require(entry["module"] == expected_module, name)
        require(entry["package"] == "eth" and entry["implicit_init"] == (not prelude)
                and entry["authority_effect"] == "None" and all(e["target"] for e in entry["imports"])
                and observed == [(e["line"],e["qualifier"],e["module"]) for e in entry["imports"]], name)
        if name != STATEMENT:
            require(note in row["review_notes"] and row[reading_field].strip(), name)
        result[name] = {"id": row["id"], "git_blob": blob, "sha256": digest(raw), "path": snap["path"],
                        "range": [1,row["line_count"]], "reading": row.get(reading_field, "Previously reviewed definitions of the pieces and widths."),
                        "imports": entry["imports"], "implicit_init": not prelude}
    return result, {"upstream": rel["upstream"], "credit": rel["credit"], "revision": REV,
                    "imports_sha256": digest(ledger), "guide_sha256": graph["guide"]["sha256"]}
