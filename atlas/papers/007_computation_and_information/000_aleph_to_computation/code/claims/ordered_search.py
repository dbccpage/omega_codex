"""Domain checks for ordered search."""
from custody import digest
from custody import require
from pathlib import Path
from support.external_imports import checked_text
from support.external_imports import header
import hashlib
import json
import re


PREFIX = "experiments/anthropic_math_ideas/eth/proof/threesat/"


REV = "11b6c7e3c927df2658f513b6b68ea7f8929c62c5"


NOTE = "derivations/ordered_search.md"


LEAN = "code/OrderedSearch.lean"


RUST = "code/ordered_search.rs"


def inputs(root, graph, sources):
    ext = json.loads((root / graph["external_complexity_evidence"]).read_bytes())
    require(ext["revision"] == REV, "External package revision changed")
    ledger = {entry["module"]: entry for line in (root / ext["imports"]).read_bytes().splitlines()
              if (entry := json.loads(line))["package"] == "eth"}
    rows = sorted((r for r in sources if r["path"].startswith(PREFIX)), key=lambda r: r["path"])
    require(len(rows) == 45 and all(r["path"].endswith(".lean") for r in rows), PREFIX)
    modules = {}
    for row in rows:
        path = row["path"]
        module = path[len(PREFIX):-5].replace("/", ".")
        data = Path(row["location"]).read_bytes()
        snap = row["git_snapshot"]
        git_blob = hashlib.sha1(b"blob " + str(len(data)).encode() + b"\0" + data).hexdigest()
        require(snap["revision"] == REV and snap["path"] == path.split("anthropic_math_ideas/")[1]
                and snap["blob"] == git_blob, path)
        source = checked_text(row)
        lines = source.splitlines()
        review = row["ordered_search_review"]
        anchor = review["declaration"]
        pattern = r"^\s*(?:@\[[^\]]*\]\s*)?(?:public\s+|private\s+)?(?:def|theorem|structure)\s+" + re.escape(anchor) + r"\b"
        hits = [i for i, line in enumerate(lines, 1) if re.match(pattern, line)]
        require(len(hits) == 1 and len(lines) == row["line_count"] and row["review_status"] == "reviewed_in_full"
                and row["reviewed_ranges"] == [[1, len(lines)]] and NOTE in row["review_notes"] and review["scope"], path)
        prelude, sites = header(source)
        entry = ledger[module]
        require(entry["source_id"] == row["id"] and entry["implicit_init"] == (not prelude)
                and sites == [(s["line"], s["qualifier"], s["module"]) for s in entry["imports"]], module)
        modules[module] = {"source_id": row["id"], "upstream_path": snap["path"], "git_blob": git_blob,
                           "sha256": row["sha256"], "declaration_line": hits[0], "lines_read": [1, len(lines)],
                           **review, "imports": entry["imports"], "implicit_init": not prelude,
                           "in_solution_closure": entry["in_solution_closure"]}
    require(sum(m["in_solution_closure"] for m in modules.values()) == 17, PREFIX)
    files = [NOTE, LEAN, RUST, "code/check_ordered_search.py", "code/check_lean_package.py",
             "code/check_stack_projection.py", "code/external_imports.py"]
    return {"upstream": ext["upstream"], "credit": ext["credit"], "revision": REV, "modules": modules,
            "external_toolchain": ext["packages"]["eth"]["toolchain"], "package_pins": ext["packages"]["eth"]["package_pins"],
            "local_sha256": {p: digest((root / p).read_bytes()) for p in files}}
