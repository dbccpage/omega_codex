"""Pinned source and receipt helpers for oracle library."""
from custody import digest
from custody import require
from graphlib import TopologicalSorter
from support.external_imports import header
import json
import subprocess


MODULE = "lean4/Computation/OracleTapeBGS.lean"


ARCHIVE = "dag/derivations/29_computation/evidence/lean_receipts/computation_oracle_tape_bgs_verification.json"


def oracle_sources(graph):
    revision = graph["guide"]["repository_revision"]

    def blob(path):
        return subprocess.check_output(["git", "-C", graph["source_root"], "show", revision + ":" + path])

    archive_bytes = blob(ARCHIVE)
    archive = json.loads(archive_bytes)
    expected = {**archive["import_closure"], MODULE: archive["source_sha256"]}
    data = {path: blob(path) for path in expected}
    require(archive["verified"] is True and archive["source"] == MODULE and
            all(digest(raw) == expected[path] for path, raw in data.items()), "archived oracle sources")
    deps = {}
    for path, raw in data.items():
        _, imports = header(raw.decode("utf-8-sig"))
        deps[path] = ["lean4/" + module.replace(".", "/") + ".lean" for _, _, module in imports]
        require(set(deps[path]) <= expected.keys(), path)
    require(set(deps[MODULE]) == archive["direct_imports"].keys() and
            all(expected[p] == h for p, h in archive["direct_imports"].items()), "oracle imports")
    reached = set()

    def visit(path):
        if path not in reached:
            reached.add(path)
            for dep in deps[path]:
                visit(dep)

    visit(MODULE)
    require(reached == expected.keys(), "oracle import closure")
    return archive, digest(archive_bytes), {p: data[p] for p in TopologicalSorter(deps).static_order()}
