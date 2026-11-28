"""Build just the pinned imports of OracleTapeBGS for the local cost theorem."""

from graphlib import TopologicalSorter
from pathlib import Path
import json
import os
import subprocess
import tempfile

from check_lean_package import require
from external_imports import digest, header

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


def library(host, sources):
    version = subprocess.check_output(["lean", "--version"], cwd=host, encoding="utf8").strip()
    require(version.startswith("Lean (version 4.33.0,") and "d8b18978322de05a8f3dba51ef03cf5461676c17" in version,
            "unexpected Lean compiler")
    inputs = json.dumps([version, {p: digest(b) for p, b in sorted(sources.items())}]).encode()
    cache = Path(tempfile.gettempdir()) / "omega-computation-core" / digest(inputs)
    env = dict(os.environ, LEAN_PATH=str(cache), LEAN_NUM_THREADS="1")
    for path, raw in sources.items():
        src = cache / path.removeprefix("lean4/")
        obj, seal = src.with_suffix(".olean"), src.with_suffix(".sha256")
        if (src.is_file() and src.read_bytes() == raw and obj.is_file() and seal.is_file()
                and digest(obj.read_bytes()) == seal.read_text(encoding="ascii")):
            continue
        src.parent.mkdir(parents=True, exist_ok=True)
        src.write_bytes(raw)
        with tempfile.TemporaryDirectory(dir=cache) as tmp:
            compiled = Path(tmp) / "module.olean"
            subprocess.run(["lean", "--root", str(cache), "-o", str(compiled), str(src)],
                           cwd=host, env=env, check=True)
            compiled.replace(obj)
        seal.write_text(digest(obj.read_bytes()), encoding="ascii")
    return cache, version
