"""Check the landed TFQM source trees, source graph and four integrated Atlas texts."""
import functools
import hashlib
import json
import os
from pathlib import Path
import posixpath
import re
import subprocess
from urllib.parse import quote, unquote, urlsplit

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[4]
ATLAS = ROOT / "atlas"
DAG = ROOT / "dag/derivations/tfqm"
PIN = "be848a5c3858ec1babe9201464bfc3cb66a2413a"
# Git blob of atlas/tfqm/source_map.rust-workspace.json from the reviewed migration.
REVIEWED_MAP_BLOB = "64a37a2f97c8045b04cb56b0f9517d4249482ca9"
SOURCE = "dbccpage/theory_of_finite_quantum_mechanics"
TREE_IDS = {"atlas": "b2202c5d16c48752ef61abed2a719f0251581c08",
            "dag": "ef0d1ebdc89e7e82b899b518edfa77a00e067cfe"}
DOCS = ("README.md", "atlas.md", "atlas_claim_ledger.md", "atlas_change_log.md")
BORN_COMPANION = "archive/finite_carriers_to_born/references.md"
EDITIONS = json.loads((HERE / "archive_editions.json").read_bytes())
START = '<!-- TFQM integrated edition begins -->\n<a id="tfqm-edition"></a>\n'
END = '<!-- TFQM integrated edition ends -->'
LINK = re.compile(r'(?<=\]\()([^()\n]*)(?=\))')
ID = re.compile(r'<a id="([^"]+)">')
# These strings occur inside code spans or as function application in a source statement.
LITERALS = {"v", "x, e", "omega_engine/research/_indexes/_master_index.yaml"}


def require(condition, message):
    if not condition:
        raise ValueError(message)


def git(*args):
    return subprocess.check_output(["git", *args], cwd=ROOT)


def blob(data):
    return hashlib.sha1(b"blob " + str(len(data)).encode() + b"\0" + data).hexdigest()


def tree_id(entries):
    """Git orders directory names as if followed by '/'. Include the executable bit."""
    tree = {}
    for path, value in entries.items():
        parent = tree
        *parts, name = path.split("/")
        for part in parts:
            parent = parent.setdefault(part, {})
        parent[name] = value

    def digest(children):
        parts = []
        for name, value in children.items():
            directory = isinstance(value, dict)
            mode, oid = ("40000", digest(value)) if directory else value
            key = name.encode() + (b"/" if directory else b"")
            parts.append((key, mode.encode() + b" " + name.encode() + b"\0" + bytes.fromhex(oid)))
        data = b"".join(row for _, row in sorted(parts))
        return hashlib.sha1(b"tree " + str(len(data)).encode() + b"\0" + data).hexdigest()

    return digest(tree)


def verify_trees():
    tracked = {}
    for row in git("ls-files", "--stage", "-z", "--", "atlas", "dag/derivations/tfqm").split(b"\0"):
        if row:
            header, path = row.decode().split("\t", 1)
            mode, oid, stage = header.split()
            require(stage == "0", f"unmerged path: {path}")
            tracked[path] = (mode, oid)

    archive = (HERE / "archive_paths.txt").read_text().splitlines()
    require(len(archive) == len(set(archive)), "duplicate archive path")
    atlas_paths = {"archive/" + p: EDITIONS.get("atlas/archive/" + p, "atlas/archive/" + p) for p in archive}
    atlas_paths.update({name: "atlas/tfqm/original/" + name for name in DOCS})
    atlas_paths["PROVENANCE.json"] = "atlas/PROVENANCE.json"
    prefix = DAG.relative_to(ROOT).as_posix() + "/"
    dag_paths = {p[len(prefix):]: p for p in tracked if p.startswith(prefix)}
    counts = {}
    for domain, paths in (("atlas", atlas_paths), ("dag", dag_paths)):
        entries = {}
        for source, dest in paths.items():
            mode, oid = tracked[dest]
            require(blob((ROOT / dest).read_bytes()) == oid, f"working bytes differ from index: {dest}")
            entries[source] = mode, oid
        require(tree_id(entries) == TREE_IDS[domain], f"{domain} differs from its pinned source tree")
        counts[domain] = len(entries)
    return counts


@functools.lru_cache(maxsize=None)
def destination(name, original, adapted):
    if original in LITERALS:
        require(original == adapted, f"changed literal: {original}")
        return original
    link = urlsplit(original)
    if not link.scheme and not link.netloc:
        path = posixpath.normpath(posixpath.join("atlas", unquote(link.path or name)))
        fragment = link.fragment
        if path in {"atlas/" + entry for entry in DOCS}:
            dest = posixpath.basename(path)
            anchor = "tfqm-" + fragment if fragment else "tfqm-edition"
            return ("" if dest == name else dest) + "#" + anchor
        if path.startswith("dag/"):
            candidate = DAG / path[4:]
        elif path == "atlas/" + BORN_COMPANION:
            # The Omega companion links to local records. EDITIONS locates the original bytes.
            candidate = ROOT / path
            require(candidate.is_file(), f"missing Born-readout companion: {path}")
        else:
            candidate = ROOT / EDITIONS.get(path, path)
        if (path.startswith(("atlas/archive/", "dag/")) or path in ("atlas/archive", "atlas/PROVENANCE.json")) and candidate.exists():
            href = quote(os.path.relpath(candidate, ATLAS).replace(os.sep, "/"), safe="/-._~")
            return href + ("#" + fragment if fragment else "")

    # Keep the earlier migration's reviewed bindings to Rust, Lean and external editions.
    fallback = urlsplit(adapted)
    if fallback.scheme or fallback.netloc:
        return adapted
    dest = ATLAS / "tfqm" / unquote(fallback.path)
    require(dest.exists(), f"missing reviewed target: {name} -> {adapted}")
    return "tfqm/" + adapted


def integrated_text(name, reviewed_sha256):
    original = (ATLAS / "tfqm/original" / name).read_text(encoding="utf-8")
    reviewed_bytes = (ATLAS / "tfqm" / name).read_bytes()
    require(hashlib.sha256(reviewed_bytes).hexdigest() == reviewed_sha256,
            f"reviewed Atlas digest differs: {name}")
    reviewed = reviewed_bytes.decode("utf-8").replace("\r\n", "\n").replace("\r", "\n")
    require(LINK.sub("", original) == LINK.sub("", reviewed), f"reviewed prose differs: {name}")
    targets = iter(LINK.findall(reviewed))
    rendered = LINK.sub(lambda m: destination(name, m[0], next(targets)), original)
    rendered = ID.sub(lambda m: f'<a id="tfqm-{m[1]}">', rendered)
    # Reserve Omega's existing generation markers for its native index.
    rendered = rendered.replace("<!-- atlas index:", "<!-- tfqm atlas index:")
    rendered = rendered.replace("<!-- end atlas index -->", "<!-- end tfqm atlas index -->")
    return rendered


def verify_graph():
    original = json.loads((DAG / "derivation_dag.json").read_bytes())
    native = json.loads((ROOT / "dag/derivation_dag.json").read_bytes())
    entry = native["source_graphs"]["tfqm"]
    require(entry["repository"] == SOURCE and entry["revision"] == PIN, "wrong source identity")
    require(entry["source_path"] == (DAG / "derivation_dag.json").relative_to(ROOT).as_posix(),
            "wrong canonical TFQM source path")
    require(entry["graph"] == original, "canonical TFQM graph differs from the source")
    nodes = {row["id"] for row in original["nodes"]}
    for r in original["routes"]:
        require(set(r["inputs"]) <= nodes and r["output"] in nodes, r["id"])
    named = set()
    for record in original["records"]:
        # TFQM requires at least one local node per record. This field can also
        # name routes and historical references outside the local node table.
        local = set(record["existing_derivation_dag_ids"]) & nodes
        require(local, f"record names no node: {record['id']}")
        named.update(local)
    require(named == nodes, "node missing from the source record crosswalk")
    return {k: len(original[k]) for k in ("nodes", "routes", "records")}


def verify_born_claim_links(navigator):
    _, heading, rest = navigator.partition("## Finite carriers to Born readout,")
    section = rest.partition("\n## ")[0]
    hrefs = re.findall(r"\[companion page\]\(([^)]+)\)", section)
    require(heading and hrefs == [BORN_COMPANION], "Born-readout navigator must link to the Omega companion")

    companion = ATLAS / BORN_COMPANION
    original = ROOT / EDITIONS["atlas/" + BORN_COMPANION]
    records = ROOT / "dag/derivations/integration/tfqm/readout_and_dynamics_records.md"
    headings = set(re.findall(r"^### (\S+)$", records.read_text(encoding="utf-8"), re.MULTILINE))
    row_link = re.compile(r"^\| [^|\n]+ \| \[`([^`]+)`\]\(([^)#]+)#([^)]*)\)", re.MULTILINE)
    expected = [claim for claim, _, _ in row_link.findall(original.read_text(encoding="utf-8"))]
    rows = row_link.findall(companion.read_text(encoding="utf-8"))
    require(len(expected) == len(set(expected)) == 105, "expected 105 distinct Born-readout source claims")
    require(sorted(claim for claim, _, _ in rows) == sorted(expected),
            "Born-readout companion claim inventory differs from its source")
    for claim, target, fragment in rows:
        require((companion.parent / target).resolve() == records, f"wrong record file for {claim}: {target}")
        require(claim in headings, f"missing Born-readout record heading: {claim}")
        require(fragment == claim.lower(), f"wrong Born-readout fragment for {claim}: #{fragment}")


def verify_atlas():
    map_bytes = (ATLAS / "tfqm/source_map.rust-workspace.json").read_bytes()
    require(blob(map_bytes) == REVIEWED_MAP_BLOB, "reviewed Atlas source map differs from its pinned blob")
    source_map = json.loads(map_bytes)
    require(source_map["source_repository"] == SOURCE and source_map["source_revision"] == PIN,
            "wrong source revision in reviewed Atlas map")
    digests = {doc["destination"]: doc["destination_sha256"] for doc in source_map["documents"]}
    require(len(source_map["documents"]) == len(DOCS)
            and set(digests) == {"atlas/tfqm/" + name for name in DOCS},
            "incomplete reviewed Atlas inventory")
    counts = {}
    anchors = {}
    links = {}
    for name in DOCS:
        text = (ATLAS / name).read_text(encoding="utf-8")
        require(text.count(START) == text.count(END) == 1, f"missing or duplicate edition: {name}")
        actual = text.split(START, 1)[1].split(END, 1)[0]
        require(actual == integrated_text(name, digests["atlas/tfqm/" + name]), f"line or link drift in {name}")
        if name == "README.md":
            verify_born_claim_links(actual)
        ids = ID.findall(actual)
        require(len(ids) == len(set(ids)) and "tfqm-edition" not in ids, f"duplicate TFQM anchor: {name}")
        anchors[name] = set(ids) | {"tfqm-edition"}
        links[name] = LINK.findall(actual)
        counts[name] = len(actual.splitlines())
    for name, hrefs in links.items():
        for href in set(hrefs):
            link = urlsplit(href)
            dest = link.path or name
            if dest in DOCS and link.fragment.startswith("tfqm-"):
                require(link.fragment in anchors[dest], f"unresolved section: {name} -> {href}")
    return counts


if __name__ == "__main__":
    print(json.dumps({"source": PIN, "files": verify_trees(), "tree_ids": TREE_IDS,
                      "graph": verify_graph(), "atlas_lines": verify_atlas()}, indent=2))
