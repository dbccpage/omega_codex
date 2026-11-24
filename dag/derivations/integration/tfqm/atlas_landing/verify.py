"""Check the landed TFQM source trees, source graph and four integrated Atlas texts."""
import hashlib
import json
from pathlib import Path
import re
import subprocess
from urllib.parse import unquote, urlsplit

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[4]
ATLAS = ROOT / "atlas"
DAG = ROOT / "dag/derivations/tfqm"
PIN = "be848a5c3858ec1babe9201464bfc3cb66a2413a"
# Git blob of the historical source map from the reviewed migration.
REVIEWED_MAP_BLOB = "64a37a2f97c8045b04cb56b0f9517d4249482ca9"
SOURCE = "dbccpage/theory_of_finite_quantum_mechanics"
TREE_IDS = {"atlas": "b2202c5d16c48752ef61abed2a719f0251581c08",
            "dag": "ef0d1ebdc89e7e82b899b518edfa77a00e067cfe"}
DOCS = ("README.md", "atlas.md", "atlas_claim_ledger.md", "atlas_change_log.md")
# SHA-256 of each complete integrated section in UTF-8 with LF line endings.
# Verified against both text editions before consolidating their relative links.
INTEGRATED_SHA256 = {
    "README.md": "42193b5ba2b1a2a28911974299037302025c5cd65bdac870bb7c6cd652f1094e",
    "atlas.md": "b9d7f30276514fd0ca1d6411de5be5c303dd72de6a7859d74d6e5465655b17cd",
    "atlas_claim_ledger.md": "9bca0cdfa8d608e8946fff5816cfab803973744c3a5e1786b92ac0be5837bba4",
    "atlas_change_log.md": "b8d2b4a9e5937a2cfb26c40f74a068fa6a699f63be8a42631fa5612490f326eb"
}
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


def source_documents():
    data = (ATLAS / "archive/tfqm/source_map.rust-workspace.json").read_bytes()
    require(blob(data) == REVIEWED_MAP_BLOB, "reviewed Atlas source map differs from its pinned blob")
    source_map = json.loads(data)
    require(source_map["source_repository"] == SOURCE and source_map["source_revision"] == PIN,
            "wrong source revision in reviewed Atlas map")
    return {row["source"]: row["source_blob"] for row in source_map["documents"]}


SOURCE_PREFIX = "lean4/DerivationSources/Tfqm/"


def tracked_files(*roots):
    tracked = {}
    for row in git("ls-files", "--stage", "-z", "--", *roots).split(b"\0"):
        if row:
            header, path = row.decode().split("\t", 1)
            mode, oid, stage = header.split()
            require(stage == "0", f"unmerged path: {path}")
            tracked[path] = mode, oid
    return tracked


def checked_entry(tracked, path):
    require(path in tracked, f"missing transfer file: {path}")
    mode, oid = tracked[path]
    require(blob((ROOT / path).read_bytes()) == oid, f"working bytes differ from index: {path}")
    return mode, oid


def verify_dag_tree():
    prefix = DAG.relative_to(ROOT).as_posix() + "/"
    tracked = tracked_files(prefix, SOURCE_PREFIX)
    entries = {}
    for path in tracked:
        if path.startswith(SOURCE_PREFIX):
            original = path[len(SOURCE_PREFIX):]
            require(original.endswith(".lean"), f"unexpected relocated TFQM source: {path}")
        else:
            original = path[len(prefix):]
        require(original not in entries, f"duplicate pinned TFQM path: {original}")
        entries[original] = checked_entry(tracked, path)
    require(tree_id(entries) == TREE_IDS["dag"], "dag differs from its pinned source tree")
    return len(entries)


def verify_trees():
    tracked = tracked_files("atlas")
    archive = (HERE / "archive_paths.txt").read_text().splitlines()
    require(len(archive) == len(set(archive)), "duplicate archive path")
    entries = {"PROVENANCE.json": checked_entry(tracked, "atlas/PROVENANCE.json")}
    for name in archive:
        path = "atlas/archive/" + name
        entries["archive/" + name] = checked_entry(tracked, EDITIONS.get(path, path))
    originals = source_documents()
    require(set(originals) == {"atlas/" + name for name in DOCS}, "incomplete original Atlas inventory")
    for name in DOCS:
        entries[name] = checked_entry(tracked, "atlas/archive/tfqm/original/" + name)
        require(entries[name][1] == originals["atlas/" + name],
                f"archived original Atlas document differs from the pinned source: {name}")
    require(tree_id(entries) == TREE_IDS["atlas"], "atlas differs from its pinned source tree")
    return {"atlas": len(entries), "dag": verify_dag_tree()}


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
    counts = {}
    anchors = {}
    links = {}
    for name in DOCS:
        text = (ATLAS / name).read_text(encoding="utf-8")
        require(text.count(START) == text.count(END) == 1, f"missing or duplicate edition: {name}")
        actual = text.split(START, 1)[1].split(END, 1)[0]
        require(hashlib.sha256(actual.encode("utf-8")).hexdigest() == INTEGRATED_SHA256[name],
                f"line or link drift in {name}")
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
            if href in LITERALS or link.scheme or link.netloc:
                continue
            dest = unquote(link.path) or name
            require((ATLAS / dest).exists(), f"missing local target: {name} -> {href}")
            if dest in DOCS and link.fragment.startswith("tfqm-"):
                require(link.fragment in anchors[dest], f"unresolved section: {name} -> {href}")
    return counts


if __name__ == "__main__":
    print(json.dumps({"source": PIN, "files": verify_trees(), "tree_ids": TREE_IDS,
                      "graph": verify_graph(), "atlas_lines": verify_atlas()}, indent=2))
