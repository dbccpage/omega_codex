"""Reconcile the five encyclopedia digests with the two historical source trees."""
from collections import Counter
import hashlib
import json
from pathlib import Path
import re
import subprocess


ROOT = Path(__file__).resolve().parents[1]
INTAKE = "experiments/z_jhc/"
INDEX = INTAKE + "source_file_index.jsonl"
MANIFEST = INTAKE + "_encyclopedia_intake/source_pin_manifest.json"
LEDGER = INTAKE + "owe_05_bundle/dag_owe_05_occurrence_license/CLAIM_LEDGER.md"
PREFIXES = {
    INTAKE + "dag_derivations/": "dag/derivations/",
    INTAKE + "owe_05_bundle/dag_owe_05_occurrence_license/": "dag/derivations/owe_05_occurrence_license/",
    INTAKE + "owe_05_bundle/codex_omega_one/": "apps/codex_omega_one/",
    INTAKE + "owe_05_bundle/grade5_campaign/": "experiments/grade5_campaign/",
}
RECORD = "derivations/reader_source_evidence.json"


def git_tree(repo, revision):
    listing = subprocess.check_output(["git", "-C", str(repo), "ls-tree", "-rz", revision])
    tree = {}
    for line in listing.split(b"\0"):
        if line:
            head, name = line.split(b"\t", 1)
            _, kind, oid = head.split()
            if kind == b"blob":
                tree[name.decode()] = oid.decode()
    return tree


def source_bytes(row):
    data = Path(row["location"]).read_bytes()
    if hashlib.sha256(data).hexdigest() != row["sha256"]:
        raise ValueError(row["path"])
    return data


def canonical_path(path):
    for prefix, root in PREFIXES.items():
        if path.startswith(prefix):
            return root + path.removeprefix(prefix)
    return path


def reconcile(graph, sources):
    rows = {row["path"]: row for row in sources}
    manifest = json.loads(source_bytes(rows[MANIFEST]))
    index = [json.loads(line) for line in source_bytes(rows[INDEX]).splitlines()]
    pins = {entry["intake_path"]: entry for entry in manifest["entries"]}
    positions = {row["path"]: i for i, row in enumerate(index, 1)}
    if len(pins) != len(manifest["entries"]) or len(positions) != len(index):
        raise ValueError("duplicate source path")
    reported = manifest["counts"]
    if (reported["intake_paths"] != len(pins) or manifest["authority_effect"] != "None"
            or any(reported[k] != sum(v["located"] == k for v in pins.values())
                   for k in ("pin", "supplemental_pin", "pull_request", "absent"))
            or any(Path(k).name != v["intake_name"] for k, v in pins.items())):
        raise ValueError("published pin counts or filenames differ")
    repo = graph["source_root"]
    primary = manifest["pin_commit"]
    supplemental = manifest["reader_e_supplemental_pin_commit"]
    trees = {rev: git_tree(repo, rev) for rev in (primary, supplemental)}
    result = []
    for reader in "ABCDE":
        digest = rows[INTAKE + f"_encyclopedia_intake/reader_{reader}.md"]
        lines = source_bytes(digest).decode("utf-8-sig").splitlines()
        for i, line in enumerate(lines):
            if not line.startswith("- path: "):
                continue
            path = line.removeprefix("- path: ").strip().strip("`")
            first = i - 1
            while first >= 0 and not lines[first].strip():
                first -= 1
            if (first < 0 or not re.fullmatch(r"#{2,3} " + re.escape(path), lines[first])
                    or any(not text.startswith("- " + key + ": ") for text, key in
                           zip(lines[i+1:i+5], ("statement", "scope", "depends_on", "gap"), strict=True))):
                raise ValueError(f"unexpected reader entry at {reader} line {i + 1}")
            pin = pins.get(path)
            revision = supplemental if pin and pin["located"] == "supplemental_pin" else primary
            tree = trees[revision]
            canonical = canonical_path(path)
            entry = dict(reader=reader, reader_source_id=digest["id"], lines=[first + 1, i + 5],
                         index_line=positions[path], intake_path=path, revision=revision,
                         canonical_path=canonical, git_blob=tree[canonical])
            if pin:
                named = pin["canonical_path"]
                expected_url = f"{manifest['pin_repo']}/blob/{revision}/{named}"
                if pin["blob"] != expected_url or named not in tree:
                    raise ValueError(f"invalid upstream pointer for {path}")
                entry["resolution"] = "published_pin"
                if canonical != named:
                    if path != LEDGER:
                        raise ValueError(f"unexpected directory mismatch for {path}")
                    entry.update(resolution="corrected_directory", published_path=named,
                                 published_git_blob=tree[named])
            else:
                entry["resolution"] = "local_directory_match"
            result.append(entry)
    if (len(result) != len(positions) or {r["intake_path"] for r in result} != set(positions)
            or not pins.keys() <= positions.keys()):
        raise ValueError("digest, index and manifest cover different paths")
    return dict(authority_effect="None", by_reader=dict(Counter(r["reader"] for r in result)),
                by_resolution=dict(Counter(r["resolution"] for r in result)), entries=result)


def validate(root, graph, sources):
    if graph["reader_source_evidence"] != RECORD or reconcile(graph, sources) != json.loads((root / RECORD).read_bytes()):
        raise ValueError("reader source reconciliation differs")
    supplement = json.loads((root / graph["source_snapshot_supplement"]).read_bytes())
    revision = supplement["revision"]
    tree = git_tree(graph["source_root"], revision)
    inventory = {r["id"]: r for r in sources}
    seen = set()
    for new in supplement["added"]:
        row = inventory[new["source_id"]]
        key = new["path"]
        if (key in seen or row["path"] != key or tree[key] != new["git_blob"]
                or row["sha256"] != new["sha256"] or row["git_snapshot"]["revision"] != revision):
            raise ValueError(key)
        seen.add(key)
    for version in supplement["changed_versions"]:
        row = inventory[version["original_source_id"]]
        key = version["path"]
        if (key in seen or row["path"] != key or tree[key] != version["git_blob"]
                or row["sha256"] != version["original_sha256"] or row["sha256"] == version["sha256"]):
            raise ValueError(key)
        new = version_bytes(graph, version)
        same = source_bytes(row).replace(b"\r\n", b"\n") == new.replace(b"\r\n", b"\n")
        if same != version["line_endings_only"] or version["authority_effect"] != "None":
            raise ValueError(key)
        seen.add(key)
    # The historical supplement covers the local intake before the separate OpenAI collection.
    local_count = sum("openai_math_248" not in r["scopes"] for r in sources)
    if (local_count != supplement["original_inventory_size"] + len(supplement["added"])
            or supplement["visible_paths"] != supplement["visible_unchanged"] + len(seen)
            or supplement["authority_effect"] != "None"):
        raise ValueError("source supplement totals differ")


def version_bytes(graph, row):
    raw = subprocess.check_output(["git", "-C", graph["source_root"], "cat-file", "blob", row["git_blob"]])
    if len(raw) != row["size_bytes"] or hashlib.sha256(raw).hexdigest() != row["sha256"]:
        raise ValueError(row["path"])
    return raw


if __name__ == "__main__":
    graph = json.loads((ROOT / "computation_dag.json").read_bytes())
    sources = [json.loads(line) for line in (ROOT / graph["source_inventory"]).read_bytes().splitlines()]
    from restore_snapshot import materialize
    materialize(graph, sources)
    validate(ROOT, graph, sources)
    print("Verified the digest spans, source paths and Git blobs for all five readers.")
