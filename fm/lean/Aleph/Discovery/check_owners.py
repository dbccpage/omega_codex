"""Check the Discovery migration against live headers, declarations and the Aleph DAG.

Run from any directory. --emit-lean writes a separate Lean audit to stdout.
This source check does not establish elaboration or axiom dependencies.
"""
import argparse
import csv
import json
import re
import subprocess
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
ALEPH = HERE.parent
ROOT = ALEPH.parents[2]
BASELINE = "c3e0477ac3a64f4fbc1470731a8cd021aca1bf06"
sys.path.insert(0, str(ALEPH / "Education"))
import build_aleph_dag as dag
sys.path.insert(0, str(HERE / "Pfp/controls"))
import validate_claim_ledger as pfp


def require(ok, message):
    if not ok:
        raise ValueError(message)


def rows(path, key, size):
    with (HERE / path).open(encoding="utf-8", newline="") as handle:
        data = list(csv.DictReader(handle, delimiter="\t", strict=True))
    require(len(data) == size, f"{path}: expected {size} rows, got {len(data)}")
    require(all(None not in r and None not in r.values() for r in data), f"{path}: malformed TSV")
    ids = {tuple(r[k] for k in key) for r in data}
    require(len(ids) == size and all(all(t) for t in ids), f"{path}: missing or duplicate IDs")
    return data


def declarations(path):
    return declarations_from_text(path.read_text(encoding="utf-8"), path)


def declarations_from_text(source, path):
    text = dag.blank_noncode(source)
    spaces = re.findall(r"^namespace\s+(\S+)", text, re.M)
    require(len(spaces) == 1, f"{path}: review namespace handling")
    public = [d for d in dag.parse_declarations(text) if d["visibility"] == "public"]
    names = {d["name"]: d["kind"] for d in public}
    require(len(names) == len(public), f"{path}: duplicate names")
    return spaces[0], names


def check_history(row, ns, decls):
    legacy = (HERE / row["legacy"]).relative_to(ROOT).as_posix()
    spec = f"{BASELINE}:{legacy}"
    try:
        blob = subprocess.check_output(["git", "rev-parse", "--verify", spec],
                                       cwd=ROOT, text=True).strip()
        source = subprocess.check_output(["git", "cat-file", "blob", blob],
                                         cwd=ROOT, encoding="utf-8")
    except subprocess.CalledProcessError as exc:
        raise ValueError(f"Historical source unavailable: {spec}; fetch the baseline revision") from exc
    require(blob == row["source_blob"], f"wrong historical blob for {legacy}")
    old_ns, old_decls = declarations_from_text(source, legacy)
    require(old_ns == ns, f"historical namespace changed for {legacy}")
    missing = {name: kind for name, kind in old_decls.items() if decls.get(name) != kind}
    require(not missing, f"lost or changed declaration kinds in {legacy}: {missing}")
    return len(old_decls), len(set(decls) - set(old_decls))


def check(check_baseline=False):
    owners = rows("OWNERS.tsv", ["legacy"], 29)
    require({p.relative_to(HERE).as_posix() for p in HERE.rglob("*.lean")} ==
            {r["legacy"] for r in owners}, "unmapped legacy module")
    graph = json.loads(dag.OUT_PATH.read_text(encoding="utf-8"))
    nodes = {n["path"]: n for n in graph["file_nodes"]}
    aggregate = dag.scan_file(dag.AGGREGATE, {})["imports"]
    require(not any(m.startswith("Aleph.Discovery.") for m in aggregate), "aggregate uses redirect")
    occupied = [n.get("reading_address") for n in nodes.values()]
    theorem_names, by_owner, by_title = set(), {}, {}
    retained, added = 0, 0
    for row in owners:
        path = ALEPH / row["owner"]
        old = HERE / row["legacy"]
        node = dag.scan_file(path, {})
        saved = nodes[node["path"]]
        address = node["reading_address"]
        require(re.fullmatch(r"[0-9]+(?:\.[0-9]+){4}", address) and
                occupied.count(address) == 1, f"bad or shared address {address}")
        require(node["rung"] == row["rung"] and saved["in_aggregate_closure"]
                and saved["section_id"] == f"aleph:sec_{address}"
                and saved["norm_sha16"] == node["norm_sha16"], f"stale DAG for {path}")
        require(aggregate.count(node["id"]) == 1, f"missing or repeated owner {path}")
        require(not any(m.startswith("Aleph.Discovery.") for m in node["imports"]),
                f"numbered owner imports redirect {path}")
        require(dag.blank_noncode(old.read_text(encoding="utf-8")).strip() ==
                "import " + node["id"], f"redirect contains extra code or wrong import {old}")
        ns, decls = declarations(path)
        require(ns == row["namespace"], f"namespace changed in {path}")
        require(re.fullmatch(r"[0-9a-f]{40}", row["source_blob"]), f"invalid blob ID for {old}")
        if check_baseline:
            old_count, new_count = check_history(row, ns, decls)
            retained += old_count
            added += new_count
        names = {k for k, kind in decls.items() if kind == "theorem"}
        require(len(names) == int(row["public_theorems"]), f"theorem count changed in {path}")
        require(not node["sorry_count"] and not node["custom_axiom_count"], f"proof hole in {path}")
        theorem_names.update(f"{ns}.{n}" for n in names)
        by_owner[node["path"]] = (ns, decls)
        by_title[old.stem] = names
    require(len(theorem_names) == 1145, "public theorem census or namespace collision")
    tree_path = ALEPH / "_aleph_tree.json"
    require(tree_path.is_file(), "missing address tree")
    saved_tree = json.loads(tree_path.read_text(encoding="utf-8"))
    require(saved_tree == dag.address_tree_document(),
            "address tree does not match filenames and OWNERS.tsv")
    place_errors = dag.owner_import_place_errors(
        dag.AGGREGATE.read_text(encoding="utf-8"),
        [Path(row["owner"]).stem for row in owners],
    )
    require(not place_errors, place_errors[:3])
    if check_baseline:
        require((retained, added) == (1506, 3),
                f"historical declaration census differs: retained={retained}, added={added}")
    rows("Cogops/CLAIM_LEDGER.tsv", ["id"], 152)
    claims = rows("ProjectionObstruction/CLAIM_LEDGER.tsv", ["id"], 117)
    ids = {c["id"] for c in claims}
    audit = rows("ProjectionObstruction/fidelity_audit.tsv", ["module", "theorem"], 352)
    for r in audit:
        require(r["theorem"] in by_title[r["module"]], f"wrong theorem owner {r}")
        require(not r["ledger_row"] or r["ledger_row"] in ids, f"unknown ledger reference {r}")
    require(sum(len(by_title[t]) for t in {r["module"] for r in audit}) == len(audit),
            "incomplete PO audit")
    ledger = "Pfp/CLAIM_LEDGER.tsv"
    errors = pfp.validate((HERE / ledger).read_text(encoding="utf-8"))
    require(not errors, errors[:3])
    for row in rows(ledger, ["canonical_claim_id"], 708):
        if row["formalization_status"] == "none":
            continue
        modules = row["lean_module"].split("; ")
        for module in modules:
            if module not in by_owner:
                require(module in {
                    "fm/lean/Aleph/1.1.0.0.10.DetectorAdmissionLemmas.lean",
                    "fm/lean/Aleph/1.1.0.0.141.ProposalAdmissionBridge.lean"
                }, f"unknown module {module}")
                by_owner[module] = declarations(ROOT / module)
        used = set()
        for item in row["lean_declaration"].split("; "):
            name = re.sub(r" \(mp[r]?\)$", "", item)
            hits = [m for m in modules if name.removeprefix(by_owner[m][0] + ".") in by_owner[m][1]]
            require(len(hits) == 1, f"{row['canonical_claim_id']}: {item} matched {hits}")
            used.add(hits[0])
        require(used == set(modules), f"unused module for {row['canonical_claim_id']}")
    return sorted(theorem_names)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--emit-lean", action="store_true")
    parser.add_argument("--check-history", action="store_true",
                        help="verify baseline blobs and retained public declaration names/kinds")
    args = parser.parse_args()
    names = check(check_baseline=args.check_history)
    if args.emit_lean:
        print("import Aleph")
        for name in names:
            print("#print axioms", name)
    else:
        print(f"Source check passed for 29 owners, {len(names)} theorem names, "
              "977 claim rows and 352 PO audit rows. Lean replay is separate.")
        if args.check_history:
            print("Historical source check passed for 1,506 retained and 3 added declarations.")
