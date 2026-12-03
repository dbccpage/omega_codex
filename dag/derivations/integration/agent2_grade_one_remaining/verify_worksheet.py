"""Compare the supplied Agent 2 worksheet to the proof records at a Git revision."""
import argparse
import csv
from functools import cache
import hashlib
import json
from pathlib import Path
import re
import subprocess


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("worksheet", type=Path)
    parser.add_argument("revision", nargs="?", default="HEAD")
    args = parser.parse_args()
    root = Path(__file__).resolve().parents[4]
    revision = subprocess.check_output(
        ["git", "-C", str(root), "rev-parse", "--verify", "--end-of-options", f"{args.revision}^{{commit}}"],
        text=True,
    ).strip()

    @cache
    def blob(path):
        return subprocess.check_output(["git", "-C", str(root), "show", f"{revision}:{path}"])

    @cache
    def relocations():
        return json.loads(blob("dag/derivations/lean_receipt_relocations.json"))

    @cache
    def source_blob(path):
        try:
            return subprocess.check_output(
                ["git", "-C", str(root), "show", f"{revision}:{path}"], stderr=subprocess.DEVNULL
            )
        except subprocess.CalledProcessError:
            if path not in relocations():
                raise
            return blob(relocations()[path])

    def require(ok, message):
        if not ok:
            raise SystemExit(message)

    with args.worksheet.open(encoding="utf-8-sig", newline="") as f:
        targets = [row["target"] for row in csv.DictReader(f, delimiter="\t")]
    require(len(set(targets)) == len(targets) == 119, "Expected 119 distinct input targets")
    index = blob("dag/derivations/integration/agent2_grade_one_remaining/README.md").decode()
    rows = re.findall(r"^\| (OWE-\d+) \| (.*)$", index, re.M)
    require(len(rows) == len(targets) and {t for t, _ in rows} == set(targets),
            "Index and worksheet have different or duplicate targets")

    dag = json.loads(blob("dag/derivation_dag.json"))
    nodes = {node["id"]: node for node in dag["nodes"]}
    owners = {}
    for edge in dag["edges"]:
        if edge["kind"] == "extends_to" and nodes[edge["from"]]["bucket"] == "DERIVED":
            proof = nodes[edge["from"]]
            # Several obligations can share a proof owner. The discharge edge
            # identifies the declarations assigned to this particular target.
            assignment = re.match(r"Resolved by (?:the existing )?" + re.escape(proof["id"]) +
                                  r" \(([^()]+)\)\.", edge.get("note", ""))
            if assignment:
                declarations = set(re.split(r",\s*(?:and )?| and ", assignment[1]))
                owners.setdefault(edge["to"], []).append((proof, declarations))
    inventory = {entry["module"]: entry for entry in dag["lean_inventory"]}
    used_modules = set()
    used_declarations = set()
    axioms = set()
    for target, row in rows:
        require(nodes[target]["status_detail"] == "DISCHARGED_PROOF_OBLIGATION", f"Open target {target}")
        names = set(re.findall(r"`([A-Za-z][\w']*)`", row))
        require(names, f"Missing declarations for {target}")
        matches = [proof for proof, declarations in owners.get(target, [])
                   if declarations == names and names <= set(proof["artifacts"]["lean_theorems"])]
        require(len(matches) == 1, f"Expected one matching proof owner for {target}, got {len(matches)}")
        artifacts = matches[0]["artifacts"]
        module = artifacts["lean_module"]
        receipt = json.loads(blob(artifacts["receipt_json"]))
        require(inventory[module]["receipt"] == artifacts["receipt_json"] and
                inventory[module]["source"] == receipt["source"] == artifacts["lean_file"] and
                receipt["verified"] and names <= receipt["dependencies"].keys(),
                f"Unbound proof for {target}")
        received = {**receipt["direct_imports"], **receipt["import_closure"],
                    receipt["source"]: receipt["source_sha256"]}
        for path, sha in received.items():
            require(hashlib.sha256(source_blob(path)).hexdigest() == sha, f"Stale source {path}")
        if "scoped_lakefile_sha256" in receipt:
            project = str(Path(artifacts["receipt_json"]).parent / "lakefile.toml")
            require(hashlib.sha256(blob(project)).hexdigest() == receipt["scoped_lakefile_sha256"],
                    f"Stale scoped project for {target}")
        used_modules.add(module)
        for name in names:
            deps = set(receipt["dependencies"][name])
            require(deps <= {"propext", "Quot.sound"}, f"Unexpected dependencies for {module}.{name}")
            axioms.update(deps)
            used_declarations.add((module, name))
    print(f"{revision}: {len(rows)} worksheet targets, {len(used_modules)} proof modules, "
          f"{len(used_declarations)} cited declarations. Dependencies: {', '.join(sorted(axioms))}.")


if __name__ == "__main__":
    main()
