"""Verify the manuscript's local pointers, claim dependencies and recorded input hashes."""

import argparse
import hashlib
import json
import re
import subprocess
import tomllib
from pathlib import Path
from urllib.parse import unquote, urlsplit

import yaml


PAPER = Path(__file__).resolve().parents[1]
ROOT = PAPER.parents[1]


def require(condition, message):
    if not condition:
        raise ValueError(message)


def text(path):
    return path.read_text(encoding="utf-8-sig")


def sha256(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def verify_distribution(source_map):
    path = ROOT / "REPRODUCTION.json"
    if not path.is_file():
        return
    receipt = json.loads(text(path))
    require(receipt["format"] == "omega-classical-action-reproduction-v1", "Unknown archive format")
    require(re.fullmatch(r"[0-9a-f]{40}", receipt["omega_revision"]), "Invalid Omega revision")
    require(receipt["edition"] == source_map["manuscript"]["version"], "Archive edition differs")
    require(receipt["rust_inputs_revision"] == source_map["roots"]["omega"]["rust_inputs_revision"], "Rust revision differs")
    files = receipt["sha256"]
    require(source_map["manuscript"]["paper"] in files and receipt["instructions"] in files, "Archive inventory is incomplete")
    for name, digest in files.items():
        resolved = (ROOT / name).resolve()
        require(resolved.is_relative_to(ROOT) and resolved.is_file(), f"Missing archive member: {name}")
        require(sha256(resolved) == digest, f"Archive member differs: {name}")
    print(f"{len(files)} archived files matched for Omega {receipt['omega_revision']}.")


def check_pointer(base, pointer):
    parts = urlsplit(pointer)
    if parts.scheme == "https":
        require(bool(parts.netloc), f"Invalid source link: {pointer}")
        return
    require(not parts.scheme and not parts.netloc, f"Invalid repository link: {pointer}")
    target = (base / unquote(parts.path)).resolve()
    require(target.is_relative_to(ROOT) and target.is_file(), f"Missing file: {pointer}")
    if parts.fragment:
        body = text(target)
        anchors = set(re.findall(r'<a (?:name|id)="([^"]+)"></a>', body))
        for heading in re.findall(r"^#{1,6} (.+)$", body, re.MULTILINE):
            anchors.add(re.sub(r"[^\w -]", "", heading.lower()).replace(" ", "-"))
        require(unquote(parts.fragment) in anchors, f"Missing anchor: {pointer}")


def check_claims(ledger):
    claims = ledger["claims"]
    paper_file = ledger["paper_identity"]["paper_file"]
    paper = text(PAPER / paper_file)
    require(paper.startswith("# " + ledger["paper_identity"]["title"] + "\n"), "Title differs")
    require("Version " + str(ledger["paper_identity"]["version"]) in paper, "Version differs")
    ordered = [claim["claim_id"] for claim in claims]
    md_ids = re.findall(r"^\| (CAW-\d+) \|", text(PAPER / "paper_claim_ledger.md"), re.MULTILINE)
    require(ordered == md_ids and len(set(ordered)) == len(ordered), "Claim IDs differ or repeat")
    deps = {claim["claim_id"]: claim["depends_on"] for claim in claims}
    completed = set()
    while len(completed) < len(deps):
        ready = {key for key, needs in deps.items() if set(needs) <= completed} - completed
        require(ready, "Missing claim dependency or dependency cycle")
        completed.update(ready)
    for claim in claims:
        require(claim["terms"] and claim["statement"] and claim["limit"], claim["claim_id"])
        require(claim["status"] in {"PROVED_UNDER_TERMS", "OPEN"}, claim["claim_id"])
        require(claim["paper_pointer"].startswith(paper_file + "#"), claim["claim_id"])
        check_pointer(PAPER, claim["paper_pointer"])
        kinds = {e["kind"] for e in claim["evidence"]}
        require(("written_proof" in kinds) == (claim["status"] == "PROVED_UNDER_TERMS"), claim["claim_id"])
        for evidence in claim["evidence"]:
            require(evidence["scope"], claim["claim_id"])
            check_pointer(PAPER, evidence["pointer"])
    return len(claims)


def verify_sources(source_map, tfqm_root):
    docs = source_map["manuscript"]
    dag = source_map["omega_dag"]
    rust = source_map["rust"]
    source = source_map["sources"]["published"]
    paths = {value for key, value in docs.items() if key not in {"root", "version"}}
    paths.update(value for key, value in source_map["paper_checks"].items() if key != "root")
    paths.update(source_map["earlier_notes"]["paths"])
    paths.update(dag[key] for key in ("graph", "supplemental_record", "rust_replay_receipt"))
    paths.update(rust[key] for key in ("workspace", "crate", "manifest", "hook_source", "upstream_manifest", "paper_crate", "paper_lockfile"))
    for key in ("implementation", "imported_tests", "paper_tests", "historical_inputs"):
        paths.update(rust[key])
    scored_files = [*rust["implementation"], *rust["imported_tests"]]
    shared_files = [
        Path(name) for name in (
            rust["manifest"], rust["upstream_manifest"], rust["hook_source"],
            *scored_files, *rust["paper_tests"],
        )
    ]
    shared_files.extend(Path(name).with_suffix(".contract.score.yaml") for name in scored_files)
    for rel in shared_files:
        paper_rel = Path(rust["paper_crate"]) / rel.relative_to(rust["crate"])
        require(sha256(ROOT / rel) == sha256(ROOT / paper_rel), f"Paper crate differs: {paper_rel}")
        paths.update((rel.as_posix(), paper_rel.as_posix()))
    paths.add(source["path"])
    workspace = ROOT / rust["workspace"]
    members = tomllib.loads(text(workspace))["workspace"]["members"]
    for record in dag["records"].values():
        paths.update(value for key, value in record.items() if key in {"derivation", "lean", "receipt", "rust"})
        if "cargo_test_target" in record:
            test = record["cargo_test_target"]
            candidates = [
                manifest.parent / "tests" / (test["target"] + ".rs")
                for pattern in members
                for manifest in workspace.parent.glob(f"{pattern}/Cargo.toml")
                if manifest.parent.name == test["package"]
                and tomllib.loads(text(manifest))["package"]["name"] == test["package"]
            ]
            require(len(candidates) == 1, f"Could not locate Cargo package {test['package']}")
            paths.add(candidates[0].relative_to(ROOT).as_posix())
        receipt = json.loads(text(ROOT / record["receipt"]))
        require(receipt["verified"] and receipt["source"] == record["lean"], record["lean"])
        imports = {**receipt["direct_imports"], **receipt["import_closure"]}
        for name, digest in {**imports, receipt["source"]: receipt["source_sha256"]}.items():
            require(sha256(ROOT / name) == digest, f"Lean receipt differs: {name}")
    for rel in paths:
        resolved = (ROOT / rel).resolve()
        require(resolved.is_relative_to(ROOT) and resolved.exists(), f"Missing Omega path: {rel}")
    require(sha256(ROOT / source["path"]) == source["sha256"], "Publisher PDF differs")
    checks = source_map["paper_checks"]
    analytic = json.loads(text(ROOT / checks["exact_receipt"]))
    require(sha256(ROOT / checks["symbolic"]) == analytic["source_sha256"], "Analytic checker differs")
    rust_receipt = json.loads(text(ROOT / dag["rust_replay_receipt"]))
    for rel, digest in rust_receipt["input_sha256"].items():
        require(sha256(ROOT / rel) == digest, f"Rust replay input differs: {rel}")
    if tfqm_root:
        revision = source_map["roots"]["tfqm"]["revision"]
        upstream = source_map["upstream"]
        tree = subprocess.check_output(
            ["git", "-C", str(tfqm_root), "rev-parse", revision + ":" + upstream["crate"]], text=True
        ).strip()
        require(tree == source_map["roots"]["tfqm"]["crate_git_tree"], "Upstream crate pin differs")
        upstream_bytes = subprocess.check_output(
            ["git", "-C", str(tfqm_root), "show", f"{revision}:{upstream['crate']}/Cargo.toml"]
        )
        require((ROOT / rust["upstream_manifest"]).read_bytes() == upstream_bytes, "Archived TFQM manifest differs")
        external = [*upstream["records"].values(), source_map["earlier_notes"]["upstream_directory"]["path"]]
        for rel in external:
            subprocess.run(["git", "-C", str(tfqm_root), "cat-file", "-e", revision + ":" + rel], check=True)
    return len(paths), len(rust_receipt["input_sha256"]), len(shared_files)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--tfqm-root", type=Path, help="Optional local TFQM checkout for pinned Git objects")
    args = parser.parse_args()
    source_map = yaml.safe_load(text(PAPER / "source_map.yaml"))
    verify_distribution(source_map)
    ledger = yaml.safe_load(text(PAPER / "paper_claim_ledger.yaml"))
    require(source_map["manuscript"]["version"] == ledger["paper_identity"]["version"], "Map version differs")
    count = check_claims(ledger)
    paths, hashes, shared = verify_sources(source_map, args.tfqm_root)
    docs = source_map["manuscript"]
    links = 0
    for key in ("paper", "claims", "changes", "guide", "reproduction"):
        path = ROOT / docs[key]
        for pointer in re.findall(r"\[[^\]\n]*\]\(([^)\s]+)\)", text(path)):
            check_pointer(path.parent, pointer)
            links += 1
    print(f"{count} claims, {paths} Omega paths, {links} link targets, {hashes} Rust input hashes.")
    print(f"{shared} Rust crate files matched between the paper and the workspace.")
    print("Recorded Lean source closures and publisher PDF matched.")
    if args.tfqm_root:
        print("TFQM records and crate tree matched the cited revision.")


if __name__ == "__main__":
    main()
