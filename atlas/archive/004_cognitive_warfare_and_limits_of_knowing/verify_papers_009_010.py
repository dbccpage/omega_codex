"""Replay a reading edition and compare its verification receipt. Standard library only."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys

ARCHIVE = Path(__file__).resolve().parent
REPO = ARCHIVE.parents[2]
SOURCE_REVISION = "75e7487a7929ebeb6981f15624eef2b860ad0978"
LEGACY_PACKAGE = "dag/derivations/publication_records/evidence/longitudinal-publication-source-20261101/witnessed_decisions"
PAPERS = {"009": "100_compressed_assertions_and_epistemic_integrity",
          "010": "110_situated_inquiry_coupling_feedback_and_retained_distinctions"}


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def check_legacy_inputs(parent):
    inventory = REPO / "dag/derivations/cw_migration/inventory.jsonl"
    rows = [json.loads(line) for line in inventory.read_text(encoding="utf-8").splitlines()]
    hashes = {}
    for row in rows:
        source = Path(row["path"])
        if source.parent.as_posix() == LEGACY_PACKAGE and source.suffix == ".py":
            path = parent / "witnessed_decisions" / source.name
            if sha(path) != row["sha256"]:
                raise ValueError(f"legacy input differs from migration inventory: {path}")
            hashes[source.name] = row["sha256"]
    if not hashes:
        raise ValueError("legacy package missing from inventory")
    return hashes


def replay(folder, script, saved, env, *args):
    command = [sys.executable, "-B", str(folder / script), *args]
    # Python text stdout on Windows uses the host newline. The published JSON uses LF.
    output = subprocess.check_output(command, cwd=folder, env=env).replace(b"\r\n", b"\n")
    if output != (folder / saved).read_bytes():
        raise ValueError(f"{script} did not reproduce {saved}")
    return sha(folder / saved)


def verification(paper, legacy_parent):
    folder = ARCHIVE / PAPERS[paper]
    env = {**os.environ, "PYTHONPATH": "", "PYTHONNOUSERSITE": "1", "PYTHONOPTIMIZE": "0",
           "PYTHONIOENCODING": "utf-8"}
    inputs = [folder / "paper.md", Path(__file__).resolve()]
    result = {"paper": paper, "archive_source_revision": SOURCE_REVISION}
    if paper == "009":
        result["legacy_package_sha256"] = check_legacy_inputs(legacy_parent)
        env["PYTHONPATH"] = str(legacy_parent)
        edition = "editions/0.2/"
        inputs.extend([folder / "code/assertion_audit.py",
                       *(folder / edition / "fixtures").glob("*.json")])
        jobs = [("code/epistemic_witnesses.py", "receipts/epistemic_witnesses.json", []),
                ("code/blind_source_experiment.py", "receipts/blind_source_experiment.json", []),
                (edition + "code/process_witness_check.py",
                 edition + "receipts/process_witness_receipt.json", ["--receipt"])]
        roles = {}
        for role in ("positive", "negative"):
            text = subprocess.check_output([sys.executable, "-B", str(folder / jobs[-1][0]),
                                            str(folder / edition / "fixtures" / f"{role}.json")],
                                           env=env, text=True).strip()
            if text != role.upper() + "_HOLDS":
                raise ValueError(f"unexpected {role} fixture verdict: {text}")
            roles[role] = text
        result["process_fixture_checks"] = roles
        formal = [("lean/WarrantAndDeception.lean", "receipts/warrant_and_deception_axioms.txt"),
                  (edition + "lean4/ProcessWitnessEdition.lean", edition + "receipts/process_witness_axioms.txt")]
    else:
        jobs = [("code/situated_inquiry_check.py", "receipts/situated_inquiry_receipt.json", [])]
        formal = [("lean/SituatedInquiry.lean", "receipts/situated_inquiry_axioms.txt")]
        sys.path.insert(0, str(folder / "code"))
        from audit_window import window_comparison
        inputs.append(folder / "code/audit_window.py")
        window = window_comparison()
        fixture = json.loads((folder / jobs[0][1]).read_bytes())["proxy_pursuit_vs_patience"]
        for delay, example in ((3, "legitimate_delayed_payoff"), (8, "proxy_trap")):
            archived = next(row for row in fixture[example] if row["policy"] == "audited_window")
            row = window["delays"][delay]
            if (row["stop"], row["realized"]) != (archived["stopped_step"], archived["cum_obj"]):
                raise ValueError(f"window rule disagrees with {example}")
        result["audit_window"] = window

    result["reproduced_output_sha256"] = {
        saved: replay(folder, script, saved, env, *args) for script, saved, args in jobs
    }
    inputs.extend(folder / script for script, _, _ in jobs)
    study = REPO / "experiments/institutional_knowledge_transfer"
    subprocess.run([sys.executable, "-B", str(study / "python/encounters.py"), "--verify"],
                   env=env, stdout=subprocess.PIPE, check=True)
    encounters = study / "receipts/encounters.json"
    inputs.append(encounters)
    data = json.loads(encounters.read_bytes())
    if paper == "009":
        blind = json.loads((folder / "receipts/blind_source_experiment.json").read_bytes())
        result["held_out_evaluation"] = {name: blind[name]["by_split"]["held_out_eval"]
                                         for name in ("baseline_checklist", "warrant_audited_evaluator")}
        result["binary_census"] = json.loads((folder / "receipts/epistemic_witnesses.json").read_bytes())["counts"]
        result["and_checker"] = data["adaptive_evidence"]
    else:
        teaching = data["experiments"]["05_structured_compression"]
        lookup = data["experiments"]["04_copy_without_application"]
        result["transfer"] = {key: teaching[key] for key in
                              ("distinct_rules", "first_learner_heldout_correct_of_64", "newcomer_heldout_correct_of_64")}
        result["transfer"]["table_only_unseen_abstentions_of_64"] = lookup["unseen_abstentions_of_64"]

    result["archived_lean_4_35_0"] = {}
    for source, log in formal:
        inputs.extend([folder / source, folder / log])
        names = re.findall(r"^#print axioms (\w+)$", (folder / source).read_text(encoding="utf-8"), re.M)
        recorded = re.findall(r"^'[^']+\.(\w+)' ", (folder / log).read_text(encoding="utf-8"), re.M)
        if not names or names != recorded:
            raise ValueError(f"printed-declaration inventory differs: {source}")
        result["archived_lean_4_35_0"][source] = {"printed_declarations": len(names), "axiom_transcript": log}
    result["formal_check"] = "Archived source and axiom transcript hashes and printed names checked. No new Lean build."
    result["input_sha256"] = {path.relative_to(REPO).as_posix(): sha(path) for path in sorted(inputs)}
    return result


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("paper", choices=PAPERS)
    parser.add_argument("--legacy-parent", type=Path, help="directory containing the pinned witnessed_decisions package")
    parser.add_argument("--print-receipt", action="store_true", help="print the fresh receipt to stdout")
    args = parser.parse_args()
    if args.paper == "009" and args.legacy_parent is None:
        parser.error("009 requires --legacy-parent (see the archive reading guide)")
    actual = verification(args.paper, args.legacy_parent.resolve() if args.legacy_parent else None)
    if args.print_receipt:
        print(json.dumps(actual, indent=2, sort_keys=True))
    else:
        path = ARCHIVE / PAPERS[args.paper] / "receipts/reading_edition.json"
        if actual != json.loads(path.read_bytes()):
            raise SystemExit(f"FAIL: replay differs from {path}")
        print(f"PASS Paper {args.paper}: finite replays, source bindings and reading edition receipt")


if __name__ == "__main__":
    main()
