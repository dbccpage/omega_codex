"""Replay the observer-context editions.

Compiles the four Lean 4.35.0 modules, checks the committed axiom receipts,
checks the fixture expectations, regenerates the Python receipts, and compares
them to the independent Rust replay. Exits non-zero on any mismatch. Prints one JSON object.
"""

from __future__ import annotations

import importlib.util
import json
import os
import re
import subprocess
import sys
import tempfile
from pathlib import Path

ROOT = Path(__file__).resolve().parents[3]
LEAN = os.environ.get("PAPER_LEAN", "lean +leanprover/lean4:v4.35.0").split()
EXPECTED = {
    "SameAssertion": 22,
    "EvaluationSeparation": 12,
    "ProcessWitnessEdition": 9,
    "SuppressionEdition": 10,
}
MODULES = [
    (
        "SameAssertion",
        ROOT / "atlas/archive/013_same_assertion_benchmark/lean4/SameAssertion.lean",
        ROOT / "atlas/archive/013_same_assertion_benchmark/receipts/same_assertion_axioms.txt",
        ROOT / "atlas/archive/013_same_assertion_benchmark/code/same_assertion_check.py",
        ROOT / "atlas/archive/013_same_assertion_benchmark/receipts/same_assertion_receipt.json",
        "same_assertion",
    ),
    (
        "EvaluationSeparation",
        ROOT / "atlas/archive/014_evaluation_authority_separation/lean4/EvaluationSeparation.lean",
        ROOT / "atlas/archive/014_evaluation_authority_separation/receipts/evaluation_separation_axioms.txt",
        ROOT / "atlas/archive/014_evaluation_authority_separation/code/evaluation_separation_check.py",
        ROOT / "atlas/archive/014_evaluation_authority_separation/receipts/evaluation_separation_receipt.json",
        "evaluation",
    ),
    (
        "ProcessWitnessEdition",
        ROOT
        / "atlas/archive/009_compressed_assertions_and_epistemic_integrity/editions/0.2/lean4/ProcessWitnessEdition.lean",
        ROOT
        / "atlas/archive/009_compressed_assertions_and_epistemic_integrity/editions/0.2/receipts/process_witness_axioms.txt",
        ROOT
        / "atlas/archive/009_compressed_assertions_and_epistemic_integrity/editions/0.2/code/process_witness_check.py",
        ROOT
        / "atlas/archive/009_compressed_assertions_and_epistemic_integrity/editions/0.2/receipts/process_witness_receipt.json",
        "process_witness",
    ),
    (
        "SuppressionEdition",
        ROOT
        / "atlas/archive/011_institutions_shared_warrant_and_suppression_of_correction/editions/0.2/lean4/SuppressionEdition.lean",
        ROOT
        / "atlas/archive/011_institutions_shared_warrant_and_suppression_of_correction/editions/0.2/receipts/suppression_axioms.txt",
        ROOT
        / "atlas/archive/011_institutions_shared_warrant_and_suppression_of_correction/editions/0.2/code/suppression_check.py",
        ROOT
        / "atlas/archive/011_institutions_shared_warrant_and_suppression_of_correction/editions/0.2/receipts/suppression_receipt.json",
        "suppression",
    ),
]


def run(cmd: list[str], cwd: Path) -> str:
    completed = subprocess.run(
        cmd,
        cwd=cwd,
        capture_output=True,
        text=True,
        encoding="utf-8",
        timeout=600,
    )
    if completed.returncode:
        raise SystemExit(
            f"FAILED {' '.join(cmd)}\n{completed.stdout}{completed.stderr}"
        )
    return completed.stdout + completed.stderr


def axioms(text: str) -> dict:
    found = {}
    for name, deps in re.findall(
        r"'([\w.]+)' (?:depends on axioms: \[(.*?)\]|does not depend on any axioms)",
        text,
        flags=re.S,
    ):
        found[name] = [item.strip() for item in deps.split(",") if item.strip()]
    return found


def strip_comments(src: str) -> str:
    return re.sub(r"/-.*?-/", "", src, flags=re.S)


def load_module(path: Path, name: str):
    spec = importlib.util.spec_from_file_location(name, path)
    if spec is None or spec.loader is None:
        raise SystemExit(f"cannot load {path}")
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


def check_fixture_roles(module, script: Path, receipt: dict) -> None:
    fixtures = script.parent.parent / "fixtures"
    for role in ("positive", "negative"):
        fixture = fixtures / f"{role}.json"
        if not receipt[role]:
            raise SystemExit(f"{fixture}: no {role} cases")
        status = module.run_role(module.load(fixture))
        if status != f"{role.upper()}_HOLDS":
            raise SystemExit(f"{fixture}: expected {role.upper()}_HOLDS; got {status}")


def main() -> None:
    report: dict = {"lean": LEAN, "modules": {}, "python_rust_agree": False}
    python_receipts = {}
    with tempfile.TemporaryDirectory(prefix="observer_context_lean_") as directory:
        build = Path(directory)
        for name, source, axiom_path, _script, _receipt, _key in MODULES:
            text = run(LEAN + ["-o", str(build / f"{name}.olean"), str(source)], ROOT)
            parsed = axioms(text)
            source_text = strip_comments(source.read_text(encoding="utf-8"))
            if "sorryAx" in text or re.search(r"\b(sorry|admit|native_decide)\b", source_text):
                raise SystemExit(f"{name}: forbidden proof keyword")
            classical = [item for item, deps in parsed.items() if "Classical.choice" in deps]
            if classical:
                raise SystemExit(f"{name}: Classical.choice in {classical}")
            if len(parsed) != EXPECTED[name]:
                raise SystemExit(f"{name}: expected {EXPECTED[name]} theorems, got {len(parsed)}")
            if not axiom_path.is_file():
                raise SystemExit(f"{name}: missing axiom receipt {axiom_path}")
            if text.strip() != axiom_path.read_text(encoding="utf-8").strip():
                raise SystemExit(f"{name}: axiom receipt drifted")
            report["modules"][name] = {"theorems_reported": len(parsed), "axioms": parsed}
    for name, _source, _axioms, script, receipt_path, key in MODULES:
        module = load_module(script, f"observer_{name}")
        fresh = module.receipt()
        check_fixture_roles(module, script, fresh)
        if not receipt_path.is_file():
            raise SystemExit(f"{name}: missing python receipt {receipt_path}")
        committed = json.loads(receipt_path.read_text(encoding="utf-8"))
        if fresh != committed:
            raise SystemExit(f"{name}: python receipt drifted")
        python_receipts[key] = fresh
        report["modules"][name]["python_receipt"] = receipt_path.name
    rust_text = run(
        [
            "cargo",
            "run",
            "--locked",
            "--quiet",
            "--manifest-path",
            "code/rust/Cargo.toml",
            "--bin",
            "replay_observer_context",
        ],
        ROOT,
    )
    rust = json.loads(rust_text)
    if rust != python_receipts:
        raise SystemExit("Rust replay does not match the Python receipts")
    report["python_rust_agree"] = True
    report["toolchain"] = "leanprover/lean4:v4.35.0"
    print(json.dumps(report, indent=1, sort_keys=True))


if __name__ == "__main__":
    main()
