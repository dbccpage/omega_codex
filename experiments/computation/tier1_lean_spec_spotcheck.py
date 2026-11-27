#!/usr/bin/env python3
"""Spot-check top TIER_1 external Lean 4 formalization specs against
lean4/Computation/StandardTapeClasses.lean and FromU0ToComputation.

Zero floats, zero true division, zero assert, Python 3.12 standard library only.
"""

from __future__ import annotations

import argparse
import hashlib
import json
from pathlib import Path
import re
import sys
from typing import Any

COMP_DIR = Path(__file__).resolve().parent
REPO_ROOT = COMP_DIR.parent.parent
DEFAULT_OUTPUT_PATH = COMP_DIR.joinpath("tier1_lean_spec_spotcheck_receipt.json")
MATH_LEAN_ROOT = Path(r"C:\Users\a343o\source\repos\math\lean")


def _strip_comments_and_strings(text: str) -> str:
    text = re.sub(r"/-.*?-/", " ", text, flags=re.S)
    text = re.sub(r"--[^\n]*", " ", text)
    text = re.sub(r'"(?:\\.|[^"\\])*"', '""', text)
    return text


def _scan_lean_file(path: Path) -> dict[str, Any]:
    raw_bytes = path.read_bytes()
    text = raw_bytes.decode("utf-8", errors="replace")
    code = _strip_comments_and_strings(text)
    has_import_mathlib = bool(re.search(r"^\s*import\s+Mathlib\b", code, re.M))
    sorry_count = len(re.findall(r"\bsorry\b", code))
    axiom_decl_count = len(re.findall(r"^\s*(?:axiom|opaque)\s+", code, re.M))
    native_decide_count = len(re.findall(r"\bnative_decide\b", code))
    classical_count = len(re.findall(r"\b(?:Classical|classical)\b", code))
    noncomputable_count = len(re.findall(r"\bnoncomputable\b", code))
    auto_implicit_true = len(
        re.findall(r"set_option\s+autoImplicit\s+true\b", code)
    )
    implemented_by_count = len(
        re.findall(r"@\[[^\]]*\b(?:implemented_by|csimp|extern)\b", code)
    )
    return {
        "bytes": len(raw_bytes),
        "sha256": hashlib.sha256(raw_bytes).hexdigest(),
        "imports_mathlib": has_import_mathlib,
        "sorry_count": sorry_count,
        "axiom_decl_count": axiom_decl_count,
        "native_decide_count": native_decide_count,
        "implemented_by_count": implemented_by_count,
        "classical_markers": classical_count,
        "noncomputable_markers": noncomputable_count,
        "auto_implicit_true": auto_implicit_true,
        "core_clean": (
            not has_import_mathlib
            and sorry_count == 0
            and axiom_decl_count == 0
            and native_decide_count == 0
            and implemented_by_count == 0
            and classical_count == 0
            and noncomputable_count == 0
            and auto_implicit_true == 0
        ),
    }


def _scan_dir_summary(dir_path: Path) -> dict[str, Any]:
    files = sorted(dir_path.rglob("*.lean"))
    totals = {
        "file_count": len(files),
        "total_bytes": 0,
        "sorry_count": 0,
        "axiom_decl_count": 0,
        "native_decide_count": 0,
        "implemented_by_count": 0,
        "classical_markers": 0,
        "noncomputable_markers": 0,
        "auto_implicit_true": 0,
    }
    for fp in files:
        info = _scan_lean_file(fp)
        totals["total_bytes"] += info["bytes"]
        totals["sorry_count"] += info["sorry_count"]
        totals["axiom_decl_count"] += info["axiom_decl_count"]
        totals["native_decide_count"] += info["native_decide_count"]
        totals["implemented_by_count"] += info["implemented_by_count"]
        totals["classical_markers"] += info["classical_markers"]
        totals["noncomputable_markers"] += info["noncomputable_markers"]
        totals["auto_implicit_true"] += info["auto_implicit_true"]
    return totals


def _load_comparator(cfg_path: Path) -> dict[str, Any]:
    raw = json.loads(cfg_path.read_text(encoding="utf-8"))
    axioms = list(raw.get("permitted_axioms", []))
    return {
        "challenge_module": raw["challenge_module"],
        "solution_module": raw["solution_module"],
        "theorem_count": len(raw.get("theorem_names", [])),
        "enable_nanoda": bool(raw.get("enable_nanoda", False)),
        "permits_classical_choice": "Classical.choice" in axioms,
        "permitted_axioms": axioms,
    }


def build_receipt() -> dict[str, Any]:
    std_path = REPO_ROOT.joinpath("lean4", "Computation", "StandardTapeClasses.lean")
    u0_dir = COMP_DIR.joinpath("from_u0_to_computation", "lean4", "FromU0ToComputation")
    if not std_path.is_file():
        raise FileNotFoundError(f"Missing baseline file: {std_path}")
    if not MATH_LEAN_ROOT.is_dir():
        raise FileNotFoundError(f"Missing external math lean root: {MATH_LEAN_ROOT}")

    baseline_standard_tape = _scan_lean_file(std_path)
    baseline_u0_summary = _scan_dir_summary(u0_dir)

    spec_defs = [
        {
            "id": "243_ChoicelessPolynomialTime",
            "challenge_file": MATH_LEAN_ROOT.joinpath(
                "ComparatorChallenges", "ChoicelessPolynomialTime.lean"
            ),
            "comparator_json": MATH_LEAN_ROOT.joinpath(
                "ComparatorChallenges", "ChoicelessPolynomialTime.json"
            ),
            "solution_dir": MATH_LEAN_ROOT.joinpath("OAI", "ModelTheory", "Choiceless"),
            "machine_model": "Turing.TM2ComputableInPolyTime over OrderedInput (Letter := Option (ZMod 3)) vs FullCPT HF quotient",
            "baseline_delta": (
                "Uses Mathlib Quot.mk + Classical.decEq on HF A and TM2ComputableInPolyTime, "
                "whereas StandardTapeClasses uses choice-free binary Program n <-> InP model and "
                "Track 2/4 uses finite swap-equivariant ports without HF sets."
            ),
            "target_tracks": ["Track 2 (T2.1)", "Track 4 (T4.1)", "StandardTapeClasses (DER-16233)"],
            "intake_track": "Track A (finite witnessed-choice separation semantics); Track B (Mathlib HF/TM2)",
        },
        {
            "id": "243_WitnessedChoice",
            "challenge_file": MATH_LEAN_ROOT.joinpath(
                "ComparatorChallenges", "WitnessedChoice.lean"
            ),
            "comparator_json": MATH_LEAN_ROOT.joinpath(
                "ComparatorChallenges", "WitnessedChoice.json"
            ),
            "solution_dir": MATH_LEAN_ROOT.joinpath("OAI", "Computability", "WitnessedChoice"),
            "machine_model": "CPT + 1 witnessed symmetric choice operator (WitnessesHistory on Equiv.Perm A with Polynomial R resource)",
            "baseline_delta": (
                "WitnessesHistory formalizes orbit-transitive witnessed choice D with automorphism witness M "
                "using Mathlib Equiv.Perm, HFQuotient, and Polynomial R, directly paralleling "
                "RelativeReferenceComputation (relNand with local r) and Track 4 EquivariantSections."
            ),
            "target_tracks": ["Track 2 (T2.1 RelativeReferenceComputation)", "Track 4 (T4.1 EquivariantSections)"],
            "intake_track": "Track A (adapt finite orbit-witness pattern to zero-Mathlib Fin/U0 carriers); Track B (HFquot)",
        },
        {
            "id": "103_LogspaceEquality",
            "challenge_file": MATH_LEAN_ROOT.joinpath(
                "ComparatorChallenges", "LogspaceEquality.lean"
            ),
            "comparator_json": MATH_LEAN_ROOT.joinpath(
                "ComparatorChallenges", "LogspaceEquality.json"
            ),
            "solution_dir": MATH_LEAN_ROOT.joinpath("OAI", "Computability", "Logspace"),
            "machine_model": "Multi-head read-only input + w read-write work tapes (Machine q w h) with spaceThrough <= c * clog 2 (n+2) and CoinTape",
            "baseline_delta": (
                "Challenge file imports Mathlib only lightly and uses 0 classical markers itself "
                "(solution dir has 38 autoImplicit=true files and Classical); StandardTapeClasses uses a single "
                "read-write tape and cannot express sublinear O(log n) workspace without adding a read-only input head."
            ),
            "target_tracks": ["Domain 3 MISSING L/RL/BPL", "StandardTapeClasses (DER-16233)", "Track 5 (ExternalHosts)"],
            "intake_track": "Track A (port Machine q w h spec with integer 2*count >= 2^t probabilities to zero-Mathlib); Track B (Umbra proof, quarantine until reviewed)",
        },
        {
            "id": "380_LinearProgramming",
            "challenge_file": MATH_LEAN_ROOT.joinpath(
                "ComparatorChallenges", "LinearProgramming.lean"
            ),
            "comparator_json": MATH_LEAN_ROOT.joinpath(
                "ComparatorChallenges", "LinearProgramming.json"
            ),
            "solution_dir": MATH_LEAN_ROOT.joinpath("OAI", "Optimization", "LinearProgramming"),
            "machine_model": "Two-bank rational RAM (data : Nat -> Q, index : Nat -> Nat) with polynomial dimension step count and ratBits scalar bound",
            "baseline_delta": (
                "Challenge file uses 0 classical/noncomputable markers itself (imports Mathlib Matrix/Rat); "
                "bridges StandardTapeClasses unary/binary words to rational matrix arithmetic (DER-12910 PhiOneDichotomyFixtures) "
                "and explicit sparse Farkas certificates."
            ),
            "target_tracks": ["DER-12910 (PhiOneDichotomyFixtures / OWE-58)", "StandardTapeClasses", "Rust num-rational certifiers"],
            "intake_track": "Track A (port two-bank RAM/ratBits/Farkas spec without Mathlib Matrix); Track B (1527-file proof quarantine until reviewed)",
        },
        {
            "id": "279_ExactQuantumFactoring",
            "challenge_file": MATH_LEAN_ROOT.joinpath(
                "ComparatorChallenges", "ExactQuantumFactoring.lean"
            ),
            "comparator_json": MATH_LEAN_ROOT.joinpath(
                "ComparatorChallenges", "ExactQuantumFactoring.json"
            ),
            "solution_dir": MATH_LEAN_ROOT.joinpath("OAI", "Computability", "QuantumFactoring"),
            "machine_model": "Fixed 20-gate finite basis (not/cnot/toffoli/hadamard/phase +/- ctrl/inv) over Complex, TM2 uniform length-only generator, Born prob = 1",
            "baseline_delta": (
                "Challenge uses noncomputable Real.sqrt 2 in Complex and TM2ComputableInPolyTime; "
                "FromU0ToComputation.QuantumCircuitBridge and CyclotomicQFT already mechanize choice-free dyadic-scaled "
                "Z[i] / Z[zeta_8] / Z[zeta_{2^n}] gates and general-n QFT without Complex/Real.sqrt."
            ),
            "target_tracks": ["CyclotomicQFT", "QuantumCircuitBridge", "OWE-60 (BQP uniform families)", "StandardTapeClasses"],
            "intake_track": "Track A (adopt 20-gate syntax, Injectivity check, Circuit.encode, CorrectEncoding onto CyclotomicQFT + StandardP); Track B (Complex tree proof)",
        },
        {
            "id": "3sum_apsp_EndStatement",
            "challenge_file": (
                REPO_ROOT.joinpath("experiments", "anthropic_math_ideas", "3sum-apsp", "EndStatement.lean")
                if REPO_ROOT.joinpath("experiments", "anthropic_math_ideas", "3sum-apsp", "EndStatement.lean").is_file()
                else Path(r"c:\Users\a343o\source\repos\omega_codex\experiments\anthropic_math_ideas\3sum-apsp\EndStatement.lean")
            ),
            "comparator_json": (
                REPO_ROOT.joinpath("experiments", "anthropic_math_ideas", "3sum-apsp", "comparator-endstatement.json")
                if REPO_ROOT.joinpath("experiments", "anthropic_math_ideas", "3sum-apsp", "comparator-endstatement.json").is_file()
                else Path(r"c:\Users\a343o\source\repos\omega_codex\experiments\anthropic_math_ideas\3sum-apsp\comparator-endstatement.json")
            ),
            "solution_dir": (
                REPO_ROOT.joinpath("experiments", "anthropic_math_ideas", "3sum-apsp", "ThreeSumApsp")
                if REPO_ROOT.joinpath("experiments", "anthropic_math_ideas", "3sum-apsp", "ThreeSumApsp").is_dir()
                else Path(r"c:\Users\a343o\source\repos\omega_codex\experiments\anthropic_math_ideas\3sum-apsp\ThreeSumApsp")
            ),
            "machine_model": "Zero-Mathlib 9-instruction BitVec W word RAM (W >= b*(log2 n + 1)), integer BigO via T^den <= K n^num, plus ModelChecks footprint lower bounds",
            "baseline_delta": (
                "EndStatement.lean imports nothing, has 0 Classical/noncomputable markers, and sets enable_nanoda: true "
                "in comparator-endstatement.json. Agreement.lean shows equivalence to Mathlib BigO; ModelChecks enforces "
                "model non-vacuity via unread-cell footprint lower bounds (not_endStatement_solvedInTime_threeSum)."
            ),
            "target_tracks": ["StandardTapeClasses (DER-16233)", "IrreducibilityAndHierarchy (CModel)", "Track 3 (T3.1 charge)", "Track 5 (T5.2)"],
            "intake_track": "Immediate Track A gold standard (EndStatement BitVec RAM + ModelChecks footprint non-vacuity template)",
        },
    ]

    entries = []
    for sd in spec_defs:
        ch_scan = _scan_lean_file(sd["challenge_file"])
        cmp_meta = _load_comparator(sd["comparator_json"])
        sol_scan = _scan_dir_summary(sd["solution_dir"])
        entries.append(
            {
                "id": sd["id"],
                "challenge_path": str(sd["challenge_file"]),
                "challenge_scan": ch_scan,
                "comparator": cmp_meta,
                "solution_dir_scan": sol_scan,
                "machine_model": sd["machine_model"],
                "baseline_delta": sd["baseline_delta"],
                "target_tracks": sd["target_tracks"],
                "intake_track": sd["intake_track"],
            }
        )

    all_clean_baselines = baseline_standard_tape["core_clean"] and (
        baseline_u0_summary["sorry_count"] == 0
        and baseline_u0_summary["axiom_decl_count"] == 0
        and baseline_u0_summary["classical_markers"] == 0
        and baseline_u0_summary["noncomputable_markers"] == 0
    )
    if not all_clean_baselines:
        raise RuntimeError("Omega Codex core baselines failed core_clean invariant")

    return {
        "schema": "tier1_lean_spec_spotcheck_receipt_v1",
        "authority_effect": "None",
        "baseline_standard_tape_classes": baseline_standard_tape,
        "baseline_from_u0_to_computation": baseline_u0_summary,
        "spotchecked_specs_count": len(entries),
        "spotchecked_specs": entries,
        "status": "PASS",
    }


def _verify_double_run() -> tuple[dict[str, Any], str, int]:
    r1 = build_receipt()
    s1 = json.dumps(r1, indent=2, sort_keys=True) + "\n"
    r2 = build_receipt()
    s2 = json.dumps(r2, indent=2, sort_keys=True) + "\n"
    if s1 != s2:
        raise RuntimeError("Double-run determinism check failed")
    digest = hashlib.sha256(s1.encode("utf-8")).hexdigest()
    return r1, digest, len(s1.encode("utf-8"))


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--stdout", action="store_true", help="Emit JSON to stdout.")
    parser.add_argument("--check", action="store_true", help="Run checks without writing output.")
    args = parser.parse_args(argv)

    receipt, digest, nbytes = _verify_double_run()
    text = json.dumps(receipt, indent=2, sort_keys=True) + "\n"
    if args.stdout:
        sys.stdout.buffer.write(text.encode("utf-8"))
        return 0
    if not args.check:
        DEFAULT_OUTPUT_PATH.parent.mkdir(parents=True, exist_ok=True)
        DEFAULT_OUTPUT_PATH.write_bytes(text.encode("utf-8"))
    summary = (
        f"PASS tier1_lean_spec_spotcheck specs={receipt['spotchecked_specs_count']} "
        f"sha256={digest[:16]} bytes={nbytes}\n"
    )
    sys.stdout.buffer.write(summary.encode("utf-8"))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())

