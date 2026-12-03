#!/usr/bin/env python3
"""Spot-check top TIER_1 external Lean 4 formalization specs against
lean4/Computation/StandardTapeClasses.lean and FromU0ToComputation.

Zero floats, zero true division, zero assert, Python 3.12 standard library only.
"""

from __future__ import annotations

import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import sys
import tempfile
from typing import Any

COMP_DIR = Path(__file__).resolve().parents[1]
REPO_ROOT = COMP_DIR.parent.parent
DEFAULT_OUTPUT_PATH = COMP_DIR.joinpath("tier1_lean_spec_spotcheck_receipt.json")
DEFAULT_MATH_LEAN_ROOT = Path(os.environ.get("OMEGA_MATH_LEAN_ROOT", r"C:\Users\a343o\source\repos\math\lean"))


def _strip_comments_and_strings(text: str) -> str:
    """Single-pass finite-state Lean lexer blanking line comments, nested block comments, and string literals."""
    out: list[str] = []
    n = len(text)
    i = 0
    block_depth = 0
    while i < n:
        ch = text[i]
        nxt = text[i + 1] if i + 1 < n else ""
        if block_depth > 0:
            if ch == "/" and nxt == "-":
                block_depth += 1
                out.append("  ")
                i += 2
            elif ch == "-" and nxt == "/":
                block_depth -= 1
                out.append("  ")
                i += 2
            else:
                out.append("\n" if ch == "\n" else " ")
                i += 1
        elif ch == '"' :
            out.append('"')
            i += 1
            while i < n:
                sc = text[i]
                if sc == "\\":
                    out.append(" " if i + 1 >= n or text[i + 1] != "\n" else "\n")
                    i += 1
                    if i < n:
                        out.append("\n" if text[i] == "\n" else " ")
                        i += 1
                elif sc == '"':
                    out.append('"')
                    i += 1
                    break
                else:
                    out.append("\n" if sc == "\n" else " ")
                    i += 1
        elif ch == "-" and nxt == "-":
            while i < n and text[i] != "\n":
                out.append(" ")
                i += 1
        elif ch == "/" and nxt == "-":
            block_depth = 1
            out.append("  ")
            i += 2
        else:
            out.append(ch)
            i += 1
    return "".join(out)


def _scan_lean_file(path: Path) -> dict[str, Any]:
    if not path.is_file():
        raise FileNotFoundError(f"Missing Lean file: {path}")
    raw_bytes = path.read_bytes()
    text = raw_bytes.decode("utf-8", errors="replace")
    code = _strip_comments_and_strings(text)
    has_import_mathlib = bool(re.search(r"^\s*import\s+Mathlib\b", code, re.M))
    sorry_count = len(re.findall(r"\bsorry\b", code))
    axiom_decl_count = len(
        re.findall(
            r"^\s*(?:(?:private|protected|local|scoped|noncomputable|partial|unsafe)\s+)*(?:axiom|opaque)\b",
            code,
            re.M,
        )
    )
    native_decide_count = len(re.findall(r"\bnative_decide\b", code))
    classical_count = len(re.findall(r"\b(?:Classical|classical)\b", code))
    noncomputable_count = len(re.findall(r"\bnoncomputable\b", code))
    auto_implicit_true = len(
        re.findall(r"set_option\s+autoImplicit\s+true\b", code)
    )
    implemented_by_count = len(
        re.findall(r"@\[[^\]]*\b(?:implemented_by|csimp|extern|init)\b", code)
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


def _scan_dir_summary(dir_path: Path, label: str = "Lean directory", files: list[Path] | None = None) -> dict[str, Any]:
    if not dir_path.is_dir():
        raise FileNotFoundError(f"Missing required {label}: {dir_path}")
    if files is None:
        files = sorted(dir_path.rglob("*.lean"))
    if not files:
        raise FileNotFoundError(f"Empty {label} (no *.lean files found): {dir_path}")
    totals: dict[str, Any] = {
        "file_count": len(files),
        "total_bytes": 0,
        "imports_mathlib_count": 0,
        "sorry_count": 0,
        "axiom_decl_count": 0,
        "native_decide_count": 0,
        "implemented_by_count": 0,
        "classical_markers": 0,
        "noncomputable_markers": 0,
        "auto_implicit_true": 0,
        "core_clean": True,
    }
    for fp in files:
        info = _scan_lean_file(fp)
        totals["total_bytes"] += info["bytes"]
        if info["imports_mathlib"]:
            totals["imports_mathlib_count"] += 1
        totals["sorry_count"] += info["sorry_count"]
        totals["axiom_decl_count"] += info["axiom_decl_count"]
        totals["native_decide_count"] += info["native_decide_count"]
        totals["implemented_by_count"] += info["implemented_by_count"]
        totals["classical_markers"] += info["classical_markers"]
        totals["noncomputable_markers"] += info["noncomputable_markers"]
        totals["auto_implicit_true"] += info["auto_implicit_true"]
        if not info["core_clean"]:
            totals["core_clean"] = False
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


def _resolve_threesum_root(threesum_root: Path | None) -> Path:
    if threesum_root is not None:
        return threesum_root
    env_ts = os.environ.get("OMEGA_THREESUM_ROOT")
    if env_ts:
        return Path(env_ts)
    local_ts = REPO_ROOT.joinpath("experiments", "anthropic_math_ideas", "3sum-apsp")
    if local_ts.is_dir():
        return local_ts
    return Path(r"c:\Users\a343o\source\repos\omega_codex\experiments\anthropic_math_ideas\3sum-apsp")


def build_receipt(
    math_lean_root: Path = DEFAULT_MATH_LEAN_ROOT,
    threesum_root: Path | None = None,
    std_path: Path | None = None,
    u0_dir: Path | None = None,
) -> dict[str, Any]:
    std_path = std_path or REPO_ROOT.joinpath("fm", "lean", "Math", "Computation", "StandardTapeClasses.lean")
    u0_dir = u0_dir or COMP_DIR.joinpath("lean4", "FromU0ToComputation")
    u0_project_dir = u0_dir.parent
    ts_root = _resolve_threesum_root(threesum_root)
    if not std_path.is_file():
        raise FileNotFoundError(f"Missing baseline file: {std_path}")
    if not math_lean_root.is_dir():
        raise FileNotFoundError(f"Missing external math lean root: {math_lean_root}")
    if not ts_root.is_dir():
        raise FileNotFoundError(f"Missing 3sum-apsp root: {ts_root}")

    baseline_standard_tape = _scan_lean_file(std_path)
    baseline_u0_summary = _scan_dir_summary(u0_dir, label="FromU0ToComputation submodules dir")
    baseline_u0_project_summary = _scan_dir_summary(
        u0_project_dir, label="FromU0ToComputation project dir",
        files=[u0_project_dir / "FromU0ToComputation.lean", *sorted(u0_dir.rglob("*.lean"))],
    )

    spec_defs = [
        {
            "id": "243_ChoicelessPolynomialTime",
            "challenge_file": math_lean_root.joinpath(
                "ComparatorChallenges", "ChoicelessPolynomialTime.lean"
            ),
            "comparator_json": math_lean_root.joinpath(
                "ComparatorChallenges", "ChoicelessPolynomialTime.json"
            ),
            "solution_dir": math_lean_root.joinpath("OAI", "ModelTheory", "Choiceless"),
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
            "challenge_file": math_lean_root.joinpath(
                "ComparatorChallenges", "WitnessedChoice.lean"
            ),
            "comparator_json": math_lean_root.joinpath(
                "ComparatorChallenges", "WitnessedChoice.json"
            ),
            "solution_dir": math_lean_root.joinpath("OAI", "Computability", "WitnessedChoice"),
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
            "challenge_file": math_lean_root.joinpath(
                "ComparatorChallenges", "LogspaceEquality.lean"
            ),
            "comparator_json": math_lean_root.joinpath(
                "ComparatorChallenges", "LogspaceEquality.json"
            ),
            "solution_dir": math_lean_root.joinpath("OAI", "Computability", "Logspace"),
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
            "challenge_file": math_lean_root.joinpath(
                "ComparatorChallenges", "LinearProgramming.lean"
            ),
            "comparator_json": math_lean_root.joinpath(
                "ComparatorChallenges", "LinearProgramming.json"
            ),
            "solution_dir": math_lean_root.joinpath("OAI", "Optimization", "LinearProgramming"),
            "machine_model": "Two-bank rational RAM (data : Nat -> Q, index : Nat -> Nat) with polynomial dimension step count and ratBits scalar bound",
            "baseline_delta": (
                "Challenge file uses 0 classical/noncomputable markers itself (imports Mathlib Matrix/Rat); "
                "bridges StandardTapeClasses unary/binary words to rational matrix arithmetic (DER-12910 PhiOneDichotomyFixtures) "
                "and explicit sparse Farkas certificates."
            ),
            "target_tracks": ["DER-12910 (PhiOneDichotomyFixtures / OWE-58)", "StandardTapeClasses", "Rust num-rational certifiers"],
            "intake_track": "Track A (port two-bank RAM/ratBits/Farkas spec without Mathlib Matrix); Track B (1526-file solution quarantine until reviewed)",
        },
        {
            "id": "279_ExactQuantumFactoring",
            "challenge_file": math_lean_root.joinpath(
                "ComparatorChallenges", "ExactQuantumFactoring.lean"
            ),
            "comparator_json": math_lean_root.joinpath(
                "ComparatorChallenges", "ExactQuantumFactoring.json"
            ),
            "solution_dir": math_lean_root.joinpath("OAI", "Computability", "QuantumFactoring"),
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
            "challenge_file": ts_root.joinpath("EndStatement.lean"),
            "comparator_json": ts_root.joinpath("comparator-endstatement.json"),
            "solution_dir": ts_root.joinpath("ThreeSumApsp"),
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
        sol_scan = _scan_dir_summary(sd["solution_dir"], label=f"{sd['id']} solution_dir")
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

    all_clean_baselines = (
        baseline_standard_tape["core_clean"]
        and baseline_u0_summary["core_clean"]
        and baseline_u0_project_summary["core_clean"]
    )
    if not all_clean_baselines:
        raise RuntimeError("Omega Codex core baselines failed core_clean invariant")

    return {
        "schema": "tier1_lean_spec_spotcheck_receipt_v1",
        "authority_effect": "None",
        "baseline_standard_tape_classes": baseline_standard_tape,
        "baseline_from_u0_to_computation": baseline_u0_summary,
        "baseline_from_u0_to_computation_project": baseline_u0_project_summary,
        "spotchecked_specs_count": len(entries),
        "spotchecked_specs": entries,
        "status": "PASS",
    }


def _run_selftest() -> None:
    # 1. String containing "/-" must not hide active sorry; nested comments must strip; private axiom must fail.
    tricky = 'def marker : String := "/-" theorem fabricated : False := by sorry -- -/\n'
    with tempfile.TemporaryDirectory() as td:
        tp = Path(td)
        f1 = tp / "Tricky.lean"
        f1.write_text(tricky, encoding="utf-8")
        s1 = _scan_lean_file(f1)
        if s1["sorry_count"] != 1 or s1["core_clean"]:
            raise RuntimeError(f"Selftest failed on string-embedded comment trap: {s1}")

        f_priv = tp / "PrivAxiom.lean"
        f_priv.write_text("private axiom hidden : False\n", encoding="utf-8")
        s_priv = _scan_lean_file(f_priv)
        if s_priv["axiom_decl_count"] != 1 or s_priv["core_clean"]:
            raise RuntimeError(f"Selftest failed on private axiom trap: {s_priv}")

        f_nested = tp / "Nested.lean"
        f_nested.write_text("/- outer /- inner -/ sorry still comment -/\ntheorem ok : True := True.intro\n", encoding="utf-8")
        s_nested = _scan_lean_file(f_nested)
        if s_nested["sorry_count"] != 0 or not s_nested["core_clean"]:
            raise RuntimeError(f"Selftest failed on nested block comment: {s_nested}")

        # 2. Aggregate core_clean gate must catch all 4 U0 bypass fixtures
        for tag, snippet in (
            ("import_mathlib", "import Mathlib\ntheorem x : True := True.intro\n"),
            ("native_decide", "theorem x : True := by native_decide\n"),
            ("auto_implicit", "set_option autoImplicit true\ntheorem x : True := True.intro\n"),
            ("implemented_by", "@[implemented_by foo] def bar : Nat := 0\n"),
        ):
            sub = tp / tag
            sub.mkdir()
            (sub / "Bad.lean").write_text(snippet, encoding="utf-8")
            agg = _scan_dir_summary(sub, label=tag)
            if agg["core_clean"]:
                raise RuntimeError(f"Selftest failed: aggregate core_clean passed on {tag}: {agg}")

        # 3. Missing directory must raise FileNotFoundError
        missing_caught = False
        try:
            _scan_dir_summary(tp / "nonexistent", label="missing")
        except FileNotFoundError:
            missing_caught = True
        if not missing_caught:
            raise RuntimeError("Selftest failed: missing directory did not raise FileNotFoundError")


def _verify_double_run(
    math_lean_root: Path = DEFAULT_MATH_LEAN_ROOT,
    threesum_root: Path | None = None,
    std_path: Path | None = None,
    u0_dir: Path | None = None,
) -> tuple[dict[str, Any], str, int]:
    r1 = build_receipt(math_lean_root=math_lean_root, threesum_root=threesum_root, std_path=std_path, u0_dir=u0_dir)
    s1 = json.dumps(r1, indent=2, sort_keys=True) + "\n"
    r2 = build_receipt(math_lean_root=math_lean_root, threesum_root=threesum_root, std_path=std_path, u0_dir=u0_dir)
    s2 = json.dumps(r2, indent=2, sort_keys=True) + "\n"
    if s1 != s2:
        raise RuntimeError("Double-run determinism check failed")
    digest = hashlib.sha256(s1.encode("utf-8")).hexdigest()
    return r1, digest, len(s1.encode("utf-8"))


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--stdout", action="store_true", help="Emit JSON to stdout.")
    parser.add_argument("--check", action="store_true", help="Run checks without writing output.")
    parser.add_argument("--selftest", action="store_true", help="Run lexer and aggregate gate mutation traps.")
    parser.add_argument("--math-lean-root", type=Path, default=DEFAULT_MATH_LEAN_ROOT)
    parser.add_argument("--threesum-root", type=Path, default=None)
    parser.add_argument("--standard-tape", type=Path, default=None)
    parser.add_argument("--u0-dir", type=Path, default=None)
    args = parser.parse_args(argv)

    if args.selftest:
        _run_selftest()
        if not args.check and not args.stdout:
            sys.stdout.buffer.write(b"PASS tier1_lean_spec_spotcheck selftest\n")
            return 0
    receipt, digest, nbytes = _verify_double_run(
        math_lean_root=args.math_lean_root,
        threesum_root=args.threesum_root,
        std_path=args.standard_tape,
        u0_dir=args.u0_dir,
    )
    text = json.dumps(receipt, indent=2, sort_keys=True) + "\n"
    if args.stdout:
        sys.stdout.buffer.write(text.encode("utf-8"))
        return 0
    if args.check:
        if DEFAULT_OUTPUT_PATH.read_bytes() != text.encode("utf-8"):
            raise RuntimeError(f"Receipt byte mismatch at {DEFAULT_OUTPUT_PATH}")
    else:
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

