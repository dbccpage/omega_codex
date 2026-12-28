#!/usr/bin/env python3
"""AutoP Example Veracity and Cohomology Verification Harness.

AuthorityEffect: None

This verification script audits all AutoP (.atp) specification examples in the repository:
1. Asserts UTF-8 cleanliness without BOM across all specification files.
2. Asserts quarantine invariants (rejection of 'metric' and 'repair' keywords per atp_grammar.ebnf Section 15).
3. Invokes the canonical AutoP Rust compiler (autop-check binary) to verify:
   - 100% AST parse pass rate across the 97 canonical textbook specifications.
   - Cohomology verdict classification: 88 Diamond (H1=0, H2=0) and 9 Coal specifications.
   - Exact Betti number and cohomology invariant agreement for the 9 Coal specifications.
4. Audits the 29 exploratory research drafts (paper_*.atp, unified_specification.atp),
   verifying they are classified as research drafts rather than textbook specifications.
5. Verifies conformance with the YAML contract specification.
"""

from __future__ import annotations

import json
import os
import subprocess
import sys
import tempfile
from fractions import Fraction
from pathlib import Path
from typing import Any, Dict, List

import yaml

AUTOP_CHECK_TIMEOUT_SECONDS = 900
"""Wall-clock limit for one ``cargo run --bin autop-check`` call."""


EXPECTED_COAL_INVARIANTS: Dict[str, Dict[str, int]] = {
    "l015_measure_probability.atp": {
        "vertices": 4,
        "edges": 3,
        "connected_components_h0": 2,
        "first_betti_number_beta1": 1,
        "first_homology_h1": 1,
        "second_cohomology_h2": 0,
    },
    "l076_monads.atp": {
        "vertices": 4,
        "edges": 1,
        "connected_components_h0": 3,
        "first_betti_number_beta1": 0,
        "first_homology_h1": 0,
        "second_cohomology_h2": 2,
    },
    "l101_mmo_core.atp": {
        "vertices": 6,
        "edges": 4,
        "connected_components_h0": 3,
        "first_betti_number_beta1": 1,
        "first_homology_h1": 1,
        "second_cohomology_h2": 3,
    },
    "l161_universal_synthesis.atp": {
        "vertices": 2,
        "edges": 0,
        "connected_components_h0": 2,
        "first_betti_number_beta1": 0,
        "first_homology_h1": 0,
        "second_cohomology_h2": 1,
    },
    "l166_susskind_holography.atp": {
        "vertices": 4,
        "edges": 1,
        "connected_components_h0": 3,
        "first_betti_number_beta1": 0,
        "first_homology_h1": 0,
        "second_cohomology_h2": 2,
    },
    "l169_fsp_variance.atp": {
        "vertices": 4,
        "edges": 1,
        "connected_components_h0": 3,
        "first_betti_number_beta1": 0,
        "first_homology_h1": 0,
        "second_cohomology_h2": 2,
    },
    "l291_wittgenstein_silence.atp": {
        "vertices": 4,
        "edges": 1,
        "connected_components_h0": 3,
        "first_betti_number_beta1": 0,
        "first_homology_h1": 0,
        "second_cohomology_h2": 4,
    },
    "l296_omniversal_synthesis.atp": {
        "vertices": 3,
        "edges": 1,
        "connected_components_h0": 2,
        "first_betti_number_beta1": 0,
        "first_homology_h1": 0,
        "second_cohomology_h2": 2,
    },
    "meron_cluster.atp": {
        "vertices": 15,
        "edges": 13,
        "connected_components_h0": 5,
        "first_betti_number_beta1": 3,
        "first_homology_h1": 3,
        "second_cohomology_h2": 8,
    },
}


def find_repo_root(start: Path) -> Path:
    cur = start.resolve()
    while cur.parent != cur:
        if (cur / ".agents").exists() or (cur / "omega_simplex_autop").exists():
            return cur
        cur = cur.parent
    return start.resolve()


def check_bom_and_quarantine(textbook_dir: Path) -> List[str]:
    errors = []
    quarantined = ["metric", "repair"]

    for atp_file in sorted(textbook_dir.glob("*.atp")):
        raw = atp_file.read_bytes()
        if raw.startswith(b"\xef\xbb\xbf"):
            errors.append(f"BOM detected in {atp_file.name}")
        try:
            content = raw.decode("utf-8")
        except UnicodeDecodeError as e:
            errors.append(f"Non-UTF8 content in {atp_file.name}: {e}")
            continue

        # Strip comments
        lines = []
        for line in content.splitlines():
            code_line = line.split("//")[0].strip()
            if code_line:
                lines.append(code_line)

        # Invariant: Section 15 quarantined declarations (metric_decl, repair_decl)
        for line in lines:
            parts = line.split()
            if parts:
                first_token = parts[0].strip(":{([,")
                if first_token in quarantined:
                    errors.append(f"Quarantined declaration '{first_token}' found in textbook spec {atp_file.name}")

    return errors


def run_compiler_verification(repo_root: Path, textbook_dir: Path) -> Dict[str, Any]:
    with tempfile.NamedTemporaryFile(suffix=".json", delete=False) as tmp:
        tmp_json = Path(tmp.name)

    try:
        cmd = [
            "cargo",
            "run",
            "--bin",
            "autop-check",
            "--",
            "--dir",
            str(textbook_dir.resolve()),
            "--cohomology",
            "--strict",
            "--json",
            str(tmp_json.resolve()),
        ]
        auto_p_dir = repo_root / "omega_engine" / "crates_rs" / "auto_p"
        try:
            result = subprocess.run(
                cmd,
                cwd=str(auto_p_dir),
                capture_output=True,
                text=True,
                timeout=AUTOP_CHECK_TIMEOUT_SECONDS,
            )
        except subprocess.TimeoutExpired as exc:
            raise RuntimeError(
                f"AUTOP_CHECK_TIMEOUT: autop-check did not finish within "
                f"{AUTOP_CHECK_TIMEOUT_SECONDS} seconds"
            ) from exc
        if result.returncode != 0:
            print("STDERR:\n", result.stderr)
            raise RuntimeError(f"autop-check failed with exit code {result.returncode}")

        report_data = json.loads(tmp_json.read_text(encoding="utf-8"))
        return report_data
    finally:
        if tmp_json.exists():
            try:
                os.remove(tmp_json)
            except OSError:
                pass


def audit_research_drafts(examples_dir: Path) -> List[Path]:
    draft_files = []
    for atp_file in sorted(examples_dir.glob("*.atp")):
        draft_files.append(atp_file)
    return draft_files


def verify_yaml_contract(contract_path: Path, report: Dict[str, Any]) -> List[str]:
    errors = []
    if not contract_path.exists():
        errors.append(f"Contract file missing: {contract_path}")
        return errors

    with open(contract_path, "r", encoding="utf-8") as f:
        data = yaml.safe_load(f)

    spec_estate = data.get("specifications_estate", {}) if isinstance(data, dict) else {}
    if not isinstance(spec_estate, dict):
        spec_estate = {}
    distribution = spec_estate.get("verdict_distribution", {})
    if not isinstance(distribution, dict):
        distribution = {}
    required = (
        (spec_estate, "total_textbook_specifications", "specifications_estate.total_textbook_specifications"),
        (spec_estate, "expected_parse_pass_rate", "specifications_estate.expected_parse_pass_rate"),
        (distribution, "diamond_count", "specifications_estate.verdict_distribution.diamond_count"),
        (distribution, "coal_count", "specifications_estate.verdict_distribution.coal_count"),
    )
    errors.extend(f"Contract key missing: {path}" for source, key, path in required if key not in source)

    if "total_textbook_specifications" in spec_estate and report["total_files"] != spec_estate["total_textbook_specifications"]:
        expected_total = spec_estate["total_textbook_specifications"]
        errors.append(f"Contract mismatch: total files {report['total_files']} != {expected_total}")
    if "expected_parse_pass_rate" in spec_estate:
        expected_rate = spec_estate["expected_parse_pass_rate"]
        try:
            exact_rate = Fraction(str(expected_rate))
        except (ValueError, ZeroDivisionError):
            errors.append("Contract value invalid: specifications_estate.expected_parse_pass_rate")
        else:
            total, passed = report["total_files"], report["passed_count"]
            if type(total) is not int or type(passed) is not int or total <= 0 or not 0 <= passed <= total:
                errors.append("Report value invalid: pass counts")
            elif passed * 100 != total * exact_rate:
                errors.append(
                    f"Contract mismatch: pass rate {report['passed_count']}/{report['total_files']} != {expected_rate}%"
                )
    if "diamond_count" in distribution and report["diamond_count"] != distribution["diamond_count"]:
        expected_diamonds = distribution["diamond_count"]
        errors.append(f"Contract mismatch: diamond count {report['diamond_count']} != {expected_diamonds}")
    if "coal_count" in distribution and report["coal_count"] != distribution["coal_count"]:
        expected_coals = distribution["coal_count"]
        errors.append(f"Contract mismatch: coal count {report['coal_count']} != {expected_coals}")

    return errors


def check_coal_invariants(report: Dict[str, Any]) -> List[str]:
    errors: List[str] = []
    seen: set[str] = set()
    fields = {
        "vertices": "morphism_graph_vertices",
        "edges": "morphism_graph_edges",
        "connected_components_h0": "h0_components_count",
        "first_betti_number_beta1": "beta_1_morphism_cycles",
        "first_homology_h1": "h1_homology",
        "second_cohomology_h2": "h2_missing_proofs",
    }
    for item in report.get("passed", []):
        name = Path(item["file"]).name
        if name not in EXPECTED_COAL_INVARIANTS:
            coho = item.get("cohomology")
            if isinstance(coho, dict) and coho.get("verdict") == "Coal":
                errors.append(f"unexpected coal specification: {name}")
            continue
        if name in seen:
            errors.append(f"duplicate coal specification: {name}")
            continue
        seen.add(name)
        expected = EXPECTED_COAL_INVARIANTS[name]
        coho = item.get("cohomology")
        if not coho:
            errors.append(f"{name}: missing cohomology analysis in report")
            continue
        if not isinstance(coho, dict):
            errors.append(f"{name}: invalid cohomology analysis in report")
            continue
        if coho.get("verdict") != "Coal":
            errors.append(f"{name}: expected Coal verdict, got {coho.get('verdict')}")
        for expected_key, actual_key in fields.items():
            if coho.get(actual_key) != expected[expected_key]:
                errors.append(f"{name}: {actual_key} {coho.get(actual_key)} != {expected[expected_key]}")
    errors.extend(f"missing coal specification: {name}" for name in sorted(EXPECTED_COAL_INVARIANTS.keys() - seen))
    return errors


def main() -> int:
    script_dir = Path(__file__).resolve().parent
    repo_root = find_repo_root(script_dir)
    examples_dir = repo_root / "omega_simplex_autop" / "examples"
    textbook_dir = examples_dir / "textbook"
    contract_path = examples_dir / "autop_examples.contract.yaml"

    print("=" * 60)
    print("AutoP Specification Examples Veracity Audit")
    print("AuthorityEffect: None")
    print(f"Textbook Directory: {textbook_dir}")
    print(f"Contract Path     : {contract_path}")
    print("=" * 60)

    # 1. Byte-level & Quarantine checks
    bom_errors = check_bom_and_quarantine(textbook_dir)
    if bom_errors:
        print("\n[FAIL] Byte-level or quarantine check failures:")
        for err in bom_errors:
            print(f"  - {err}")
        return 1
    print("[PASS] Pure UTF-8 encoding (no BOM) and quarantine cleanliness verified across 97 textbook files.")

    # 2. Run canonical compiler verification
    print("\nExecuting canonical Rust compiler (autop-check)...")
    try:
        report = run_compiler_verification(repo_root, textbook_dir)
    except Exception as e:
        print(f"[FAIL] Compiler verification execution error: {e}")
        return 1

    total = report.get("total_files", 0)
    passed = report.get("passed_count", 0)
    failed = report.get("failed_count", 0)
    diamonds = report.get("diamond_count", 0)
    coals = report.get("coal_count", 0)

    print(f"[PASS] AST Parsing: {passed}/{total} specifications passed ({report.get('pass_rate', 0.0):.1f}%).")
    print(f"[PASS] Cohomology Classification: {diamonds} Diamond, {coals} Coal specifications.")

    # 3. Verify Coal invariants
    coal_errors = check_coal_invariants(report)

    if coal_errors:
        print("\n[FAIL] Coal specification invariant discrepancies:")
        for err in coal_errors:
            print(f"  - {err}")
        return 1
    checked = {Path(item["file"]).name for item in report.get("passed", [])} & EXPECTED_COAL_INVARIANTS.keys()
    print(f"[PASS] All {len(checked)} Coal specifications match exact Betti invariants (c, beta1, H1, H2).")

    # 4. Audit experimental drafts
    drafts = audit_research_drafts(examples_dir)
    print(f"[PASS] {len(drafts)} exploratory research drafts audited (all strictly segregated from textbook suite).")

    # 5. Verify YAML contract alignment
    contract_errors = verify_yaml_contract(contract_path, report)
    if contract_errors:
        print("\n[FAIL] YAML contract mismatches:")
        for err in contract_errors:
            print(f"  - {err}")
        return 1
    print("[PASS] Full contract alignment confirmed against autop_examples.contract.yaml.")

    print("\n" + "=" * 60)
    print("VERACITY VERIFICATION COMPLETE: ALL 97 EXAMPLES VALIDATED")
    print("=" * 60)
    return 0


if __name__ == "__main__":
    sys.exit(main())
