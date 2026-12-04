#!/usr/bin/env python3
"""Comprehensive unittest, AST zero-float, replay determinism, and Claim Hygiene suite.

Zero floats, zero true division, Python 3.12 standard library only.
When imported or run via `unittest`/`pytest`, performs zero writes to `evidence/`.
When executed directly (`__name__ == "__main__"`), runs the suite and emits
`evidence/python_suite_receipt.json` (unless `--stdout` or `--check` is passed).
"""

from __future__ import annotations

import argparse
import ast
import hashlib
import importlib.util
import io
import json
from pathlib import Path
import re
import subprocess
import sys
import unittest
from typing import Any

SUITE_DIR = Path(__file__).resolve().parent
CODE_DIR = SUITE_DIR.parent
PACKAGE_DIR = CODE_DIR.parent
DEFAULT_OUTPUT_PATH = PACKAGE_DIR.joinpath("docs", "evidence", "python_suite_receipt.json")

WORKER_MODULES = (
    "ca_shortcut_and_hierarchy",
    "dag_computation_census",
    "exact_qi_circuit_replay",
    "multiway_causal_check",
    "prefix_complexity_census",
    "toffoli_and_ski_check",
)

FORBIDDEN_IMPORT_ROOTS = frozenset(
    {"cmath", "decimal", "math", "numpy", "pandas", "random", "scipy", "statistics"}
)

# Split-join tuples prevent raw literal matches inside this scanner module itself.
FORBIDDEN_HYPE_PHRASES: tuple[str, ...] = (
    "".join(("pro", "ves")),
    "".join(("pro", "ve")),
    "".join(("pro", "ved")),
    "".join(("pro", "ving")),
    "".join(("guaran", "tees")),
    "".join(("mathema", "tically veri", "fies")),
    "".join(("funda", "mentally")),
    "".join(("true intel", "ligence")),
    "".join(("impos", "sible")),
    "".join(("univer", "sal")),
    "".join(("flaw", "less")),
    "".join(("per", "fectly")),
    "".join(("clear", "ly")),
    "".join(("obvi", "ously")),
    "".join(("sim", "ply")),
    "".join(("mere", "ly")),
    "".join(("weapon", "ized")),
    "".join(("meta", "physics")),
    "".join(("onto", "logy")),
    "".join(("philo", "sophy")),
    "".join(("philoso", "phical")),
)

VAGUE_HANDWAVY_REGEXES: tuple[str, ...] = (
    "".join((r"\bvast", r"ly\s+super", r"ior\b")),
    "".join((r"\bclear", r"ly\s+se", r"en\b")),
    "".join((r"\brap", r"id\s+conver", r"gence\b")),
    "".join((r"\bholds\s+gener", r"ally\b")),
    "".join((r"\bnatur", r"ally\s+fol", r"lows\b")),
    "".join((r"\bintu", r"itive\s+pro", r"of\b")),
    "".join((r"\btriv", r"ial\s+exer", r"cise\b")),
    "".join((r"\bunpre", "ceden", r"ted\b")),
    "".join((r"\bstate[- ]of[- ]the[- ]", r"art\b")),
)

LEGACY_TERM_REGEX = "".join((r"\bad", r"missions?\b"))


def load_sibling_module(module_name: str) -> Any:
    if module_name in sys.modules:
        return sys.modules[module_name]
    mod_path = CODE_DIR.joinpath(f"{module_name}.py")
    spec = importlib.util.spec_from_file_location(module_name, str(mod_path))
    if spec is None or spec.loader is None:
        raise ImportError(f"Unable to load sibling module {mod_path}")
    module = importlib.util.module_from_spec(spec)
    sys.modules[module_name] = module
    spec.loader.exec_module(module)
    return module


def receipt_path(path: Path) -> str:
    """Keep the original package-relative names in the published receipt."""
    if path.parent == SUITE_DIR and path.name != "test_computation_road.py":
        return f"code/tests/{path.name}"
    return f"code/{path.name}"


def discover_code_py_files() -> list[Path]:
    files: list[Path] = []
    suite_modules = (
        *WORKER_MODULES,
        "signed_tensor_reframing_replay",
        "check_computation_monograph",
    )
    files.extend(CODE_DIR.joinpath(f"{name}.py") for name in suite_modules)
    files.extend(
        SUITE_DIR.joinpath(name)
        for name in (
            "__init__.py",
            "test_computation_road.py",
            "test_computation_road_suite.py",
            "test_signed_tensor_reframing.py",
        )
    )
    seen: set[str] = set()
    unique: list[Path] = []
    for path in files:
        key = str(path.resolve())
        if key in seen or not path.is_file():
            continue
        seen.add(key)
        unique.append(path)
    return sorted(unique, key=receipt_path)


def scan_source_ast_exactness(source: str, filename: str = "<memory>") -> list[dict[str, Any]]:
    tree = ast.parse(source, filename=filename)
    violations: list[dict[str, Any]] = []
    for node in ast.walk(tree):
        if isinstance(node, ast.Constant) and isinstance(node.value, (float, complex)):
            violations.append(
                {"detail": repr(node.value), "kind": "float_or_complex_literal", "line": node.lineno}
            )
        elif isinstance(node, ast.Assert):
            violations.append(
                {
                    "detail": "assert is removed by optimized Python",
                    "kind": "optimization_disabled_check",
                    "line": node.lineno,
                }
            )
        elif isinstance(node, ast.Call):
            if isinstance(node.func, ast.Name) and node.func.id in {"float", "complex", "Decimal"}:
                violations.append(
                    {"detail": f"{node.func.id}(...)", "kind": "forbidden_call", "line": node.lineno}
                )
            elif (
                isinstance(node.func, ast.Attribute)
                and node.func.attr in {"float", "complex", "fromhex", "Decimal"}
            ):
                violations.append(
                    {"detail": f".{node.func.attr}(...)", "kind": "forbidden_call", "line": node.lineno}
                )
        elif (
            isinstance(node, ast.Subscript)
            and isinstance(node.value, ast.Name)
            and node.value.id == "__builtins__"
            and isinstance(node.slice, ast.Constant)
            and node.slice.value in {"float", "complex", "Decimal"}
        ):
            violations.append(
                {
                    "detail": f"__builtins__[{node.slice.value!r}]",
                    "kind": "forbidden_builtins_lookup",
                    "line": node.lineno,
                }
            )
        elif isinstance(node, ast.Import):
            for alias in node.names:
                root_mod = alias.name.split(".")[0]
                if root_mod in FORBIDDEN_IMPORT_ROOTS:
                    violations.append(
                        {"detail": alias.name, "kind": "forbidden_import", "line": node.lineno}
                    )
        elif isinstance(node, ast.ImportFrom):
            root_mod = (node.module or "").split(".")[0]
            if root_mod in FORBIDDEN_IMPORT_ROOTS:
                violations.append(
                    {"detail": node.module or "", "kind": "forbidden_import", "line": node.lineno}
                )
        elif isinstance(node, ast.BinOp) and isinstance(node.op, ast.Div):
            violations.append(
                {"detail": "ast.Div", "kind": "true_division", "line": node.lineno}
            )
        elif isinstance(node, ast.AugAssign) and isinstance(node.op, ast.Div):
            violations.append(
                {"detail": "ast.Div augassign", "kind": "true_division", "line": node.lineno}
            )
    return violations


def scan_file_ast_exactness(py_path: Path) -> list[dict[str, Any]]:
    raw = py_path.read_bytes()
    if raw.startswith(b"\xef\xbb\xbf"):
        return [{"detail": "UTF-8 BOM present", "kind": "utf8_bom", "line": 1}]
    return scan_source_ast_exactness(raw.decode("utf-8"), str(py_path))


def scan_text_claim_hygiene(text: str) -> list[dict[str, Any]]:
    violations: list[dict[str, Any]] = []
    for idx, line in enumerate(text.splitlines(), start=1):
        low = line.lower()
        for phrase in FORBIDDEN_HYPE_PHRASES:
            if re.search(rf"\b{re.escape(phrase)}\b", low):
                violations.append({"line": idx, "matched": phrase})
        for pat in VAGUE_HANDWAVY_REGEXES:
            m = re.search(pat, low)
            if m:
                violations.append({"line": idx, "matched": m.group(0)})
    return violations


def scan_text_legacy_terms(text: str) -> list[dict[str, Any]]:
    violations: list[dict[str, Any]] = []
    for idx, line in enumerate(text.splitlines(), start=1):
        for m in re.finditer(LEGACY_TERM_REGEX, line, re.IGNORECASE):
            violations.append({"line": idx, "matched": m.group(0)})
    return violations


def parse_json_strict_no_floats(raw_bytes: bytes) -> Any:
    if raw_bytes.startswith(b"\xef\xbb\xbf"):
        raise ValueError("UTF-8 BOM present in JSON")

    def reject_float(tok: str) -> Any:
        raise ValueError(f"Float literal {tok!r} forbidden in receipt JSON")

    return json.loads(
        raw_bytes.decode("utf-8"),
        parse_float=reject_float,
        parse_constant=reject_float,
    )


def run_worker_stdout(module_name: str) -> bytes:
    script_path = CODE_DIR.joinpath(f"{module_name}.py")
    command = [sys.executable]
    if sys.flags.optimize:
        command.append("-" + "O" * sys.flags.optimize)
    command.extend([str(script_path), "--stdout"])
    proc = subprocess.run(
        command,
        cwd=str(PACKAGE_DIR),
        capture_output=True,
        check=False,
    )
    if proc.returncode != 0:
        raise AssertionError(
            f"{module_name}.py --stdout failed ({proc.returncode}): {proc.stderr.decode('utf-8', errors='replace')}"
        )
    return proc.stdout


class TestModuleFunctionalInvariants(unittest.TestCase):
    def test_dag_computation_census_invariants(self) -> None:
        mod = load_sibling_module("dag_computation_census")
        receipt = mod.build_receipt()
        self.assertEqual(receipt["authority_effect"], "None")
        self.assertGreaterEqual(receipt["dag_summary"]["total_nodes"], 4790)
        self.assertGreaterEqual(receipt["layer_9_computation_and_complexity"]["count"], 68)
        owe51 = [
            n for n in receipt["target_node_groups"]["owe_51_to_63"]["nodes"] if n["id"] == "OWE-51"
        ]
        self.assertEqual(len(owe51), 1)
        self.assertEqual(owe51[0]["bucket"], "OWED")
        self.assertEqual(owe51[0]["status_detail"], "OPEN_PROOF_OBLIGATION")
        census = receipt["lean_receipts_census"]
        self.assertTrue(census["computation_29"]["all_verified"])
        self.assertEqual(census["computation_29"]["disallowed_axioms"], [])
        self.assertGreater(census["combined_computation_quantum_totals"]["total_theorems"], 2400)
        self.assertEqual(receipt["schema_version"], "2.0.0")
        files = receipt["lean_source_directories"]["lean4_Computation"]["without_dag_receipt_files"]
        self.assertEqual(len(files), 6)
        for path in files:
            self.assertTrue(path.startswith("fm/lean/Math/Computation/") and mod.REPO_ROOT.joinpath(path).is_file(), path)
        archived = mod.render_json(mod.build_receipt(schema_version="1.0.0")).encode("utf-8")
        self.assertEqual(archived, mod.DEFAULT_OUTPUT_PATH.read_bytes())

    def test_multiway_causal_check_invariants(self) -> None:
        mod = load_sibling_module("multiway_causal_check")
        receipt = mod.build_receipt()
        self.assertTrue(receipt["all_checks_passed"])
        confluent = receipt["confluent_cases"]
        self.assertEqual(confluent["disjoint_gap_12012"]["normal_forms"], ["21021"])
        self.assertEqual(confluent["disjoint_three_12012012"]["path_count"], 6)
        self.assertEqual(confluent["adjacent_1212"]["normal_forms"], ["2211"])
        self.assertEqual(confluent["causal_chain_abdabd"]["normal_forms"], ["f"])
        for case in confluent.values():
            self.assertTrue(case["causal_dag_isomorphism_all_paths"])
            self.assertFalse(case["truncated"])
        for cm in receipt["non_confluent_countermodels"].values():
            self.assertFalse(cm["is_confluent"])
            self.assertGreaterEqual(len(cm["normal_forms"]), 2)
        self.assertTrue(receipt["non_terminating_guard"]["truncated"])
        bpb = receipt["boundary_projection_bridge"]
        self.assertTrue(bpb["bool_shadow_commutes_with_nat"])
        self.assertTrue(bpb["signed_cancels_at_0"])
        self.assertEqual(bpb["gi_pushforward"], {"0": [0, 0], "1": [0, 2]})
        self.assertEqual(bpb["diamond_12012"], {"causal_class_count": 1, "schedule_count": 2})
        self.assertEqual(bpb["disjoint_three_12012012"], {"causal_class_count": 1, "schedule_count": 6})

    def test_ca_shortcut_and_hierarchy_invariants(self) -> None:
        mod = load_sibling_module("ca_shortcut_and_hierarchy")
        receipt = mod.build_receipt()
        self.assertTrue(receipt["all_checks_passed"])
        r90 = receipt["rule90_dyadic_shortcut"]
        self.assertTrue(r90["all_matched"])
        self.assertTrue(r90["exhaustive_w5_all_32_states_passed"])
        self.assertEqual(receipt["rule90_boundary_negative_control"]["mismatch_indices"], [0])
        self.assertTrue(receipt["non_additive_ca_witnesses"]["rule_30"]["linearity_violated_at_t1"])
        self.assertTrue(receipt["non_additive_ca_witnesses"]["rule_110"]["linearity_violated_at_t1"])
        hier = receipt["diagonal_hierarchy_witness"]
        self.assertEqual(hier["within_t_machines_separated"], hier["within_t_machines_total"])
        self.assertEqual(hier["within_t_machines_total"], 6)
        self.assertFalse(hier["insufficient_budget_negative_control"]["diag_completed"])
        mb = hier["malformed_code_budget_boundary"]
        self.assertFalse(mb["budget_eq_decode_cost"]["diag_completed"])
        self.assertTrue(mb["budget_eq_decode_cost"]["timed_out_interpreter"])
        self.assertEqual(mb["budget_eq_decode_cost"]["diag_steps"], 1)
        self.assertTrue(mb["budget_eq_decode_cost_plus_one"]["diag_completed"])
        self.assertFalse(mb["budget_eq_decode_cost_plus_one"]["diag_verdict"])
        self.assertEqual(mb["budget_eq_decode_cost_plus_one"]["diag_steps"], 2)
        self.assertFalse(mb["empty_code_zero_budget"]["diag_completed"])
        self.assertEqual(mb["empty_code_zero_budget"]["diag_steps"], 0)

    def test_prefix_complexity_census_invariants(self) -> None:
        mod = load_sibling_module("prefix_complexity_census")
        receipt = mod.build_receipt()
        self.assertTrue(receipt["all_checks_passed"])
        d3 = receipt["exhaustive_depth3_prefix_census"]
        self.assertEqual(d3["total_prefix_free_tables"], 677)
        self.assertEqual(d3["kraft_tight_count"], 26)
        self.assertTrue(d3["all_prefix_free"])
        self.assertTrue(d3["all_kraft_le_one"])
        for trans in receipt["invariance_witnesses"]["translations"].values():
            self.assertTrue(trans["all_le_c"])
            self.assertLessEqual(trans["max_observed_gap"], trans["additive_constant_c"])
        self.assertEqual(receipt["negative_controls"]["kraft_sum_gt_one"]["kraft_sum"]["exact"], "5/4")
        self.assertFalse(receipt["negative_controls"]["prefix_collision"]["prefix_free"])

    def test_toffoli_and_ski_check_invariants(self) -> None:
        mod = load_sibling_module("toffoli_and_ski_check")
        receipt = mod.build_receipt()
        self.assertTrue(receipt["all_checks_passed"])
        ski = receipt["ski_reducer"]
        self.assertEqual(ski["skk_x"]["final_term"], "x")
        self.assertEqual(ski["skk_x"]["steps"], 2)
        self.assertEqual(ski["omega_self_replication"]["checkpoint_sizes"], [27, 33, 39, 45])
        self.assertEqual(ski["omega_self_replication"]["checkpoint_steps"], [0, 3, 8, 15])
        self.assertFalse(ski["omega_self_replication"]["halted"])
        self.assertTrue(receipt["reversible_gates"]["toffoli"]["involutive"])
        self.assertTrue(receipt["reversible_gates"]["fredkin"]["hamming_weight_conserved"])
        self.assertTrue(receipt["nand_ancilla_embedding"]["bennett_uncompute_3and"]["workspace_ancillas_cleared_to_zero"])
        self.assertEqual(receipt["erasure_census"]["gate_fibers"]["nand"]["min_sink_bits"], 2)
        self.assertEqual(receipt["erasure_census"]["gate_fibers"]["xor"]["min_sink_bits"], 1)

    def test_exact_qi_circuit_replay_invariants(self) -> None:
        mod = load_sibling_module("exact_qi_circuit_replay")
        receipt = mod.build_receipt()
        self.assertTrue(receipt["all_checks_passed"])
        for gate_info in receipt["gate_unitarity"].values():
            self.assertTrue(gate_info["unitary_scaled"])
        dj = receipt["deutsch_jozsa_2bit"]
        self.assertEqual(dj["constant_count"], 2)
        self.assertEqual(dj["balanced_count"], 6)
        self.assertEqual(dj["classical_1query_separating_positions"], 0)
        self.assertTrue(dj["separation_exact"])
        self.assertTrue(dj["all_16_truth_tables_match_lean_ancilla_correspondence"])
        self.assertEqual(dj["lean_total_norm_sq"], 16)
        self.assertEqual(dj["python_total_norm_sq"], 32)
        grover = receipt["grover_n4"]
        self.assertTrue(grover["all_4_targets_100pct"])
        self.assertTrue(grover["lean_state_eq_2_times_python_all_4_targets"])
        self.assertEqual(len(grover["targets"]), 4)
        for target in grover["targets"]:
            self.assertEqual(target["target_weight_sq"], 16)
            self.assertEqual(target["lean_compiled_target_weight_sq"], 64)
        self.assertEqual(grover["s_rec_period6"], [1, 2, 1, -1, -2, -1, 1])


class TestDoubleRunReplayDeterminism(unittest.TestCase):
    def test_all_six_workers_double_run_byte_identical(self) -> None:
        for mod_name in WORKER_MODULES:
            with self.subTest(module=mod_name):
                out1 = run_worker_stdout(mod_name)
                out2 = run_worker_stdout(mod_name)
                self.assertEqual(out1, out2)
                self.assertNotIn(b"\r", out1)
                parsed = parse_json_strict_no_floats(out1)
                self.assertIsInstance(parsed, dict)


class TestZeroFloatASTScanner(unittest.TestCase):
    def test_all_code_files_zero_float_and_zero_div(self) -> None:
        py_files = discover_code_py_files()
        self.assertGreaterEqual(len(py_files), 7)
        for py_path in py_files:
            with self.subTest(file=py_path.name):
                violations = scan_file_ast_exactness(py_path)
                self.assertEqual(violations, [], f"AST violations in {py_path.name}: {violations}")

    def test_negative_control_rejects_float_div_and_math_import(self) -> None:
        bad_code = "import math\nx = 1.5\ny = 1 / 2\nz = float(1)\nassert True\n"
        violations = scan_source_ast_exactness(bad_code, "<negative_control>")
        kinds = {v["kind"] for v in violations}
        self.assertIn("forbidden_import", kinds)
        self.assertIn("float_or_complex_literal", kinds)
        self.assertIn("true_division", kinds)
        self.assertIn("forbidden_call", kinds)
        self.assertIn("optimization_disabled_check", kinds)

    def test_negative_control_rejects_builtins_float_bypasses(self) -> None:
        attr_violations = scan_source_ast_exactness('import builtins\nx = builtins.float("1")\ny = builtins.complex("1")\n', "<neg_attr>")
        self.assertEqual([v["kind"] for v in attr_violations], ["forbidden_call", "forbidden_call"])
        sub_violations = scan_source_ast_exactness('x = __builtins__["float"]("1")\ny = __builtins__["complex"]("1")\n', "<neg_sub>")
        self.assertEqual([v["kind"] for v in sub_violations], ["forbidden_builtins_lookup", "forbidden_builtins_lookup"])

    def test_negative_control_rejects_nonfinite_json_constants(self) -> None:
        for payload in (b'{"a": NaN}', b'{"a": Infinity}', b'{"a": -Infinity}'):
            with self.subTest(payload=payload):
                with self.assertRaises(ValueError):
                    parse_json_strict_no_floats(payload)


class TestClaimHygieneAndTerms(unittest.TestCase):
    def test_all_code_files_claim_hygiene_and_terms_clean(self) -> None:
        py_files = discover_code_py_files()
        for py_path in py_files:
            text = py_path.read_text(encoding="utf-8")
            with self.subTest(file=py_path.name):
                self.assertEqual(scan_text_claim_hygiene(text), [])
                self.assertEqual(scan_text_legacy_terms(text), [])

    def test_negative_control_detects_hype_handwave_and_legacy_term(self) -> None:
        bad_hype = f"This {FORBIDDEN_HYPE_PHRASES[0]} the bound."
        self.assertTrue(scan_text_claim_hygiene(bad_hype))
        bad_wave = "A " + "".join(("triv", "ial")) + " " + "".join(("exer", "cise."))
        self.assertTrue(scan_text_claim_hygiene(bad_wave))
        bad_term = "Requires an " + "".join(("ad", "mission")) + " gate."
        self.assertTrue(scan_text_legacy_terms(bad_term))

    def test_source_manifests_byte_identical(self) -> None:
        sources_dir = PACKAGE_DIR.joinpath("docs")
        papers_dir = PACKAGE_DIR.joinpath("papers")
        moved_manifest_sources = {
            "computation_proofs.md": "computation_proofs_frozen.md",
            "from_first_mark_to_quantum_computing.md": "from_first_mark_to_quantum_computing_frozen.md",
            "p_vs_np_and_eth_from_genesis.md": "p_vs_np_and_eth_from_genesis_frozen.md",
            "perplexity_p_np_2026_11_23_receipt.md": "perplexity_p_np_2026_11_23_receipt.md",
            "pequalnp_and_external_lean_2026_11_24_receipt.md": "pequalnp_and_external_lean_2026_11_24_receipt.md",
            "u0_to_a_bit.md": "u0_to_a_bit.md",
        }
        for manifest_name in ("SHA256_MANIFEST.json", "ADDENDUM_SHA256_MANIFEST.json"):
            manifest_path = sources_dir.joinpath(manifest_name)
            self.assertTrue(manifest_path.is_file(), f"Missing manifest {manifest_path}")
            manifest = parse_json_strict_no_floats(manifest_path.read_bytes())
            entries = manifest.get("files", [])
            self.assertGreaterEqual(len(entries), 1)
            for entry in entries:
                rel = Path(entry["relative_path"]).relative_to(
                    "experiments/computation/from_u0_to_computation/sources"
                )
                moved_name = moved_manifest_sources.get(rel.as_posix())
                target = (
                    papers_dir.joinpath(moved_name)
                    if moved_name is not None
                    else sources_dir.joinpath(rel)
                )
                self.assertTrue(target.is_file(), f"Missing source {target}")
                raw = target.read_bytes()
                self.assertEqual(len(raw), entry["bytes"], f"Byte count drift on {target}")
                self.assertEqual(
                    hashlib.sha256(raw).hexdigest(),
                    entry["sha256"],
                    f"SHA-256 drift on {target}",
                )


SUITE_TEST_CLASSES = (
    TestModuleFunctionalInvariants,
    TestDoubleRunReplayDeterminism,
    TestZeroFloatASTScanner,
    TestClaimHygieneAndTerms,
)


def run_suite_in_memory() -> dict[str, Any]:
    loader = unittest.TestLoader()
    suite = unittest.TestSuite()
    for cls in SUITE_TEST_CLASSES:
        suite.addTests(loader.loadTestsFromTestCase(cls))

    stream = io.StringIO()
    runner = unittest.TextTestRunner(stream=stream, verbosity=0)
    result = runner.run(suite)

    all_ids: list[str] = []
    for cls in SUITE_TEST_CLASSES:
        for name in loader.getTestCaseNames(cls):
            all_ids.append(f"{cls.__name__}.{name}")

    bad_ids: set[str] = set()
    for tc, _ in result.errors + result.failures:
        tc = getattr(tc, "test_case", tc)
        bad_ids.add(f"{tc.__class__.__name__}.{tc._testMethodName}")
    skip_ids: set[str] = set()
    for tc, _ in result.skipped:
        tc = getattr(tc, "test_case", tc)
        skip_ids.add(f"{tc.__class__.__name__}.{tc._testMethodName}")

    test_cases = []
    for tid in sorted(all_ids):
        if tid in bad_ids:
            status = "fail"
        elif tid in skip_ids:
            status = "skip"
        else:
            status = "pass"
        test_cases.append({"id": tid, "status": status})

    return {
        "all_passed": result.wasSuccessful(),
        "errors": len(result.errors),
        "failures": len(result.failures),
        "skipped": len(result.skipped),
        "test_cases": test_cases,
        "tests_run": result.testsRun,
    }


def build_receipt() -> dict[str, Any]:
    unittest_summary = run_suite_in_memory()
    if not unittest_summary["all_passed"]:
        raise AssertionError(f"Unit test suite failed: {unittest_summary}")

    py_files = discover_code_py_files()
    rel_files = [receipt_path(p) for p in py_files]

    ast_violations = 0
    forbidden_imports = 0
    hygiene_violations = 0
    terms_violations = 0
    for py_path in py_files:
        for v in scan_file_ast_exactness(py_path):
            ast_violations += 1
            if v["kind"] == "forbidden_import":
                forbidden_imports += 1
        text = py_path.read_text(encoding="utf-8")
        hygiene_violations += len(scan_text_claim_hygiene(text))
        terms_violations += len(scan_text_legacy_terms(text))

    replay_modules: dict[str, Any] = {}
    all_byte_identical = True
    for mod_name in WORKER_MODULES:
        out1 = run_worker_stdout(mod_name)
        out2 = run_worker_stdout(mod_name)
        if b"\r" in out1:
            raise AssertionError(f"{mod_name}.py --stdout emitted CR bytes")
        identical = out1 == out2
        if not identical:
            all_byte_identical = False
        parse_json_strict_no_floats(out1)
        replay_modules[mod_name] = {
            "replay_identical": identical,
            "sha256": hashlib.sha256(out1).hexdigest(),
        }

    return {
        "ast_zero_float_audit": {
            "files_scanned": rel_files,
            "forbidden_imports_count": forbidden_imports,
            "passed": ast_violations == 0,
            "violations_count": ast_violations,
        },
        "claim_hygiene_audit": {
            "files_scanned_count": len(rel_files),
            "passed": hygiene_violations == 0,
            "violations_count": hygiene_violations,
        },
        "double_run_replay": {
            "all_byte_identical": all_byte_identical,
            "modules": replay_modules,
        },
        "module": "test_computation_road",
        "schema_version": "1.0.0",
        "scope_fence": {
            "does_not_support": "Lean kernel elaboration, Rust workspace tests, or empirical claims outside the declared finite Python suite.",
            "narrowest_claim": "Checks unit invariants, deterministic double-run replay, zero-float AST compliance, Claim Hygiene, and terms wording across code/.",
            "supports": "Deterministic verification of the M3 Python codebase independent of evidence/ disk state.",
        },
        "terms_audit": {
            "files_scanned_count": len(rel_files),
            "passed": terms_violations == 0,
            "violations_count": terms_violations,
        },
        "unittest_summary": unittest_summary,
    }


def render_json(payload: dict[str, Any]) -> str:
    return json.dumps(payload, indent=2, sort_keys=True) + "\n"


def parse_args(argv: list[str] | None = None) -> argparse.Namespace:
    parser = argparse.ArgumentParser(description="Run M3 Python test suite and emit deterministic receipt.")
    parser.add_argument("--output", type=Path, default=DEFAULT_OUTPUT_PATH, help="Output JSON receipt path.")
    parser.add_argument("--stdout", action="store_true", help="Print JSON receipt to stdout without writing disk.")
    parser.add_argument("--check", action="store_true", help="Verify --output matches regenerated JSON byte-for-byte.")
    return parser.parse_args(argv)


def main(argv: list[str] | None = None) -> int:
    args = parse_args(argv)
    rendered = render_json(build_receipt())
    if args.stdout:
        sys.stdout.buffer.write(rendered.encode("utf-8"))
        sys.stdout.buffer.flush()
        return 0
    out_path: Path = args.output
    if args.check:
        if not out_path.is_file():
            sys.stderr.write(f"Missing receipt for --check: {out_path}\n")
            return 1
        if out_path.read_bytes() != rendered.encode("utf-8"):
            sys.stderr.write(f"Receipt byte mismatch at {out_path}\n")
            return 1
        return 0
    out_path.parent.mkdir(parents=True, exist_ok=True)
    out_path.write_text(rendered, encoding="utf-8", newline="\n")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
