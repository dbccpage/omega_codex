# -*- coding: utf-8 -*-
"""Soviet Inspector Hard-Veto Quality Gate & Mutation Evidence Custody Runner.

Clean Architecture Layer: Operations Use Cases (anomalon/omega_engine/operations/use_cases/verification/)
AuthorityEffect: None
Governance: AGENTS.md, Lev Landau Theoretical Minimum (Classes 1-5), Soviet Inspector Hard Veto
"""

from __future__ import annotations

import argparse
import ast
import datetime
import hashlib
import json
import os
import subprocess
import sys
import time
from dataclasses import dataclass
from pathlib import Path
from typing import Any, Dict, Optional, Sequence, Tuple

from anomalon.omega_engine.operations.domain.ports.advisory_lock_port import AdvisoryLockFactoryPort
from anomalon.omega_engine.operations.domain.ports.qa_receipt_port import (
    QaAuditSummary,
    QaLandauTest,
    QaMutationEvidence,
    QaReceiptPort,
    QaRedGreenTransition,
    QaSoftwareReceipt,
)


@dataclass(frozen=True, slots=True)
class AstViolation:
    """An AST, encoding, or layer boundary violation caught by the Soviet Inspector."""
    file_path: str
    line_number: int
    rule_id: str
    message: str


class SovietAstVisitor(ast.NodeVisitor):
    """Static AST visitor enforcing the Soviet Inspector Quality Invariants."""

    def __init__(self, file_path: str, is_domain_layer: bool = False) -> None:
        super().__init__()
        self.file_path = file_path
        self.is_domain_layer = is_domain_layer
        self.violations: list[AstViolation] = []
        self._current_function: str | None = None
        self._class_0_count = 0
        self._silent_skip_count = 0
        self._bare_return_count = 0
        self._blanket_exception_count = 0
        self._ast_boundary_count = 0

    def visit_FunctionDef(self, node: ast.FunctionDef) -> None:
        old_fn = self._current_function
        self._current_function = node.name

        # Check decorators for @pytest.mark.skip / skipif / xfail
        for dec in node.decorator_list:
            dec_src = ast.unparse(dec)
            if "pytest.mark.skip" in dec_src or "pytest.mark.skipif" in dec_src or "pytest.mark.xfail" in dec_src:
                self._silent_skip_count += 1
                self.violations.append(
                    AstViolation(
                        self.file_path,
                        node.lineno,
                        "RULE_TEST_SILENT_SKIP_VETO_001",
                        f"Prohibited skip/xfail decorator '{dec_src}' on test '{node.name}'",
                    )
                )

        self.generic_visit(node)
        self._current_function = old_fn

    def visit_Assert(self, node: ast.Assert) -> None:
        # Check for tautological assert True / assert 1 / assert constant
        if isinstance(node.test, ast.Constant) and bool(node.test.value):
            self._class_0_count += 1
            self.violations.append(
                AstViolation(
                    self.file_path,
                    node.lineno,
                    "RULE_CLASS_0_MOCK_ORNAMENT_VETO",
                    f"Tautological 'assert {node.test.value}' detected in '{self._current_function}'",
                )
            )
        # Check for assert x == x
        elif isinstance(node.test, ast.Compare) and len(node.test.ops) == 1 and isinstance(node.test.ops[0], ast.Eq):
            left_src = ast.unparse(node.test.left)
            right_src = ast.unparse(node.test.comparators[0])
            if left_src == right_src:
                self._class_0_count += 1
                self.violations.append(
                    AstViolation(
                        self.file_path,
                        node.lineno,
                        "RULE_CLASS_0_MOCK_ORNAMENT_VETO",
                        f"Tautological identity assertion 'assert {left_src} == {right_src}' detected in '{self._current_function}'",
                    )
                )

        self.generic_visit(node)

    def visit_Return(self, node: ast.Return) -> None:
        # Check for bare return inside test functions
        if self._current_function and self._current_function.startswith("test_") and node.value is None:
            self._bare_return_count += 1
            self.violations.append(
                AstViolation(
                    self.file_path,
                    node.lineno,
                    "RULE_BARE_RETURN_VETO_001",
                    f"Bare return statement detected in test function '{self._current_function}'",
                )
            )
        self.generic_visit(node)

    def visit_Call(self, node: ast.Call) -> None:
        call_src = ast.unparse(node.func)
        if "pytest.skip" in call_src:
            self._silent_skip_count += 1
            self.violations.append(
                AstViolation(
                    self.file_path,
                    node.lineno,
                    "RULE_TEST_SILENT_SKIP_VETO_001",
                    f"Call to 'pytest.skip()' detected in '{self._current_function}'",
                )
            )
        self.generic_visit(node)

    def visit_ExceptHandler(self, node: ast.ExceptHandler) -> None:
        # Check for blanket except: pass or except (Exception|BaseException): pass
        is_blanket = node.type is None or (
            isinstance(node.type, ast.Name) and node.type.id in ("Exception", "BaseException")
        )
        is_swallowed = len(node.body) == 1 and isinstance(node.body[0], ast.Pass)
        if is_blanket and is_swallowed:
            self._blanket_exception_count += 1
            self.violations.append(
                AstViolation(
                    self.file_path,
                    node.lineno,
                    "RULE_BLANKET_EXCEPTION_VETO_001",
                    f"Blanket exception swallowing 'except: pass' detected in '{self._current_function}'",
                )
            )
        self.generic_visit(node)

    def visit_Import(self, node: ast.Import) -> None:
        if self.is_domain_layer:
            for alias in node.names:
                for outer in ("use_cases", "infrastructure", "controllers", "frontend", "fastapi", "flask", "requests"):
                    if alias.name.startswith(outer) or f".{outer}" in alias.name:
                        self._ast_boundary_count += 1
                        self.violations.append(
                            AstViolation(
                                self.file_path,
                                node.lineno,
                                "RULE_AST_BOUNDARY_TESTING_001",
                                f"Domain layer leak: illegal outer layer import '{alias.name}'",
                            )
                        )
        self.generic_visit(node)

    def visit_ImportFrom(self, node: ast.ImportFrom) -> None:
        if self.is_domain_layer and node.module:
            for outer in ("use_cases", "infrastructure", "controllers", "frontend", "fastapi", "flask", "requests"):
                if node.module.startswith(outer) or f".{outer}" in node.module:
                    self._ast_boundary_count += 1
                    self.violations.append(
                        AstViolation(
                            self.file_path,
                            node.lineno,
                            "RULE_AST_BOUNDARY_TESTING_001",
                            f"Domain layer leak: illegal outer layer import from '{node.module}'",
                        )
                    )
        self.generic_visit(node)


def inspect_file(path: Path) -> list[AstViolation]:
    """Inspect a single Python file for BOM, CRLF, and AST violations."""
    violations: list[AstViolation] = []
    if not path.is_file():
        return violations

    raw = path.read_bytes()
    # Check BOM
    if raw.startswith(b"\xef\xbb\xbf"):
        violations.append(AstViolation(str(path), 1, "RULE_UTF8_NO_BOM_001", "UTF-8 BOM detected (\\xef\\xbb\\xbf)"))

    is_domain = "domain" in path.parts and not any(p in ("tests", "_tests_unit") for p in path.parts)

    try:
        tree = ast.parse(raw.decode("utf-8"), filename=str(path))
    except SyntaxError as e:
        violations.append(AstViolation(str(path), e.lineno or 1, "RULE_SYNTAX_ERROR", f"Syntax error: {e}"))
        return violations

    visitor = SovietAstVisitor(str(path), is_domain_layer=is_domain)
    visitor.visit(tree)
    violations.extend(visitor.violations)
    return violations


def inspect_targets(
    target_files: Sequence[Path],
    *,
    receipts: QaReceiptPort,
) -> tuple[QaAuditSummary, list[AstViolation]]:
    """Run Soviet Inspector static analysis over target source and test files."""
    all_violations: list[AstViolation] = []
    class_0 = 0
    silent_skips = 0
    bare_returns = 0
    blanket_exceptions = 0
    boundary_violations = 0

    for file_path in target_files:
        if file_path.suffix == ".py" and file_path.is_file():
            file_violations = inspect_file(file_path)
            for v in file_violations:
                all_violations.append(v)
                if v.rule_id == "RULE_CLASS_0_MOCK_ORNAMENT_VETO":
                    class_0 += 1
                elif v.rule_id == "RULE_TEST_SILENT_SKIP_VETO_001":
                    silent_skips += 1
                elif v.rule_id == "RULE_BARE_RETURN_VETO_001":
                    bare_returns += 1
                elif v.rule_id == "RULE_BLANKET_EXCEPTION_VETO_001":
                    blanket_exceptions += 1
                elif v.rule_id == "RULE_AST_BOUNDARY_TESTING_001":
                    boundary_violations += 1

    veto_status = receipts.veto_status_clean() if not all_violations else receipts.veto_status_vetoed()
    veto_reasons = tuple(f"{v.file_path}:{v.line_number} [{v.rule_id}] {v.message}" for v in all_violations)

    summary = receipts.audit_summary(
        soviet_veto_status=veto_status,
        class_0_mock_ornaments_detected=class_0,
        silent_skips_detected=silent_skips,
        bare_returns_detected=bare_returns,
        blanket_exceptions_detected=blanket_exceptions,
        ast_boundary_violations=boundary_violations,
        auto_repair_rounds_used=0,
        veto_reasons=veto_reasons,
    )
    return summary, all_violations


@dataclass(frozen=True)
class ProductionMutationTarget:
    """Catalog specification for a verified production mutation target."""
    mutant_id: str
    intent: str
    target_rel_path: str
    anchor: str
    applied: str
    witness_test: str
    expected_failure_pattern: str


VERIFIED_MUTATION_CATALOG: tuple[ProductionMutationTarget, ...] = (
    ProductionMutationTarget(
        mutant_id="MUT_EXACT_RATIONAL_FLOAT_001",
        intent="Admitting IEEE-754 floats by integer cast violates ExactRational exact integer invariant",
        target_rel_path="anomalon/omega_engine/operations/domain/ports/witness_port.py",
        anchor="""        if isinstance(self.numerator, float) or isinstance(self.denominator, float):
            raise FloatForbiddenError("Floating-point values are strictly forbidden in ExactRational")""",
        applied="""        # MUTANT MUT_EXACT_RATIONAL_FLOAT_001: admit float by cast
        if isinstance(self.numerator, float):
            object.__setattr__(self, "numerator", int(self.numerator))""",
        witness_test="anomalon/omega_engine/operations/tests/benchmarks/test_rust_ffi_and_witness.py::TestClass5ProductionMutationTargets::test_mutation_float_rejection_target",
        expected_failure_pattern="DID NOT RAISE",
    ),
)


class SovietGateRunner:
    """Executes the Soviet Inspector Hard-Veto Gate, test batches, and mutation evidence custody."""

    def __init__(
        self,
        repo_root: Path,
        receipts: QaReceiptPort,
        lock_factory: AdvisoryLockFactoryPort,
        batch_size: int = 3,
        lock_timeout: float = 30.0,
    ) -> None:
        self.repo_root = repo_root
        self.receipts = receipts
        self.lock_factory = lock_factory
        self.batch_size = batch_size
        self.journal_file = repo_root / ".mutation-journal.json"
        self.lock_file = repo_root / ".mutation-journal.json.lock"
        self.lock_timeout = lock_timeout
        self._pytest_run_index = 0

    def validate_journal(self, journal_path: Optional[Path] = None) -> Dict[str, Any]:
        """Validate integrity and schema of .mutation-journal.json.

        Checks:
        1. JSON parsability (rejects corrupt JSON).
        2. Required presence of mutant_id (non-empty string).
        3. Required presence of baseline_sha256 or digest_before (non-empty SHA-256 string).
        4. Required presence of target (non-empty relative path).
        """
        j_path = journal_path or self.journal_file
        if not j_path.is_file():
            raise FileNotFoundError(f"Journal file not found: {j_path}")

        raw_bytes = j_path.read_bytes()
        try:
            payload = json.loads(raw_bytes.decode("utf-8"))
        except (UnicodeDecodeError, json.JSONDecodeError) as e:
            raise self.receipts.journal_error(f"Corrupt JSON in journal {j_path}: {e}") from e

        if not isinstance(payload, dict):
            raise self.receipts.journal_error(
                f"Journal payload must be a JSON object, got {type(payload).__name__}"
            )

        mutant_id = payload.get("mutant_id")
        if not mutant_id or not isinstance(mutant_id, str):
            raise self.receipts.journal_error(f"Journal missing valid mutant_id: {mutant_id!r}")

        baseline_sha = payload.get("baseline_sha256") or payload.get("digest_before")
        if not baseline_sha or not isinstance(baseline_sha, str) or len(baseline_sha) != 64:
            raise self.receipts.journal_error(f"Journal missing valid baseline_sha256: {baseline_sha!r}")

        target = payload.get("target")
        if not target or not isinstance(target, str):
            raise self.receipts.journal_error(f"Journal missing valid target path: {target!r}")

        return payload

    def recover_unclean_state(self) -> Tuple[bool, str]:
        """Detect active mutation in journal from a crashed process and recover baseline cleanly.

        Returns (recovered: bool, message: str).
        """
        if not self.journal_file.is_file():
            return False, "Clean state: no active journal detected"

        payload = self.validate_journal(self.journal_file)
        mutant_id = payload["mutant_id"]
        target_rel_path = payload["target"]
        baseline_sha = payload.get("baseline_sha256") or payload["digest_before"]
        content_before = payload.get("content_before")

        target_path = self.repo_root / target_rel_path
        if not target_path.is_file():
            raise FileNotFoundError(f"Target file from journal not found: {target_path}")

        current_digest = hashlib.sha256(target_path.read_bytes()).hexdigest()
        if current_digest == baseline_sha:
            self.journal_file.unlink()
            return True, f"File {target_rel_path} already at baseline SHA-256; unlinked journal"

        if content_before is not None:
            target_path.write_bytes(content_before.encode("utf-8"))
        else:
            try:
                subprocess.run(
                    ["git", "checkout", "--", target_rel_path],
                    cwd=str(self.repo_root),
                    check=True,
                    capture_output=True,
                )
            except (subprocess.CalledProcessError, OSError) as e:
                raise self.receipts.rollback_error(f"Failed to recover baseline via git checkout: {e}") from e

            # Handle platform newline conversion from git checkout (CRLF vs LF)
            restored_raw = target_path.read_bytes()
            if hashlib.sha256(restored_raw).hexdigest() != baseline_sha:
                crlf_cand = restored_raw.replace(b"\r\n", b"\n").replace(b"\n", b"\r\n")
                if hashlib.sha256(crlf_cand).hexdigest() == baseline_sha:
                    target_path.write_bytes(crlf_cand)
                else:
                    lf_cand = restored_raw.replace(b"\r\n", b"\n")
                    if hashlib.sha256(lf_cand).hexdigest() == baseline_sha:
                        target_path.write_bytes(lf_cand)

        restored_digest = hashlib.sha256(target_path.read_bytes()).hexdigest()
        if restored_digest != baseline_sha:
            raise self.receipts.rollback_error(
                f"Recovery digest mismatch on {target_rel_path}: expected {baseline_sha}, got {restored_digest}"
            )

        self.journal_file.unlink()
        return True, f"Successfully recovered baseline for {mutant_id} on {target_rel_path}"

    def run_preflight_ast(self, files: Sequence[Path]) -> tuple[QaAuditSummary, list[AstViolation]]:
        """Stage 1: Pre-flight static AST inspection."""
        return inspect_targets(files, receipts=self.receipts)

    def run_single_pytest(self, test_spec: str) -> tuple[int, str, float]:
        """Run a single test file or test node with the K0-A strict witness plugin."""
        self._pytest_run_index += 1
        spec_digest = hashlib.sha256(test_spec.encode("utf-8")).hexdigest()[:12]
        basetemp = (
            self.repo_root
            / "target"
            / "soviet_gate_pytest"
            / f"{os.getpid()}-{self._pytest_run_index:03d}-{spec_digest}"
        )
        basetemp.parent.mkdir(parents=True, exist_ok=True)
        cmd = [
            sys.executable,
            "-B",
            "-m",
            "pytest",
            test_spec,
            "-p",
            "anomalon.omega_engine.operations.tests.k0_a_pytest_plugin",
            "-p",
            "no:cacheprovider",
            "--basetemp",
            str(basetemp),
            "-v",
        ]
        start_time = time.perf_counter()
        proc = subprocess.run(
            cmd,
            cwd=str(self.repo_root),
            capture_output=True,
            text=True,
            encoding="utf-8",
            close_fds=True,
        )
        duration_ms = (time.perf_counter() - start_time) * 1000.0
        output = proc.stdout + "\n" + proc.stderr
        return proc.returncode, output, duration_ms

    def verify_mutation_target(
        self,
        target: ProductionMutationTarget,
        raise_on_survived: bool = False,
    ) -> tuple[QaMutationEvidence, QaRedGreenTransition]:
        """Execute the 3-phase RED/GREEN verification lifecycle for one mutation target."""
        file_path = self.repo_root / target.target_rel_path
        if not file_path.is_file():
            raise FileNotFoundError(f"Mutation target file not found: {file_path}")

        lock_result = self.lock_factory.create(self.lock_file, timeout=self.lock_timeout)
        if lock_result.is_err:
            refusal = lock_result.unwrap_err()
            raise self.receipts.rollback_error(
                f"{refusal.code}: {refusal.message} ({refusal.locus})"
            )
        lock = lock_result.unwrap()
        with lock:
            if self.journal_file.is_file():
                self.recover_unclean_state()

            # Phase 1: Baseline Clean & GREEN Verification
            orig_bytes = file_path.read_bytes()
            digest_before = hashlib.sha256(orig_bytes).hexdigest()

            ret_code_base, out_base, _ = self.run_single_pytest(target.witness_test)
            baseline_passed = (ret_code_base == 0)

            # Check unique occurrence of anchor
            orig_text = orig_bytes.decode("utf-8")
            newline = "\r\n" if "\r\n" in orig_text else "\n"
            norm_anchor = target.anchor.replace("\r\n", "\n").replace("\n", newline)
            norm_applied = target.applied.replace("\r\n", "\n").replace("\n", newline)

            if orig_text.count(norm_anchor) != 1:
                raise ValueError(
                    f"Anchor must occur exactly once in {target.target_rel_path}, found {orig_text.count(norm_anchor)}"
                )

            # Phase 2: Atomic Journaling & Mutation Application (RED Verification)
            journal_payload = {
                "mutant_id": target.mutant_id,
                "target": target.target_rel_path,
                "digest_before": digest_before,
                "baseline_sha256": digest_before,
                "content_before": orig_text,
                "timestamp": datetime.datetime.now(datetime.timezone.utc).isoformat(),
            }
            self.journal_file.write_text(json.dumps(journal_payload, indent=2), encoding="utf-8")

            mutated_text = orig_text.replace(norm_anchor, norm_applied, 1)
            file_path.write_bytes(mutated_text.encode("utf-8"))
            digest_mutated = hashlib.sha256(file_path.read_bytes()).hexdigest()

            ret_code_mut, out_mut, _ = self.run_single_pytest(target.witness_test)
            mutated_failed = (ret_code_mut != 0)

            failing_tests: list[str] = []
            if mutated_failed:
                failing_tests.append(target.witness_test)

            # Phase 3: Restoration & GREEN Verification
            file_path.write_bytes(orig_bytes)
            digest_restored = hashlib.sha256(file_path.read_bytes()).hexdigest()

            if self.journal_file.is_file():
                self.journal_file.unlink()

            if digest_restored != digest_before:
                raise self.receipts.rollback_error(
                    f"Post-rollback mismatch on {target.target_rel_path}: expected {digest_before}, got {digest_restored}"
                )

            ret_code_restored, out_restored, _ = self.run_single_pytest(target.witness_test)
            restored_passed = (ret_code_restored == 0)

            status = "killed" if (baseline_passed and mutated_failed and restored_passed) else "survived"

            if status == "survived" and raise_on_survived:
                raise self.receipts.not_killed_veto(
                    f"MUTATION_NOT_KILLED_VETO: Mutant {target.mutant_id} on {target.target_rel_path} was NOT killed by witness test {target.witness_test}"
                )

            evidence = self.receipts.mutation_evidence(
                mutant_id=target.mutant_id,
                intent=target.intent,
                target=target.target_rel_path,
                anchor=target.anchor,
                applied=target.applied,
                expectation="killed",
                status=status,
                failures=tuple(failing_tests),
                tests_run=(target.witness_test,),
                restored=(digest_restored == digest_before),
                detail=f"Baseline exit={ret_code_base}, mutant exit={ret_code_mut}, restored exit={ret_code_restored}",
            )

            transition = self.receipts.red_green_transition(
                mutant_id=target.mutant_id,
                baseline_passed=baseline_passed,
                mutated_failed=mutated_failed,
                restored_passed=restored_passed,
                witness_tests_fired=tuple(failing_tests),
                digest_before=digest_before,
                digest_mutated=digest_mutated,
                digest_restored=digest_restored,
            )

            return evidence, transition

    def collect_landau_test_inventory(self) -> tuple[QaLandauTest, ...]:
        """Collect and execute declared Landau Class 1-5 tests in small batches."""
        declared_test_nodes = [
            (
                "anomalon/omega_engine/operations/tests/benchmarks/test_landau_m5_gap_coverage.py::TestClass1InvariantAndConservationLaws",
                1,
                "Invariant",
            ),
            (
                "anomalon/omega_engine/operations/tests/benchmarks/test_landau_m5_gap_coverage.py::TestClass2NegativeControlMatrix",
                2,
                "Negative Matrix",
            ),
            (
                "anomalon/omega_engine/operations/tests/benchmarks/test_landau_m5_gap_coverage.py::TestClass3PinnedDigestAndReplay",
                3,
                "Pinned Digest",
            ),
            (
                "anomalon/omega_engine/operations/tests/benchmarks/test_landau_m5_gap_coverage.py::TestClass4GoldenCrossParityVectors",
                4,
                "Golden Vector",
            ),
            (
                "anomalon/omega_engine/operations/tests/benchmarks/test_landau_m5_gap_coverage.py::TestClass5ProductionMutationTargets",
                5,
                "Mutation Target",
            ),
            (
                "anomalon/omega_engine/operations/tests/benchmarks/test_rust_ffi_and_witness.py::TestClass1InvariantAndConservationLaws",
                1,
                "Invariant",
            ),
            (
                "anomalon/omega_engine/operations/tests/benchmarks/test_rust_ffi_and_witness.py::TestClass2NegativeControlMatrix",
                2,
                "Negative Matrix",
            ),
            (
                "anomalon/omega_engine/operations/tests/benchmarks/test_six_axis_ablations.py",
                2,
                "Six-axis Negative Matrix",
            ),
        ]

        records: list[QaLandauTest] = []
        for test_spec, landau_class, classification_name in declared_test_nodes:
            ret_code, _output, duration_ms = self.run_single_pytest(test_spec)
            status = "PASSED" if ret_code == 0 else "FAILED"
            records.append(
                self.receipts.landau_test(
                    test_node_id=test_spec,
                    landau_class=landau_class,
                    classification_name=classification_name,
                    status=status,
                    duration_ms=duration_ms,
                    detail="Direct pytest result for the named file or collection node",
                )
            )

        return tuple(records)

    def execute_and_emit_receipt(
        self,
        output_json_path: Path,
        output_md_path: Path,
    ) -> QaSoftwareReceipt:
        """Run full gate and emit a receipt built through QaReceiptPort."""
        try:
            commit_sha = subprocess.check_output(
                ["git", "rev-parse", "HEAD"], cwd=str(self.repo_root), text=True
            ).strip()
            tree_manifest = subprocess.check_output(
                ["git", "ls-tree", "-r", "-z", "HEAD"], cwd=str(self.repo_root)
            )
            tree_state_sha256 = hashlib.sha256(tree_manifest).hexdigest()
            tracked_status = subprocess.check_output(
                ["git", "status", "--porcelain=v1", "--untracked-files=no"],
                cwd=str(self.repo_root),
                text=True,
            )
            tree_dirty = bool(tracked_status.strip())
        except (OSError, subprocess.CalledProcessError):
            commit_sha = "0" * 40
            tree_state_sha256 = "0" * 64
            tree_dirty = True

        # 1. Pre-flight static analysis
        target_scopes = (
            "anomalon/omega_engine/operations/domain/ports/witness_port.py",
            "omega_engine_woland/domain/qa_evidence/qa_receipt.py",
            "anomalon/omega_engine/operations/tests/benchmarks/test_landau_m5_gap_coverage.py",
        )
        target_files = [self.repo_root / relative_path for relative_path in target_scopes]
        audit_summary, violations = self.run_preflight_ast(target_files)

        # 2. Collect Landau tests
        landau_tests = self.collect_landau_test_inventory()

        # 3. Verify Mutation Catalog
        mutations: list[QaMutationEvidence] = []
        transitions: list[QaRedGreenTransition] = []
        for target in VERIFIED_MUTATION_CATALOG:
            ev, tr = self.verify_mutation_target(target)
            mutations.append(ev)
            transitions.append(tr)

        survived_mutations = [m for m in mutations if m.status != "killed"]
        if survived_mutations:
            new_veto_reasons = list(audit_summary.veto_reasons)
            for sm in survived_mutations:
                new_veto_reasons.append(
                    f"{sm.target}:0 [MUTATION_NOT_KILLED_VETO] Mutant {sm.mutant_id} survived witness test {sm.tests_run}"
                )
            audit_summary = self.receipts.audit_summary(
                soviet_veto_status=self.receipts.veto_status_vetoed(),
                class_0_mock_ornaments_detected=audit_summary.class_0_mock_ornaments_detected,
                silent_skips_detected=audit_summary.silent_skips_detected,
                bare_returns_detected=audit_summary.bare_returns_detected,
                blanket_exceptions_detected=audit_summary.blanket_exceptions_detected,
                ast_boundary_violations=audit_summary.ast_boundary_violations,
                auto_repair_rounds_used=audit_summary.auto_repair_rounds_used,
                veto_reasons=tuple(new_veto_reasons),
            )

        all_mutations_killed = len(survived_mutations) == 0
        all_tests_passed = all(t.status == "PASSED" for t in landau_tests)
        is_clean = audit_summary.soviet_veto_status == self.receipts.veto_status_clean()

        receipt_status = (
            self.receipts.receipt_status_passed()
            if (is_clean and all_mutations_killed and all_tests_passed and not tree_dirty)
            else self.receipts.receipt_status_refused()
        )

        now_utc = datetime.datetime.now(datetime.timezone.utc).isoformat()
        receipt_id = f"sqa_rcpt_{datetime.datetime.now(datetime.timezone.utc).strftime('%Y%m%d_%H%M%S')}_{commit_sha[:8]}"

        receipt = self.receipts.software_qa_receipt(
            receipt_id=receipt_id,
            timestamp=now_utc,
            commit_sha=commit_sha,
            tree_dirty=tree_dirty,
            target_scopes=target_scopes,
            status=receipt_status,
            soviet_audit=audit_summary,
            landau_tests=tuple(landau_tests),
            mutations=tuple(mutations),
            red_green_transitions=tuple(transitions),
            tree_state_sha256=tree_state_sha256,
            authority_effect="None",
        )

        # Compute content hash and seal
        content_hash = receipt.compute_content_sha256()
        sealed_receipt = self.receipts.software_qa_receipt(
            receipt_id=receipt.receipt_id,
            timestamp=receipt.timestamp,
            commit_sha=receipt.commit_sha,
            tree_dirty=receipt.tree_dirty,
            target_scopes=receipt.target_scopes,
            status=receipt.status,
            soviet_audit=receipt.soviet_audit,
            landau_tests=receipt.landau_tests,
            mutations=receipt.mutations,
            red_green_transitions=receipt.red_green_transitions,
            tree_state_sha256=receipt.tree_state_sha256,
            authority_effect="None",
            receipt_content_sha256=content_hash,
        )

        # Write JSON receipt
        output_json_path.parent.mkdir(parents=True, exist_ok=True)
        output_json_path.write_text(sealed_receipt.to_canonical_json() + "\n", encoding="utf-8", newline="\n")

        # Write readable Markdown summary
        md_content = self.render_markdown_report(sealed_receipt)
        output_md_path.write_text(md_content, encoding="utf-8", newline="\n")

        return sealed_receipt

    def render_markdown_report(self, receipt: QaSoftwareReceipt) -> str:
        """Render human-readable Software QA Receipt Markdown report."""
        lines = [
            f"# Software QA Receipt: {receipt.receipt_id}",
            "",
            f"- **Timestamp**: `{receipt.timestamp}`",
            f"- **Status**: `{receipt.status.value}`",
            f"- **Soviet Veto Status**: `{receipt.soviet_audit.soviet_veto_status.value}`",
            f"- **Commit SHA**: `{receipt.commit_sha}`",
            f"- **Tracked Tree Dirty Before Execution**: `{str(receipt.tree_dirty).lower()}`",
            f"- **Tracked Tree Manifest SHA-256**: `{receipt.tree_state_sha256}`",
            f"- **Authority Effect**: `{receipt.authority_effect}`",
            f"- **Receipt Content SHA-256**: `{receipt.receipt_content_sha256}`",
            "",
            "## 1. Soviet Inspector Static AST Findings",
            "",
            f"- Class 0 Mock Ornaments: **{receipt.soviet_audit.class_0_mock_ornaments_detected}**",
            f"- Silent Skips: **{receipt.soviet_audit.silent_skips_detected}**",
            f"- Bare Returns: **{receipt.soviet_audit.bare_returns_detected}**",
            f"- Blanket Exceptions: **{receipt.soviet_audit.blanket_exceptions_detected}**",
            f"- AST Layer Boundary Violations: **{receipt.soviet_audit.ast_boundary_violations}**",
            f"- Auto-Repair Rounds Used: **{receipt.soviet_audit.auto_repair_rounds_used} / 3**",
            "- Audited Paths:",
            *[f"  - `{scope}`" for scope in receipt.target_scopes],
            "",
            "## 2. Landau Classes 1–5 Test Execution Inventory",
            "",
            "| Class | Category | Status | Duration (ms) | Test Node |",
            "| :---: | :--- | :---: | :---: | :--- |",
        ]
        for t in receipt.landau_tests:
            lines.append(
                f"| **Class {t.landau_class}** | {t.classification_name} | `{t.status}` | {t.duration_ms:.1f} | `{t.test_node_id}` |"
            )

        lines.extend([
            "",
            "## 3. Verified Production Mutation Table (5-Field Custody)",
            "",
            "| Mutant ID | Target | Anchor Snippet | Failures Witnessed | Status |",
            "| :--- | :--- | :--- | :--- | :---: |",
        ])
        for m in receipt.mutations:
            anchor_first_line = m.anchor.strip().splitlines()[0][:50]
            fail_name = m.failures[0].split("::")[-1] if m.failures else "None"
            lines.append(
                f"| `{m.mutant_id}` | `{m.target}` | `{anchor_first_line}...` | `{fail_name}` | **{m.status.upper()}** |"
            )

        lines.extend([
            "",
            "## 4. RED / GREEN Verification Transitions",
            "",
            "| Mutant ID | Baseline | Mutated | Restored | Pre-Digest | Post-Digest | Digest Match |",
            "| :--- | :---: | :---: | :---: | :--- | :--- | :---: |",
        ])
        for tr in receipt.red_green_transitions:
            match = "YES" if tr.digest_before == tr.digest_restored else "NO"
            lines.append(
                f"| `{tr.mutant_id}` | `{'PASS' if tr.baseline_passed else 'FAIL'}` | `{'FAIL' if tr.mutated_failed else 'PASS'}` | `{'PASS' if tr.restored_passed else 'FAIL'}` | `{tr.digest_before[:12]}...` | `{tr.digest_restored[:12]}...` | **{match}** |"
            )

        lines.extend([
            "",
            "---",
            "*Generated by the Soviet Gate Runner as scope-bound diagnostic evidence.*",
            "",
        ])
        return "\n".join(lines)


def main(argv: Sequence[str] | None = None) -> int:
    """CLI entrypoint for running the Soviet QA Gate."""
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "--json-output",
        type=Path,
        required=True,
        metavar="PATH",
        help="Caller-selected path for the JSON receipt",
    )
    parser.add_argument(
        "--markdown-output",
        type=Path,
        required=True,
        metavar="PATH",
        help="Caller-selected path for the Markdown receipt",
    )
    args = parser.parse_args(argv)
    del args
    print(
        "REFUSED: SovietGateRunner requires a QaReceiptPort. "
        "SoftwareQaReceiptV1 stays in omega_engine_woland.domain.qa_evidence. "
        "Run python -m omega_engine_woland.entrypoints.soviet_gate_cli.",
        file=sys.stderr,
    )
    return 1


if __name__ == "__main__":
    sys.exit(main())
