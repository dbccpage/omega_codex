# -*- coding: utf-8 -*-
"""Adversarial Stress Harness for Milestone 5 (Challenger M5-1).

Clean Architecture Layer: Operations Scoped Tests (anomalon/omega_engine/operations/tests/benchmarks/)
Agent: Challenger M5-1 (Empirical Challenger: critic, specialist)
Milestone: Milestone 5 (Soviet Inspector AST Visitor Adversary)
AuthorityEffect: Strictly 'None'
Governance: AGENTS.md, Lev Landau Theoretical Minimum (Classes 1-5), Soviet Inspector Hard Veto

Adversarial Stress Testing Scope:
1. Probe SovietAstVisitor and Static AST Pre-flight Inspection:
   - Class 0 Mock Ornaments & Tautological Assertions:
     * assert True, assert 1, assert "a" == "a", assert 1 == 1
     * unittest.mock.MagicMock, Mock, patch, pytest.MonkeyPatch
   - Silent Skips:
     * @pytest.mark.skip, @pytest.mark.skipif, @pytest.mark.xfail, pytest.skip()
     * Bare return statements in test_* functions
   - Blanket Exception Suppression:
     * except: pass, except Exception: pass, except BaseException: pass
2. Probe Edge Cases & Evasion Attempts:
   - Obfuscated mock instantiation and aliased imports (import unittest.mock as um; um.MagicMock)
   - Aliased skip calls (from pytest import skip; skip())
   - Tuple exception suppression (except (Exception,): pass)
   - Nested function bare returns (def helper(): return inside test_*)
   - Negative control verification on clean ASTs (test_landau_m5_gap_coverage.py)
3. Probe SovietGateRunner & SoftwareQaReceiptV1 Invariants:
   - inspect_targets summary aggregation and veto status propagation
   - Exact-type equality and composite hashing on domain value objects
   - Mandatory receipt refusal when Soviet audit is VETOED
   - Deterministic sorted-key JSON serialization and SHA-256 seal integrity
   - 4-target verified production mutation catalog validation
"""

from __future__ import annotations

import ast
import tempfile
from pathlib import Path

import pytest

from anomalon.omega_engine.operations.use_cases.verification.soviet_gate_runner import (
    VERIFIED_MUTATION_CATALOG,
    SovietAstVisitor,
    inspect_file,
    inspect_targets,
)
from omega_engine_woland.domain.qa_evidence import (
    QaReceiptFactory,
    ReceiptStatus,
    SoftwareQaReceiptV1,
    SovietAuditSummary,
    SovietVetoStatus,
)

_QA_RECEIPTS = QaReceiptFactory()


# ==============================================================================
# Landau Class 1: Class 0 Mock Ornaments & Tautological Assertions
# ==============================================================================

class TestClass1Class0MockOrnamentsAndTautologicalAssertions:
    """Probes static AST detection of Class 0 mock ornaments and tautological assertions."""

    def test_tautological_constant_assertions_detected(self) -> None:
        """Verify that constant truthy assertions are caught with exact line numbers and rule ID."""
        code = (
            "# line 1\n"
            "def test_tautological_constants():\n"  # line 2
            "    assert True\n"                     # line 3
            "    assert 1\n"                        # line 4
            "    assert 'non_empty_string'\n"       # line 5
            "    assert 42\n"                       # line 6
        )
        tree = ast.parse(code)
        visitor = SovietAstVisitor("test_synthetic.py")
        visitor.visit(tree)

        violations = [v for v in visitor.violations if v.rule_id == "RULE_CLASS_0_MOCK_ORNAMENT_VETO"]
        assert len(violations) == 4
        lines = [v.line_number for v in violations]
        assert lines == [3, 4, 5, 6]
        assert visitor._class_0_count == 4
        assert "assert True" in violations[0].message
        assert "assert 1" in violations[1].message

    def test_tautological_identity_assertions_detected(self) -> None:
        """Verify that identity equality comparisons are caught with exact line numbers."""
        code = (
            "# line 1\n"
            "def test_tautological_identities():\n"  # line 2
            "    assert 1 == 1\n"                    # line 3
            "    assert 'alpha' == 'alpha'\n"        # line 4
            "    assert [1, 2] == [1, 2]\n"          # line 5
        )
        tree = ast.parse(code)
        visitor = SovietAstVisitor("test_synthetic.py")
        visitor.visit(tree)

        violations = [v for v in visitor.violations if v.rule_id == "RULE_CLASS_0_MOCK_ORNAMENT_VETO"]
        assert len(violations) == 3
        lines = [v.line_number for v in violations]
        assert lines == [3, 4, 5]
        assert visitor._class_0_count == 3
        assert "assert 1 == 1" in violations[0].message
        assert "assert 'alpha' == 'alpha'" in violations[1].message

    def test_class_0_mock_object_instantiation_evasion_witness(self) -> None:
        """Empirically document that SovietAstVisitor currently lacks checks for mock objects.

        Adversarial Finding: The current SovietAstVisitor only inspects assert statements
        for tautologies and does not inspect call sites or imports for unittest.mock.MagicMock,
        Mock, patch, or pytest.MonkeyPatch.
        """
        code = (
            "from unittest.mock import MagicMock, Mock, patch\n"
            "import pytest\n"
            "\n"
            "def test_mock_ornaments_uninspected():\n"
            "    m1 = MagicMock()\n"
            "    m2 = Mock()\n"
            "    with patch('os.path.exists', return_value=True):\n"
            "        pass\n"
            "    mp = pytest.MonkeyPatch()\n"
        )
        tree = ast.parse(code)
        visitor = SovietAstVisitor("test_synthetic_mock.py")
        visitor.visit(tree)

        # Empirically verify that 0 violations are produced, exposing the mock detection gap
        mock_violations = [v for v in visitor.violations if "mock" in v.rule_id.lower() or "mock" in v.message.lower()]
        assert len(mock_violations) == 0, (
            "If SovietAstVisitor adds mock object detection, update this test to assert detection"
        )
        assert visitor._class_0_count == 0

    def test_aliased_mock_import_evasion_witness(self) -> None:
        """Empirically document that aliased mock imports completely evade the static AST visitor."""
        code = (
            "import unittest.mock as um\n"
            "\n"
            "def test_aliased_mock():\n"
            "    fake = um.MagicMock()\n"
            "    assert fake is not None\n"
        )
        tree = ast.parse(code)
        visitor = SovietAstVisitor("test_aliased_mock.py")
        visitor.visit(tree)

        assert len(visitor.violations) == 0


# ==============================================================================
# Landau Class 2: Silent Skips & Bare Returns
# ==============================================================================

class TestClass2SilentSkipsAndBareReturns:
    """Probes static AST detection of silent skips, skip/xfail decorators, and bare returns."""

    def test_pytest_mark_skip_decorators_detected(self) -> None:
        """Verify that @pytest.mark.skip, @pytest.mark.skipif, and @pytest.mark.xfail are vetoed."""
        code = (
            "import pytest\n"
            "\n"
            "@pytest.mark.skip(reason='unimplemented')\n"       # line 3
            "def test_skipped_fn():\n"                          # line 4
            "    pass\n"
            "\n"
            "@pytest.mark.skipif(True, reason='env missing')\n"  # line 7
            "def test_skipif_fn():\n"                           # line 8
            "    pass\n"
            "\n"
            "@pytest.mark.xfail(reason='flaky')\n"              # line 11
            "def test_xfail_fn():\n"                            # line 12
            "    pass\n"
        )
        tree = ast.parse(code)
        visitor = SovietAstVisitor("test_skips.py")
        visitor.visit(tree)

        violations = [v for v in visitor.violations if v.rule_id == "RULE_TEST_SILENT_SKIP_VETO_001"]
        assert len(violations) == 3
        # AST FunctionDef lineno corresponds to def statement line
        lines = [v.line_number for v in violations]
        assert lines == [4, 8, 12]
        assert visitor._silent_skip_count == 3
        assert "pytest.mark.skip" in violations[0].message
        assert "pytest.mark.skipif" in violations[1].message
        assert "pytest.mark.xfail" in violations[2].message

    def test_pytest_skip_function_call_detected(self) -> None:
        """Verify that pytest.skip() function call is caught with exact line number."""
        code = (
            "import pytest\n"
            "\n"
            "def test_runtime_skip():\n"        # line 3
            "    x = 10\n"                     # line 4
            "    pytest.skip('skipping now')\n" # line 5
            "    assert x == 10\n"
        )
        tree = ast.parse(code)
        visitor = SovietAstVisitor("test_runtime_skip.py")
        visitor.visit(tree)

        violations = [v for v in visitor.violations if v.rule_id == "RULE_TEST_SILENT_SKIP_VETO_001"]
        assert len(violations) == 1
        assert violations[0].line_number == 5
        assert "pytest.skip()" in violations[0].message
        assert visitor._silent_skip_count == 1

    def test_bare_return_in_test_function_detected(self) -> None:
        """Verify that bare return statement in test_* functions is caught with exact line number."""
        code = (
            "def test_bare_return_one():\n"  # line 1
            "    if not True:\n"             # line 2
            "        return\n"               # line 3
            "    assert 2 + 2 == 4\n"
            "\n"
            "def test_bare_return_two():\n"  # line 6
            "    return\n"                   # line 7
        )
        tree = ast.parse(code)
        visitor = SovietAstVisitor("test_bare_returns.py")
        visitor.visit(tree)

        violations = [v for v in visitor.violations if v.rule_id == "RULE_BARE_RETURN_VETO_001"]
        assert len(violations) == 2
        lines = [v.line_number for v in violations]
        assert lines == [3, 7]
        assert visitor._bare_return_count == 2
        assert "test_bare_return_one" in violations[0].message
        assert "test_bare_return_two" in violations[1].message

    def test_aliased_skip_import_evasion_witness(self) -> None:
        """Empirically document that 'from pytest import skip; skip()' evades 'pytest.skip in call_src'."""
        code = (
            "from pytest import skip\n"
            "\n"
            "def test_aliased_skip():\n"
            "    skip('silent evasion')\n"
        )
        tree = ast.parse(code)
        visitor = SovietAstVisitor("test_aliased_skip.py")
        visitor.visit(tree)

        # Because call_src is "skip" rather than containing "pytest.skip", it is not caught
        skip_violations = [v for v in visitor.violations if v.rule_id == "RULE_TEST_SILENT_SKIP_VETO_001"]
        assert len(skip_violations) == 0, (
            "If SovietAstVisitor expands skip call resolution, update this test"
        )

    def test_nested_function_bare_return_evasion_witness(self) -> None:
        """Empirically document that a bare return in a nested helper function inside a test evades check."""
        code = (
            "def test_outer():\n"
            "    def helper():\n"
            "        return\n"
            "    helper()\n"
            "    assert 1 < 2\n"
        )
        tree = ast.parse(code)
        visitor = SovietAstVisitor("test_nested_return.py")
        visitor.visit(tree)

        # _current_function changes to 'helper', which does not start with 'test_'
        bare_returns = [v for v in visitor.violations if v.rule_id == "RULE_BARE_RETURN_VETO_001"]
        assert len(bare_returns) == 0


# ==============================================================================
# Landau Class 3: Blanket Exception Suppression
# ==============================================================================

class TestClass3BlanketExceptionSuppression:
    """Probes static AST detection of blanket exception swallowing."""

    def test_blanket_except_pass_detected(self) -> None:
        """Verify that bare 'except: pass' is caught with exact line number."""
        code = (
            "def test_bare_except():\n"  # line 1
            "    try:\n"                 # line 2
            "        1 / 0\n"            # line 3
            "    except:\n"              # line 4
            "        pass\n"             # line 5
        )
        tree = ast.parse(code)
        visitor = SovietAstVisitor("test_bare_except.py")
        visitor.visit(tree)

        violations = [v for v in visitor.violations if v.rule_id == "RULE_BLANKET_EXCEPTION_VETO_001"]
        assert len(violations) == 1
        assert violations[0].line_number == 4
        assert visitor._blanket_exception_count == 1
        assert "except: pass" in violations[0].message

    def test_blanket_except_exception_pass_detected(self) -> None:
        """Verify that 'except Exception: pass' and 'except BaseException: pass' are caught."""
        code = (
            "def test_typed_blanket():\n"       # line 1
            "    try:\n"                        # line 2
            "        pass\n"
            "    except Exception:\n"           # line 4
            "        pass\n"
            "    try:\n"                        # line 6
            "        pass\n"
            "    except BaseException:\n"       # line 8
            "        pass\n"
        )
        tree = ast.parse(code)
        visitor = SovietAstVisitor("test_typed_blanket.py")
        visitor.visit(tree)

        violations = [v for v in visitor.violations if v.rule_id == "RULE_BLANKET_EXCEPTION_VETO_001"]
        assert len(violations) == 2
        lines = [v.line_number for v in violations]
        assert lines == [4, 8]
        assert visitor._blanket_exception_count == 2

    def test_tuple_exception_suppression_evasion_witness(self) -> None:
        """Empirically document that tuple form 'except (Exception,): pass' evades ast.Name check."""
        code = (
            "def test_tuple_blanket():\n"
            "    try:\n"
            "        1 / 0\n"
            "    except (Exception,):\n"
            "        pass\n"
        )
        tree = ast.parse(code)
        visitor = SovietAstVisitor("test_tuple_blanket.py")
        visitor.visit(tree)

        # node.type is ast.Tuple, so isinstance(node.type, ast.Name) evaluates to False
        violations = [v for v in visitor.violations if v.rule_id == "RULE_BLANKET_EXCEPTION_VETO_001"]
        assert len(violations) == 0, (
            "If SovietAstVisitor unpacks exception handler tuples, update this test"
        )

    def test_non_swallowed_blanket_exception_permitted(self) -> None:
        """Verify that exception handlers with non-pass bodies (logging, re-raise) are NOT flagged."""
        code = (
            "def test_handled_exception():\n"
            "    try:\n"
            "        1 / 0\n"
            "    except Exception as exc:\n"
            "        print(f'Handled: {exc}')\n"
            "        raise\n"
        )
        tree = ast.parse(code)
        visitor = SovietAstVisitor("test_handled.py")
        visitor.visit(tree)

        assert visitor._blanket_exception_count == 0
        assert len(visitor.violations) == 0


# ==============================================================================
# Landau Class 4: Clean AST Negative Controls & False Positive Resistance
# ==============================================================================

class TestClass4CleanAstAndFalsePositiveResistance:
    """Validates that legitimate code constructs produce 0 false-positive vetoes."""

    def test_clean_test_landau_m5_gap_coverage_passes_clean(self) -> None:
        """Verify that Worker M5-1's gap coverage test suite passes pre-flight static inspection."""
        repo_root = Path(__file__).resolve().parents[5]
        target = repo_root / "anomalon/omega_engine/operations" / "tests" / "benchmarks" / "test_landau_m5_gap_coverage.py"
        assert target.is_file(), f"Target test file not found: {target}"

        violations = inspect_file(target)
        assert len(violations) == 0, f"False-positive violations on test_landau_m5_gap_coverage.py: {violations}"

    def test_legitimate_assertions_pass_without_veto(self) -> None:
        """Verify that genuine non-tautological assertions produce zero violations."""
        code = (
            "def test_legitimate_assertions():\n"
            "    a = 10\n"
            "    b = 20\n"
            "    assert a != b\n"
            "    assert a < b\n"
            "    assert b - a == 10\n"
            "    assert bool(a)\n"
            "    items = [1, 2, 3]\n"
            "    assert len(items) == 3\n"
            "    assert 2 in items\n"
        )
        tree = ast.parse(code)
        visitor = SovietAstVisitor("test_legit.py")
        visitor.visit(tree)

        assert len(visitor.violations) == 0
        assert visitor._class_0_count == 0

    def test_bare_return_in_non_test_functions_permitted(self) -> None:
        """Verify that bare return statements outside test_* functions are permitted."""
        code = (
            "def helper_early_exit(flag: bool):\n"
            "    if not flag:\n"
            "        return\n"
            "    print('proceed')\n"
            "\n"
            "class Service:\n"
            "    def execute(self):\n"
            "        return\n"
        )
        tree = ast.parse(code)
        visitor = SovietAstVisitor("domain_service.py")
        visitor.visit(tree)

        assert visitor._bare_return_count == 0
        assert len(visitor.violations) == 0

    def test_specific_typed_exceptions_permitted(self) -> None:
        """Verify that swallowing specific, scoped domain exceptions is permitted."""
        code = (
            "def test_typed_suppression():\n"
            "    try:\n"
            "        int('not_an_int')\n"
            "    except ValueError:\n"
            "        pass\n"
            "    try:\n"
            "        d = {}\n"
            "        _ = d['missing']\n"
            "    except KeyError:\n"
            "        pass\n"
        )
        tree = ast.parse(code)
        visitor = SovietAstVisitor("test_typed.py")
        visitor.visit(tree)

        assert visitor._blanket_exception_count == 0
        assert len(visitor.violations) == 0

    def test_domain_layer_leak_veto_enforced(self) -> None:
        """Verify that domain layer modules importing from outer layers trigger AST boundary veto."""
        code = (
            "import fastapi\n"                                                # line 1
            "from anomalon.omega_engine.operations.use_cases.verification import x\n"   # line 2
        )
        tree = ast.parse(code)
        visitor = SovietAstVisitor("domain_ports.py", is_domain_layer=True)
        visitor.visit(tree)

        violations = [v for v in visitor.violations if v.rule_id == "RULE_AST_BOUNDARY_TESTING_001"]
        assert len(violations) == 2
        assert visitor._ast_boundary_count == 2


# ==============================================================================
# Landau Class 5: Soviet Gate Runner & SoftwareQaReceiptV1 Invariants
# ==============================================================================

class TestClass5SovietGateRunnerAndReceiptInvariants:
    """Validates summary generation, value object immutability, and receipt sealing invariants."""

    def test_inspect_targets_summary_aggregation_and_veto_status(self) -> None:
        """Verify that inspect_targets aggregates all violation classes and sets SovietVetoStatus.VETOED."""
        with tempfile.TemporaryDirectory() as tmpdir:
            bad_file = Path(tmpdir) / "test_bad.py"
            bad_file.write_text(
                "import pytest\n"
                "\n"
                "@pytest.mark.skip\n"
                "def test_violations():\n"
                "    assert True\n"
                "    return\n"
                "    try:\n"
                "        pass\n"
                "    except Exception:\n"
                "        pass\n",
                encoding="utf-8",
            )

            summary, violations = inspect_targets([bad_file], receipts=_QA_RECEIPTS)

            assert summary.soviet_veto_status == SovietVetoStatus.VETOED
            assert summary.class_0_mock_ornaments_detected == 1
            assert summary.silent_skips_detected == 1
            assert summary.bare_returns_detected == 1
            assert summary.blanket_exceptions_detected == 1
            assert len(violations) == 4
            assert len(summary.veto_reasons) == 4

    def test_software_qa_receipt_exact_type_equality_and_hashing(self) -> None:
        """Verify exact-type equality (type(self) is type(other)) and composite hashing."""
        audit_clean = SovietAuditSummary(
            soviet_veto_status=SovietVetoStatus.CLEAN,
            class_0_mock_ornaments_detected=0,
            silent_skips_detected=0,
            bare_returns_detected=0,
            blanket_exceptions_detected=0,
            ast_boundary_violations=0,
            auto_repair_rounds_used=0,
        )
        audit_vetoed = SovietAuditSummary(
            soviet_veto_status=SovietVetoStatus.VETOED,
            class_0_mock_ornaments_detected=1,
            silent_skips_detected=0,
            bare_returns_detected=0,
            blanket_exceptions_detected=0,
            ast_boundary_violations=0,
            auto_repair_rounds_used=0,
        )

        assert audit_clean != audit_vetoed
        assert hash(audit_clean) != hash(audit_vetoed)

        # Cross-class type confusion rejection
        assert audit_clean != audit_clean.to_dict()
        assert audit_clean != "CLEAN"

    def test_software_qa_receipt_forbids_passed_when_soviet_vetoed(self) -> None:
        """Verify that SoftwareQaReceiptV1 rejects status=PASSED when soviet_veto_status != CLEAN."""
        audit_vetoed = SovietAuditSummary(
            soviet_veto_status=SovietVetoStatus.VETOED,
            class_0_mock_ornaments_detected=1,
            silent_skips_detected=0,
            bare_returns_detected=0,
            blanket_exceptions_detected=0,
            ast_boundary_violations=0,
            auto_repair_rounds_used=0,
        )

        with pytest.raises(ValueError, match="status cannot be PASSED when soviet_veto_status is not CLEAN"):
            SoftwareQaReceiptV1(
                receipt_id="sqa_rcpt_test_001",
                timestamp="2026-09-07T20:00:00Z",
                commit_sha="a" * 40,
                tree_dirty=False,
                target_scopes=("omega_engine_woland",),
                status=ReceiptStatus.PASSED,
                soviet_audit=audit_vetoed,
                landau_tests=(),
                mutations=(),
                red_green_transitions=(),
                tree_state_sha256="b" * 64,
            )

    def test_software_qa_receipt_deterministic_json_and_sha256_sealing(self) -> None:
        """Verify sorted-key serialization, content sealing, and tamper detection."""
        audit_clean = SovietAuditSummary(
            soviet_veto_status=SovietVetoStatus.CLEAN,
            class_0_mock_ornaments_detected=0,
            silent_skips_detected=0,
            bare_returns_detected=0,
            blanket_exceptions_detected=0,
            ast_boundary_violations=0,
            auto_repair_rounds_used=0,
        )
        receipt = SoftwareQaReceiptV1(
            receipt_id="sqa_rcpt_test_seal_002",
            timestamp="2026-09-07T20:00:00Z",
            commit_sha="c" * 40,
            tree_dirty=False,
            target_scopes=("omega_engine_woland", "anomalon/omega_engine/pfp"),
            status=ReceiptStatus.PASSED,
            soviet_audit=audit_clean,
            landau_tests=(),
            mutations=(),
            red_green_transitions=(),
            tree_state_sha256="d" * 64,
        )

        content_hash = receipt.compute_content_sha256()
        assert len(content_hash) == 64

        sealed = SoftwareQaReceiptV1(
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
            receipt_content_sha256=content_hash,
        )

        valid, err = sealed.verify_integrity()
        assert valid is True
        assert err is None

        # Tampered content hash detection
        tampered = SoftwareQaReceiptV1(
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
            receipt_content_sha256="0" * 64,
        )
        is_valid, error_msg = tampered.verify_integrity()
        assert is_valid is False
        assert "Digest mismatch" in (error_msg or "")

    def test_verified_mutation_catalog_structure_and_unique_anchors(self) -> None:
        """Verify that all 4 verified production mutation targets in VERIFIED_MUTATION_CATALOG are valid."""
        repo_root = Path(__file__).resolve().parents[5]
        assert len(VERIFIED_MUTATION_CATALOG) == 4

        for target in VERIFIED_MUTATION_CATALOG:
            target_file = repo_root / target.target_rel_path
            assert target_file.is_file(), f"Target file does not exist: {target_file}"
            content = target_file.read_text(encoding="utf-8")
            newline = "\r\n" if "\r\n" in content else "\n"
            norm_anchor = target.anchor.replace("\r\n", "\n").replace("\n", newline)
            assert content.count(norm_anchor) == 1, (
                f"Anchor for mutant {target.mutant_id} must occur exactly once in {target.target_rel_path}, "
                f"found {content.count(norm_anchor)}"
            )
            assert target.mutant_id.startswith("MUT_")
            assert len(target.intent) > 10
            assert target.witness_test
