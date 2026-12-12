"""Concrete QA receipt factory. Operations must not import this module.

woland production already imports omega_engine_operations, so the operations
use case depends on QaReceiptPort and receives this factory from outside.
"""

from __future__ import annotations

from omega_engine_woland.domain.qa_evidence.qa_receipt import (
    LandauTestRecord,
    MutationEvidenceRecord,
    MutationJournalError,
    MutationNotKilledVeto,
    MutationRollbackError,
    ReceiptStatus,
    RedGreenTransition,
    SoftwareQaReceiptV1,
    SovietAuditSummary,
    SovietVetoStatus,
)


class QaReceiptFactory:
    """Builds the canonical QA receipt value objects and their edge exceptions."""

    journal_error: type[BaseException] = MutationJournalError
    rollback_error: type[BaseException] = MutationRollbackError
    not_killed_veto: type[BaseException] = MutationNotKilledVeto

    def veto_status_clean(self) -> SovietVetoStatus:
        return SovietVetoStatus.CLEAN

    def veto_status_vetoed(self) -> SovietVetoStatus:
        return SovietVetoStatus.VETOED

    def receipt_status_passed(self) -> ReceiptStatus:
        return ReceiptStatus.PASSED

    def receipt_status_refused(self) -> ReceiptStatus:
        return ReceiptStatus.REFUSED

    def audit_summary(
        self,
        *,
        soviet_veto_status: SovietVetoStatus,
        class_0_mock_ornaments_detected: int,
        silent_skips_detected: int,
        bare_returns_detected: int,
        blanket_exceptions_detected: int,
        ast_boundary_violations: int,
        auto_repair_rounds_used: int,
        veto_reasons: tuple[str, ...] = (),
    ) -> SovietAuditSummary:
        return SovietAuditSummary(
            soviet_veto_status=soviet_veto_status,
            class_0_mock_ornaments_detected=class_0_mock_ornaments_detected,
            silent_skips_detected=silent_skips_detected,
            bare_returns_detected=bare_returns_detected,
            blanket_exceptions_detected=blanket_exceptions_detected,
            ast_boundary_violations=ast_boundary_violations,
            auto_repair_rounds_used=auto_repair_rounds_used,
            veto_reasons=veto_reasons,
        )

    def landau_test(
        self,
        *,
        test_node_id: str,
        landau_class: int,
        classification_name: str,
        status: str,
        duration_ms: float,
        detail: str = "",
    ) -> LandauTestRecord:
        return LandauTestRecord(
            test_node_id=test_node_id,
            landau_class=landau_class,
            classification_name=classification_name,
            status=status,
            duration_ms=duration_ms,
            detail=detail,
        )

    def mutation_evidence(
        self,
        *,
        mutant_id: str,
        intent: str,
        target: str,
        anchor: str,
        applied: str,
        expectation: str,
        status: str,
        failures: tuple[str, ...] = (),
        tests_run: tuple[str, ...] = (),
        restored: bool = True,
        detail: str = "",
    ) -> MutationEvidenceRecord:
        return MutationEvidenceRecord(
            mutant_id=mutant_id,
            intent=intent,
            target=target,
            anchor=anchor,
            applied=applied,
            expectation=expectation,
            status=status,
            failures=failures,
            tests_run=tests_run,
            restored=restored,
            detail=detail,
        )

    def red_green_transition(
        self,
        *,
        mutant_id: str,
        baseline_passed: bool,
        mutated_failed: bool,
        restored_passed: bool,
        witness_tests_fired: tuple[str, ...],
        digest_before: str,
        digest_mutated: str,
        digest_restored: str,
    ) -> RedGreenTransition:
        return RedGreenTransition(
            mutant_id=mutant_id,
            baseline_passed=baseline_passed,
            mutated_failed=mutated_failed,
            restored_passed=restored_passed,
            witness_tests_fired=witness_tests_fired,
            digest_before=digest_before,
            digest_mutated=digest_mutated,
            digest_restored=digest_restored,
        )

    def software_qa_receipt(
        self,
        *,
        receipt_id: str,
        timestamp: str,
        commit_sha: str,
        tree_dirty: bool,
        target_scopes: tuple[str, ...],
        status: ReceiptStatus,
        soviet_audit: SovietAuditSummary,
        landau_tests: tuple[LandauTestRecord, ...],
        mutations: tuple[MutationEvidenceRecord, ...],
        red_green_transitions: tuple[RedGreenTransition, ...],
        tree_state_sha256: str,
        schema_version: str = "omega.software-qa-receipt.v1",
        authority_effect: str = "None",
        receipt_content_sha256: str = "",
    ) -> SoftwareQaReceiptV1:
        return SoftwareQaReceiptV1(
            receipt_id=receipt_id,
            timestamp=timestamp,
            commit_sha=commit_sha,
            tree_dirty=tree_dirty,
            target_scopes=target_scopes,
            status=status,
            soviet_audit=soviet_audit,
            landau_tests=landau_tests,
            mutations=mutations,
            red_green_transitions=red_green_transitions,
            tree_state_sha256=tree_state_sha256,
            schema_version=schema_version,
            authority_effect=authority_effect,
            receipt_content_sha256=receipt_content_sha256,
        )
