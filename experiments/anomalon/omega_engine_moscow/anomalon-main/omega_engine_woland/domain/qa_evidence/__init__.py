"""QA evidence value objects. Distinct from omega_engine_woland.domain.evidence.

AuthorityEffect: None.
"""

from __future__ import annotations

from omega_engine_woland.domain.qa_evidence.factory import QaReceiptFactory
from omega_engine_woland.domain.qa_evidence.qa_receipt import (
    LandauTestInventoryRecord,
    LandauTestRecord,
    MutationEvidenceRecord,
    MutationJournalError,
    MutationJournalFailure,
    MutationNotKilledFailure,
    MutationNotKilledVeto,
    MutationRollbackError,
    MutationRollbackFailure,
    ReceiptStatus,
    RedGreenTransition,
    SoftwareQaReceiptV1,
    SovietAuditResult,
    SovietAuditSummary,
    SovietVetoStatus,
    refuse_mutation_journal,
    refuse_mutation_not_killed,
    refuse_mutation_rollback,
)

__all__ = [
    "LandauTestInventoryRecord",
    "LandauTestRecord",
    "MutationEvidenceRecord",
    "MutationJournalError",
    "MutationJournalFailure",
    "MutationNotKilledFailure",
    "MutationNotKilledVeto",
    "MutationRollbackError",
    "MutationRollbackFailure",
    "QaReceiptFactory",
    "ReceiptStatus",
    "RedGreenTransition",
    "SoftwareQaReceiptV1",
    "SovietAuditResult",
    "SovietAuditSummary",
    "SovietVetoStatus",
    "refuse_mutation_journal",
    "refuse_mutation_not_killed",
    "refuse_mutation_rollback",
]
