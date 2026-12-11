"""Transitional delegator for domain exceptions.

AuthorityEffect: None.

Canonical domain errors: ``omega_engine_pfp.domain.errors.exceptions``
"""

from __future__ import annotations

from omega_engine_pfp.domain.errors.exceptions import (
    BudgetExhaustedError,
    CanonicalizationError,
    ConfigurationError,
    ContractViolationError,
    DigestFormatError,
    DomainError,
    DomainRuleViolationError,
    DualWitnessRequiredError,
    EntityNotFoundError,
    ExecutionTimeoutError,
    ForbiddenAuthorityError,
    IllegalPathAccessError,
    InvalidStateError,
    InvariantViolationError,
    LedgerError,
    LedgerIntegrityError,
    LedgerTruncationError,
    PacketSchemaError,
    PayloadSizeLimitExceededError,
    RefusalError,
    ResourceExhaustionError,
    SecurityPathViolationError,
    SymbolGameDomainError,
    SymbolGameError,
    SymbolGameValidationError,
    TypedRefusalError,
)

__all__ = [
    "BudgetExhaustedError",
    "CanonicalizationError",
    "ConfigurationError",
    "ContractViolationError",
    "DigestFormatError",
    "DomainError",
    "DomainRuleViolationError",
    "DualWitnessRequiredError",
    "EntityNotFoundError",
    "ExecutionTimeoutError",
    "ForbiddenAuthorityError",
    "IllegalPathAccessError",
    "InvalidStateError",
    "InvariantViolationError",
    "LedgerError",
    "LedgerIntegrityError",
    "LedgerTruncationError",
    "PacketSchemaError",
    "PayloadSizeLimitExceededError",
    "RefusalError",
    "ResourceExhaustionError",
    "SecurityPathViolationError",
    "SymbolGameDomainError",
    "SymbolGameError",
    "SymbolGameValidationError",
    "TypedRefusalError",
]
