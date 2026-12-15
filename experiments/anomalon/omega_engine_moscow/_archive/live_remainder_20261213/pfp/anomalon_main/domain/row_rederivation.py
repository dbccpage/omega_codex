"""Transitional delegator for row_rederivation domain service.

AuthorityEffect: None.

Canonical domain service: ``omega_engine_pfp.domain.services.row_rederivation``
"""

from __future__ import annotations

from omega_engine_pfp.domain.services.row_rederivation import (
    BLIND_SPOT_NO_CARRIER,
    BLIND_SPOT_NO_DECIDER,
    BLIND_SPOT_NOT_A_PERMUTATION,
    BLIND_SPOT_OPERAND_TOO_LONG,
    BLIND_SPOT_PRESENTATION_REF,
    BLIND_SPOT_PRESENTATION_UNPINNED,
    BLIND_SPOT_SYMBOL_IN_SIGNATURE,
    DeciderContext,
    Derivation,
    rederive_statement,
    split_row,
    statement_body,
)

__all__ = [
    "BLIND_SPOT_NO_CARRIER",
    "BLIND_SPOT_NO_DECIDER",
    "BLIND_SPOT_NOT_A_PERMUTATION",
    "BLIND_SPOT_OPERAND_TOO_LONG",
    "BLIND_SPOT_PRESENTATION_REF",
    "BLIND_SPOT_PRESENTATION_UNPINNED",
    "BLIND_SPOT_SYMBOL_IN_SIGNATURE",
    "DeciderContext",
    "Derivation",
    "rederive_statement",
    "split_row",
    "statement_body",
]
