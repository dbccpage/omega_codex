"""Imported stack value object representing ingested rules and skills.

AuthorityEffect: None
"""

from __future__ import annotations

from dataclasses import dataclass
from typing import TYPE_CHECKING, Any

if TYPE_CHECKING:
    from .imported_skill import ImportedSkill
    from .typed_op import TypedOp


@dataclass(frozen=True, slots=True)
class ImportedStack:
    """An ingested stack of legacy rules, admitted guards, and operadic skills."""

    rules_text: str
    prose_rules: tuple[str, ...] = ()
    admitted_guards: tuple[Any, ...] = ()
    skills: tuple[ImportedSkill, ...] = ()
    candidate_ops: tuple[TypedOp, ...] = ()
    total_token_cost: int = 0
    refused_rules: tuple[dict[str, Any], ...] = ()
