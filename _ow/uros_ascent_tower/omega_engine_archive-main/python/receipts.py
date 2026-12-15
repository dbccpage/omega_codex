"""Prompt improvement receipts dataclasses."""

from __future__ import annotations

from dataclasses import dataclass, field
import hashlib
from typing import Any, Dict, List, Optional


@dataclass
class PromptImprovementReceiptV1:
    payload: Dict[str, Any] = field(default_factory=dict)
    receipt_hash: str = ""
    schema_version: str = "omega.prompt_improvement_receipt.v2"

    @property
    def receipt_blake3(self) -> str:
        return self.receipt_hash

    @classmethod
    def build(
        cls,
        payload: Dict[str, Any],
        disclosure_policy: str = "HASH_ONLY",
        contains_raw_text: bool = False,
        schema_version: str = "omega.prompt_improvement_receipt.v2",
    ) -> PromptImprovementReceiptV1:
        h = hashlib.sha256(str(payload).encode("utf-8")).hexdigest()
        return cls(payload=payload, receipt_hash=h, schema_version=schema_version)
