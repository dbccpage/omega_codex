from __future__ import annotations

from dataclasses import asdict, dataclass
from typing import Any, Sequence
from .operad_composition_receipt import OperadCompositionReceipt


@dataclass(frozen=True)
class ParseDdcTapeResponse:
    receipt: OperadCompositionReceipt
    evidence_path: str | None = None
    status: str = "SUCCESS"
