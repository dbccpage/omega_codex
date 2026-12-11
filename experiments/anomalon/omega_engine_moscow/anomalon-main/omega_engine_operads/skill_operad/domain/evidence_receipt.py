from __future__ import annotations

import hashlib
import json
from dataclasses import asdict, dataclass, field
from typing import Any, Dict, Optional, Sequence, Tuple
from .command_record import CommandRecord


@dataclass(frozen=True)
class EvidenceReceipt:
    """Structured evidence-bearing receipt produced by operadic executions."""

    sys_executable: str
    python_version: str
    platform: str
    packaging_root: str
    layout: str
    git_head: Optional[str]
    git_status_dirty: bool
    changed_paths: Tuple[str, ...]
    change_sha256: str
    commands: Tuple[CommandRecord, ...]
    test_counts: Dict[str, int]
    coverage_delta: Optional[Dict[str, Any]] = None
    mutation_score: Optional[float] = None
    contract_discovery: str = "docstring_and_types"
    invariants: Tuple[str, ...] = ()
    counterexample_level: str = "concrete"
    antibodies_applied: Tuple[str, ...] = ()
    witnesses_found: Tuple[str, ...] = ()
    residual: Tuple[str, ...] = ()
    unverified_claims: Tuple[str, ...] = ()
    authority_effect: str = "None"

    def is_clean(self) -> bool:
        return (
            len(self.residual) == 0
            and len(self.witnesses_found) == 0
            and (self.test_counts.get("failed", 0) == 0)
        )

    def to_dict(self) -> Dict[str, Any]:
        return asdict(self)

    def to_json(self, indent: int = 2) -> str:
        return json.dumps(self.to_dict(), indent=indent)
