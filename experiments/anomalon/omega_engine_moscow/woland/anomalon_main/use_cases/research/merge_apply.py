"""Fail-closed compatibility merge-apply. The legacy boolean rail is quarantined
until P3-07D/P3-07A and performs no filesystem mutation.

Does NOT lift claim ceilings. Does NOT write outside paper_root.
AuthorityEffect: None.
"""

from __future__ import annotations

from dataclasses import asdict, dataclass, field
from datetime import datetime, timezone
from pathlib import Path
from typing import Any, Optional, Sequence

from omega_engine_woland.domain.research.paper_run_graph import (
    AUTHORITY_EFFECT,
    PaperRunGraphError,
)
from omega_engine_woland.domain.research.protocols import (
    IncrementPadPort,
    get_increment_pad_port,
)

# Only these relative lane files are eligible for apply (v0.1)
_LANE_FILES = {
    "prose": ("prose/candidate_note.md",),
    "py": ("py/candidate.py", "py/test_candidate_adversary.py"),
    "lean": ("lean/README.md",),
}


@dataclass
class MergeApplyReceipt:
    pad_id: str
    paper_root: str
    target_dir: str
    files_copied: list[str] = field(default_factory=list)
    lanes: list[str] = field(default_factory=list)
    carrier_hash_at_open: str = ""
    paper_hash_at_apply: str = ""
    authority_effect: str = AUTHORITY_EFFECT
    auto_merge: bool = False
    created_at_utc: str = field(
        default_factory=lambda: datetime.now(timezone.utc).isoformat()
    )
    schema_version: str = "urn:omega:rip:merge_apply:v0.1"

    def to_dict(self) -> dict[str, Any]:
        d = asdict(self)
        d["note"] = (
            "Applied under docs/scratchpad/_merged only. Not public object. "
            "Rebuild package digest if promoting later. AuthorityEffect None."
        )
        return d


def _safe_under(root: Path, child: Path) -> Path:
    root = root.resolve()
    child = child.resolve()
    try:
        child.relative_to(root)
    except ValueError as exc:
        raise PaperRunGraphError(
            f"path escape refused: {child} not under {root}"
        ) from exc
    return child


def merge_apply(
    pad_root: Path | str,
    *,
    authorizer_accept: bool = False,
    lanes: Optional[Sequence[str]] = None,
    operator_id: str = "human",
    pad_port: Optional[IncrementPadPort] = None,
) -> MergeApplyReceipt:
    """
    Refuse the legacy merge rail before resolving or creating a target path.
    """
    port = pad_port or get_increment_pad_port()
    pad = port.load_pad(pad_root)
    port.refuse_merge_unless_ready(pad, authorizer_accept=authorizer_accept)
    del lanes, operator_id
    raise PaperRunGraphError("merge refused: unreachable compatibility rail")
