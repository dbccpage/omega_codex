"""Use cases for claim-ID bijection auditing."""

from __future__ import annotations

import re
from pathlib import Path
from typing import Iterable, List, Optional, Set, Tuple

from anomalon.omega_engine.operations.domain.cicd.claim_id_bijection import (
    BODY_ID_CANDIDATE_RE,
    BijectionStatus,
    HEADER_SKIP,
    LEDGER_ID_RE,
    PaperCheckReport,
)


def extract_ledger_ids(text: str) -> List[str]:
    ids: List[str] = []
    seen: Set[str] = set()
    for line in text.splitlines():
        match = LEDGER_ID_RE.match(line.strip())
        if match is None:
            continue
        claim_id = match.group("id").strip()
        if HEADER_SKIP.match(claim_id) or claim_id in seen or set(claim_id) <= {"-"}:
            continue
        seen.add(claim_id)
        ids.append(claim_id)
    return ids


def extract_body_claimish_ids(text: str, ledger_ids: Iterable[str]) -> Set[str]:
    ledger_set = set(ledger_ids)
    found = {claim_id for claim_id in ledger_set if claim_id and claim_id in text}
    found.update(match.group(1) for match in BODY_ID_CANDIDATE_RE.finditer(text))
    return found


def claim_family_keys(ledger_ids: Iterable[str]) -> Set[str]:
    keys: Set[str] = set()
    for claim_id in ledger_ids:
        match = re.match(r"^(?P<fam>.+-C)\d+[a-z]?$", claim_id)
        if match:
            keys.add(match.group("fam"))
            continue
        match = re.match(r"^(?P<fam>PL-.+-)\d+$", claim_id)
        if match:
            keys.add(match.group("fam"))
            continue
        match = re.match(r"^(?P<fam>.+-)\d+[a-z]?$", claim_id)
        if match and len(match.group("fam")) > 2:
            keys.add(match.group("fam"))
    return keys


def is_orphan_claim_family_id(claim_id: str, family_keys: Set[str]) -> bool:
    if claim_id.startswith(("PL-", "ENC-")):
        return any(claim_id.startswith(key) for key in family_keys if key.startswith("PL-"))
    return any(claim_id.startswith(key) for key in family_keys)


def check_paper(
    paper_path: Path,
    ledger_path: Optional[Path] = None,
) -> PaperCheckReport:
    if not paper_path.is_file():
        return PaperCheckReport(
            paper_path=str(paper_path),
            ledger_path=None,
            status=BijectionStatus.BLOCKED,
            ledger_ids_count=0,
            only_in_ledger_count=0,
            only_in_body_count=0,
            notes="paper missing",
        )
    if ledger_path is None:
        ledger_path = paper_path.with_name(paper_path.stem + "_claim_ledger.md")
    if not ledger_path.is_file():
        return PaperCheckReport(
            paper_path=str(paper_path),
            ledger_path=str(ledger_path),
            status=BijectionStatus.BLOCKED,
            ledger_ids_count=0,
            only_in_ledger_count=0,
            only_in_body_count=0,
            notes="claim ledger missing",
        )

    body = paper_path.read_text(encoding="utf-8", errors="strict")
    ledger = ledger_path.read_text(encoding="utf-8", errors="strict")
    ledger_ids = extract_ledger_ids(ledger)
    body_hits = extract_body_claimish_ids(body, ledger_ids)
    ledger_set = set(ledger_ids)
    missing_in_body = sorted(ledger_set - body_hits)
    family_keys = claim_family_keys(ledger_ids)
    missing_in_ledger = sorted(
        claim_id
        for claim_id in body_hits - ledger_set
        if is_orphan_claim_family_id(claim_id, family_keys)
    )
    status = (
        BijectionStatus.REPAIRABLE
        if missing_in_body or missing_in_ledger
        else BijectionStatus.PASS
    )
    return PaperCheckReport(
        paper_path=str(paper_path),
        ledger_path=str(ledger_path),
        status=status,
        ledger_ids_count=len(ledger_ids),
        only_in_ledger_count=len(missing_in_body),
        only_in_body_count=len(missing_in_ledger),
        missing_in_body=missing_in_body,
        missing_in_ledger=missing_in_ledger,
    )


def iter_papers(programme_root: Path) -> List[Tuple[Path, Optional[Path]]]:
    pairs: List[Tuple[Path, Optional[Path]]] = []
    if not programme_root.is_dir():
        return pairs
    for paper in programme_root.rglob("*.md"):
        if paper.name.endswith("_claim_ledger.md"):
            continue
        if (
            paper.name.startswith("0")
            or paper.name.startswith("PL-")
            or "paper" in paper.name.lower()
        ):
            ledger = paper.with_name(paper.stem + "_claim_ledger.md")
            pairs.append((paper, ledger if ledger.is_file() else None))
    return pairs


__all__ = [
    "check_paper",
    "claim_family_keys",
    "extract_body_claimish_ids",
    "extract_ledger_ids",
    "is_orphan_claim_family_id",
    "iter_papers",
]
