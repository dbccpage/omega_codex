"""Claim ids in the live computation manuscript match its ledger one to one.

CMP-000 through CMP-031 stay open. CMP-G rows stay recorded.
The two historical companion manuscripts are not opened here.
AuthorityEffect: None.
"""

from __future__ import annotations

import re
import sys
from pathlib import Path

REPO = Path(__file__).resolve().parents[5]
PAPER = "atlas/archive/007_computation_and_information/000_from_u0_to_computation/papers/paper.md"
LEDGER = "atlas/archive/007_computation_and_information/000_from_u0_to_computation/papers/paper_claim_ledger.md"
ID_RE = re.compile(r"CMP-G\d+|CMP-\d+")
LINK_RE = re.compile(r"\[[^]]*\]\(([^)]+)\)")
OPEN_NODES = tuple(f"CMP-{index:03d}" for index in range(32))
REPORT = "checked {count} claim ids; CMP-000\u2013CMP-031 open; CMP-G rows recorded"


def paper_ids(text: str) -> list[str]:
    return ID_RE.findall(text)


def ledger_rows(text: str) -> list[dict[str, str]]:
    rows: list[dict[str, str]] = []
    for line in text.splitlines():
        stripped = line.strip()
        if not stripped.startswith("|"):
            continue
        body = stripped[1:-1] if stripped.endswith("|") else stripped[1:]
        cells = [cell.strip() for cell in body.split("|")]
        if not cells:
            continue
        cid = cells[0].strip().strip("`").strip()
        if ID_RE.fullmatch(cid) is None:
            continue
        if len(cells) != 7:
            rows.append({"id": cid, "section": "", "status": "", "claim": "", "limit": "", "cells": str(len(cells))})
            continue
        rows.append(
            {
                "id": cid,
                "section": cells[1],
                "claim": cells[2],
                "status": cells[3].strip().strip("`").strip(),
                "node": cells[4],
                "witness": cells[5],
                "limit": cells[6],
            }
        )
    return rows


def linked_paths(text: str) -> list[str]:
    found: list[str] = []
    for match in LINK_RE.finditer(text):
        target = match.group(1).strip()
        if target.startswith("<") and target.endswith(">"):
            target = target[1:-1].strip()
        if " " in target:
            target = target.split(" ", 1)[0]
        if target.startswith(("#", "http://", "https://", "mailto:")):
            continue
        path = target.split("#", 1)[0]
        if path:
            found.append(path)
    return found


def check_links(text: str, link_dir: Path) -> list[str]:
    errors: list[str] = []
    for path in linked_paths(text):
        candidate = Path(path)
        resolved = link_dir / candidate
        if candidate.is_absolute() or not (resolved.is_file() or resolved.is_dir()):
            errors.append(f"missing relative link {path}")
    return errors


def check_ids(paper: str, ledger: str) -> list[str]:
    errors: list[str] = []
    rows = ledger_rows(ledger)
    if not rows:
        errors.append("ledger has no claim rows")
    by_id: dict[str, dict[str, str]] = {}
    for row in rows:
        cid = row["id"]
        if row.get("cells"):
            errors.append(f"ledger row {cid} does not have 7 cells")
        if cid in by_id:
            errors.append(f"duplicate ledger id {cid}")
        by_id[cid] = row
    paper_set = set(paper_ids(paper))
    ledger_set = set(by_id)
    for cid in sorted(paper_set - ledger_set):
        errors.append(f"paper id {cid} is absent from the ledger")
    for cid in sorted(ledger_set - paper_set):
        errors.append(f"ledger id {cid} is absent from the paper")
    for cid in OPEN_NODES:
        row = by_id.get(cid)
        if row is None:
            errors.append(f"{cid} is absent from the ledger; CMP-000\u2013CMP-031 stay OPEN")
        elif row["status"] != "OPEN":
            errors.append(f"{cid} status is {row['status']}; CMP-000\u2013CMP-031 stay OPEN")
    for cid, row in by_id.items():
        if cid.startswith("CMP-G") and row["status"] != "RECORDED":
            errors.append(f"{cid} status is {row['status']}; CMP-G rows stay RECORDED")
    return errors


def check_texts(paper: str, ledger: str, link_dir: Path | None = None) -> list[str]:
    errors = check_ids(paper, ledger)
    if link_dir is not None:
        errors.extend(check_links(paper, link_dir))
        errors.extend(check_links(ledger, link_dir))
    return errors


def main(argv: list[str] | None = None) -> int:
    if argv is None:
        argv = sys.argv
    if len(argv) > 1:
        print("use with no arguments", file=sys.stderr)
        return 2
    paper_path = REPO / PAPER
    ledger_path = REPO / LEDGER
    paper = paper_path.read_text(encoding="utf-8")
    ledger = ledger_path.read_text(encoding="utf-8")
    errors = check_texts(paper, ledger, paper_path.parent)
    if errors:
        print("\n".join(errors), file=sys.stderr)
        return 1
    print(REPORT.format(count=len(set(paper_ids(paper)))))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
