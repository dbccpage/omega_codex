"""Claim-ID bijection presenter extracted from claim_id_bijection_cli.py. AuthorityEffect: None."""

from __future__ import annotations

import json
from dataclasses import asdict
from pathlib import Path
from typing import Any

from anomalon.omega_engine.operations.domain.cicd.claim_id_bijection import BijectionStatus
from anomalon.omega_engine.operations.use_cases.cicd.claim_id_bijection_checker import (
    check_paper,
    iter_papers,
)


def _estate_programmes_root() -> Path:
    repo_root = Path(__file__).resolve().parents[5]
    research_root = repo_root / "omega_research" / "programs"
    if research_root.is_dir():
        return research_root
    return repo_root / "omega_engine_university" / "omega_research" / "programs"


def _append_direct_papers(papers: list[Path], root: Path) -> None:
    for paper, _metadata in iter_papers(root):
        papers.append(paper)


def _append_estate_papers(papers: list[Path]) -> None:
    research_root = _estate_programmes_root()
    if not research_root.is_dir():
        return
    for programme in sorted(research_root.iterdir()):
        if programme.is_dir():
            _append_direct_papers(papers, programme)


def _collect_papers(args: Any) -> list[Path]:
    papers: list[Path] = list(args.paper)
    if args.estate_all:
        _append_estate_papers(papers)
    elif args.programme_root:
        _append_direct_papers(papers, args.programme_root)
    return papers


def _reports_by_status(reports: list[Any]) -> tuple[list[Any], list[Any], list[Any]]:
    blocked = [report for report in reports if report.status == BijectionStatus.BLOCKED]
    repairable = [report for report in reports if report.status == BijectionStatus.REPAIRABLE]
    passed = [report for report in reports if report.status == BijectionStatus.PASS]
    return blocked, repairable, passed


def _write_json_report(path: Path, reports: list[Any]) -> None:
    path.parent.mkdir(parents=True, exist_ok=True)
    data = [asdict(report) for report in reports]
    path.write_text(json.dumps(data, indent=2), encoding="utf-8")
    print(f"Wrote report to {path}")


def _audit_exit_code(blocked: list[Any], repairable: list[Any], strict: bool) -> int:
    if blocked:
        return 2
    if repairable and strict:
        return 1
    return 0


class ClaimIdBijectionPresenter:
    @staticmethod
    def run_audit(args: Any) -> int:
        papers = _collect_papers(args)
        if not papers:
            print("No papers specified. Use --programme-root, --estate-all, or --paper <path>.")
            return 2

        reports = [check_paper(paper) for paper in papers]
        blocked, repairable, passed = _reports_by_status(reports)

        print(f"=== Claim Bijection Audit: {len(reports)} papers ===")
        print(f"  PASS:        {len(passed)}")
        print(f"  REPAIRABLE:  {len(repairable)}")
        print(f"  BLOCKED:     {len(blocked)}")

        if args.json:
            _write_json_report(args.json, reports)
        return _audit_exit_code(blocked, repairable, args.strict)
