"""Typed paper-iterator entry points (PI7): proposal FILE, paper FILE, programme DIRECTORY.

Produces work items, stage plans, BLAKE3 artifact identities, and typed refusals
without modifying sources.
"""

from __future__ import annotations

from dataclasses import dataclass
from enum import Enum
from pathlib import Path
from typing import Any

from omega_hashes import blake3_hex


class PaperEntryKind(str, Enum):
    PROPOSAL = "proposal"
    PAPER = "paper"
    PROGRAMME = "programme"


class PaperRefusalCode(str, Enum):
    NOT_FOUND = "NOT_FOUND"
    NOT_A_FILE = "NOT_A_FILE"
    NOT_A_DIRECTORY = "NOT_A_DIRECTORY"
    EMPTY_PROGRAMME = "EMPTY_PROGRAMME"
    UNSUPPORTED = "UNSUPPORTED"


@dataclass(frozen=True, slots=True)
class WorkItemV1:
    kind: PaperEntryKind
    path: str
    source_blake3: str
    stage_plan: tuple[str, ...]
    artifact_ids: dict[str, str]


@dataclass(frozen=True, slots=True)
class PaperPlanResultV1:
    ok: bool
    work_items: tuple[WorkItemV1, ...]
    refusal: PaperRefusalCode | None
    message: str
    authority_effect: str = "None"

    def to_dict(self) -> dict[str, Any]:
        return {
            "ok": self.ok,
            "work_items": [
                {
                    "kind": w.kind.value,
                    "path": w.path,
                    "source_blake3": w.source_blake3,
                    "stage_plan": list(w.stage_plan),
                    "artifact_ids": dict(w.artifact_ids),
                }
                for w in self.work_items
            ],
            "refusal": None if self.refusal is None else self.refusal.value,
            "message": self.message,
            "authority_effect": self.authority_effect,
        }


DEFAULT_STAGE_PLAN: tuple[str, ...] = (
    "packetize",
    "diagnose",
    "improve",
    "adversary",
    "witness",
    "land",
    "maintenance",
)


def _file_blake3(path: Path) -> str:
    return blake3_hex(path.read_bytes())


def plan_proposal_file(path: str | Path) -> PaperPlanResultV1:
    p = Path(path)
    if not p.exists():
        return PaperPlanResultV1(False, (), PaperRefusalCode.NOT_FOUND, f"missing {p}")
    if not p.is_file():
        return PaperPlanResultV1(
            False, (), PaperRefusalCode.NOT_A_FILE, f"not a file {p}"
        )
    b3 = _file_blake3(p)
    item = WorkItemV1(
        kind=PaperEntryKind.PROPOSAL,
        path=str(p.resolve()),
        source_blake3=b3,
        stage_plan=DEFAULT_STAGE_PLAN,
        artifact_ids={"source": b3, "plan": blake3_hex(f"proposal-plan:{b3}".encode())},
    )
    return PaperPlanResultV1(True, (item,), None, "proposal planned")


def plan_paper_file(path: str | Path) -> PaperPlanResultV1:
    p = Path(path)
    if not p.exists():
        return PaperPlanResultV1(False, (), PaperRefusalCode.NOT_FOUND, f"missing {p}")
    if not p.is_file():
        return PaperPlanResultV1(
            False, (), PaperRefusalCode.NOT_A_FILE, f"not a file {p}"
        )
    b3 = _file_blake3(p)
    item = WorkItemV1(
        kind=PaperEntryKind.PAPER,
        path=str(p.resolve()),
        source_blake3=b3,
        stage_plan=DEFAULT_STAGE_PLAN,
        artifact_ids={"source": b3, "plan": blake3_hex(f"paper-plan:{b3}".encode())},
    )
    return PaperPlanResultV1(True, (item,), None, "paper planned")


def plan_programme_directory(path: str | Path) -> PaperPlanResultV1:
    p = Path(path)
    if not p.exists():
        return PaperPlanResultV1(False, (), PaperRefusalCode.NOT_FOUND, f"missing {p}")
    if not p.is_dir():
        return PaperPlanResultV1(
            False, (), PaperRefusalCode.NOT_A_DIRECTORY, f"not a directory {p}"
        )
    papers = sorted(x for x in p.iterdir() if x.is_file() and x.suffix.lower() == ".md")
    if not papers:
        return PaperPlanResultV1(
            False, (), PaperRefusalCode.EMPTY_PROGRAMME, f"no markdown papers in {p}"
        )
    items: list[WorkItemV1] = []
    for paper in papers:
        b3 = _file_blake3(paper)
        items.append(
            WorkItemV1(
                kind=PaperEntryKind.PROGRAMME,
                path=str(paper.resolve()),
                source_blake3=b3,
                stage_plan=DEFAULT_STAGE_PLAN,
                artifact_ids={
                    "source": b3,
                    "plan": blake3_hex(f"programme-plan:{b3}".encode()),
                    "programme_root": blake3_hex(str(p.resolve()).encode()),
                },
            )
        )
    return PaperPlanResultV1(
        True, tuple(items), None, f"programme planned ({len(items)} papers)"
    )


def plan_entry(kind: str, path: str | Path) -> PaperPlanResultV1:
    k = kind.strip().casefold()
    if k == "proposal":
        return plan_proposal_file(path)
    if k == "paper":
        return plan_paper_file(path)
    if k in {"programme", "program", "directory"}:
        return plan_programme_directory(path)
    return PaperPlanResultV1(
        False, (), PaperRefusalCode.UNSUPPORTED, f"unsupported entry kind {kind!r}"
    )


__all__ = [
    "DEFAULT_STAGE_PLAN",
    "PaperEntryKind",
    "PaperPlanResultV1",
    "PaperRefusalCode",
    "WorkItemV1",
    "plan_entry",
    "plan_paper_file",
    "plan_programme_directory",
    "plan_proposal_file",
]
