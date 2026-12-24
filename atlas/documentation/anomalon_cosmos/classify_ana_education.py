"""Classify ANA education trees by path. The class is not a verification receipt.

Nothing in this inventory is labeled a canonical Aleph adapter. A caller-supplied
class is ignored.
"""

from __future__ import annotations

import sys
from pathlib import Path

ROOTS = [
    "atlas/papers/000_anomalon_cosmos/ANA-000-PREGEN/education",
    "atlas/papers/000_anomalon_cosmos/ANA-001-SN/education",
    "atlas/papers/000_anomalon_cosmos/ANA-002-MSSN/education",
    "atlas/papers/000_anomalon_cosmos/ANA-003-GEN/education",
    "atlas/papers/000_anomalon_cosmos/ANA-003-GEN/lean4",
]

OUT = "atlas/documentation/anomalon_cosmos/ana_education_classification.tsv"


def repo_root(start: Path) -> Path:
    for candidate in [start, *start.parents]:
        if (candidate / "fm" / "lean" / "Aleph.lean").is_file():
            return candidate
    raise SystemExit("repo root not found")


def classify(rel: str, hinted: str | None = None) -> str:
    del hinted
    low = rel.replace("\\", "/").lower()
    if "transcript" in low or "/lean4/" in low or low.endswith(".lean"):
        return "historical implementation"
    if "/domains/" in low or "/research/" in low:
        return "unported research"
    if "openobligation" in low or "/frontier/" in low:
        return "open specification"
    return "educational source"


def inventory(root: Path) -> list[tuple[str, str]]:
    rows = []
    for rel_root in ROOTS:
        base = root / rel_root
        if not base.exists():
            continue
        for path in base.rglob("*"):
            if not path.is_file():
                continue
            if ".lake" in path.parts or "__pycache__" in path.parts:
                continue
            rel = path.relative_to(root).as_posix()
            rows.append((rel, classify(rel)))
    return sorted(rows, key=lambda row: (row[0].casefold(), row[0]))


def main() -> int:
    root = repo_root(Path(__file__).resolve())
    if classify("ANA-000-PREGEN/lean4/ListedHistorySummary.lean", hinted="canonical adapter") != "historical implementation":
        raise SystemExit("hint overrode the path class")
    rows = inventory(root)
    out = root / OUT
    body = "path\tclass\n" + "".join(f"{path}\t{kind}\n" for path, kind in rows)
    if "--check" in sys.argv:
        if not out.is_file() or out.read_text(encoding="utf-8") != body:
            print("FAIL classification drift")
            return 1
        print(f"PASS files={len(rows)}")
        return 0
    out.write_text(body, encoding="utf-8", newline="\n")
    print(f"WROTE files={len(rows)}")
    return 0


if __name__ == "__main__":
    sys.exit(main())
