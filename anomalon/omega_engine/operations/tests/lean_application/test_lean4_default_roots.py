"""Default roots and readme name modules in this tree. AuthorityEffect: None."""

from __future__ import annotations

import re
from pathlib import Path

LEAN = Path(__file__).resolve().parents[3] / "lean4"
DEAD = ("PaperAE00", "006_ae00", "research/archive/mssn_sn_tower")
BLOCK = re.compile(
    r"@\[default_target\]\s*lean_lib\s+«(\w+)»\s+where\s+srcDir\s*:=\s*\"([^\"]+)\"\s+roots\s*:=\s*#\[(.*?)\]",
    re.S,
)


def default_root_files() -> list[Path]:
    blocks = BLOCK.findall((LEAN / "lakefile.lean").read_text(encoding="utf-8"))
    assert [name for name, _, _ in blocks] == [
        "MssnSnTower",
        "LevelEngine",
        "SimplexAutop",
        "NormalFormsResearch",
    ]
    return [
        LEAN / src / (root.replace(".", "/") + ".lean")
        for _, src, roots in blocks
        for root in re.findall(r"`([\w.]+)", roots)
    ]


def test_default_roots_exist_and_name_no_absent_module() -> None:
    files = default_root_files()
    assert [str(p.relative_to(LEAN)) for p in files if not p.is_file()] == []
    hits = [
        f"{p.relative_to(LEAN)}: {d}"
        for p in files
        for d in DEAD
        if d in p.read_text(encoding="utf-8")
    ]
    assert hits == [], hits
    assert not (LEAN / "Master.lean").exists()


def test_readme_matches_the_tree() -> None:
    text = (LEAN / "readme.md").read_text(encoding="utf-8")
    assert [d for d in DEAD if d in text] == []
    assert "v4.35.0" in text
