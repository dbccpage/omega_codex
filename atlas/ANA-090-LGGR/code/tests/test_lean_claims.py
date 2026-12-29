"""Check the standalone LGGR III source without the external deposit builder."""

from pathlib import Path
import re
import subprocess

PAPER_ROOT = Path(__file__).resolve().parents[2]
SOURCE = PAPER_ROOT / "lean4" / "LGGRIII.lean"


def test_all_documented_lean_handles_exist_in_public_core() -> None:
    documents = [
        PAPER_ROOT / "paper.md",
        PAPER_ROOT / "paper_claim_ledger.md",
        PAPER_ROOT / "docs" / "claim_ir.yaml",
        PAPER_ROOT / "docs" / "claim_code_map.yaml",
        PAPER_ROOT / "docs" / "lean_claim_map.md",
    ]
    text = "\n".join(path.read_text(encoding="utf-8") for path in documents)
    handles = set(re.findall(r"\bLGGR3\.(\w+)", text))
    # The Lean map gives supporting declarations relative to namespace LGGR3.
    handles.update(re.findall(r"`(\w+_\w+)`", documents[-1].read_text(encoding="utf-8")))
    source = SOURCE.read_text(encoding="utf-8")
    names = re.findall(r"^(?:def|theorem|structure|inductive|abbrev) (\w+)", source, re.M)
    assert {"defect", "quotient_descent_iff", "byte_order_counts"} <= handles
    assert handles <= set(names), sorted(handles - set(names))

    # Let Lean resolve every public declaration and compare the entire report.
    commands = "\n".join(f"#print axioms LGGR3.{name}" for name in names)
    result = subprocess.run(
        ["lean", "-DwarningAsError=true", "--stdin"],
        cwd=PAPER_ROOT,
        input=source + "\n" + commands + "\n",
        capture_output=True,
        text=True,
    )
    assert result.returncode == 0, result.stdout + result.stderr
    expected = (PAPER_ROOT / "docs" / "lean_axioms.txt").read_text(encoding="utf-8")
    assert result.stdout.replace("\n ", " ") == expected


def test_current_surface_does_not_import_legacy_omnibus() -> None:
    active = (
        (PAPER_ROOT / "code" / "epk_gtla_overlay_core.py").read_text(encoding="utf-8")
        + SOURCE.read_text(encoding="utf-8")
    )
    assert "CleanLocusGates" not in active
    assert "legacy_omnibus" not in active
