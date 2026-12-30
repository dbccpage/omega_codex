"""Check the current LGGR III claims through the standalone LGGR package."""

from pathlib import Path
import re
import subprocess

PAPER_ROOT = Path(__file__).resolve().parents[3]
LEAN_ROOT = PAPER_ROOT / "lean4"
SOURCE = LEAN_ROOT / "LGGR" / "DescentAndTransport.lean"


def test_all_documented_lean_handles_exist_in_public_core() -> None:
    documents = [PAPER_ROOT / "paper.md", PAPER_ROOT / "paper_claim_ledger.md"]
    text = "\n".join(path.read_text(encoding="utf-8") for path in documents)
    handles = set(re.findall(r"\bLGGR3\.(\w+)", text))
    source = SOURCE.read_text(encoding="utf-8")
    names = re.findall(r"^(?:def|theorem|structure|inductive|abbrev) (\w+)", source, re.M)
    assert {"defect", "quotient_descent_iff", "byte_order_counts"} <= handles
    assert handles <= set(names), sorted(handles - set(names))

    subprocess.run(["lake", "build", "LGGR.DescentAndTransport"], cwd=LEAN_ROOT, check=True)
    commands = "\n".join(f"#check LGGR3.{name}" for name in sorted(handles))
    result = subprocess.run(
        ["lake", "env", "lean", "-DwarningAsError=true", "--stdin"],
        cwd=LEAN_ROOT,
        input="import LGGR.DescentAndTransport\n" + commands + "\n",
        capture_output=True,
        text=True,
    )
    assert result.returncode == 0, result.stdout + result.stderr


def test_current_surface_does_not_import_legacy_omnibus() -> None:
    active = (
        (PAPER_ROOT / "code" / "python" / "epk_gtla_overlay_core.py").read_text(encoding="utf-8")
        + SOURCE.read_text(encoding="utf-8")
    )
    assert "CleanLocusGates" not in active
    assert "legacy_omnibus" not in active
