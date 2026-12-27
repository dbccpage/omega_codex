from pathlib import Path
import re

ROOT = Path(__file__).resolve().parent / "AlephCore"
SHIMS = ("3.3.IrLedgerCore.lean", "3.4.IrLedgerCounterexamples.lean", "9.0.PhysicsAscent.lean")
FORBIDDEN = re.compile(r"\b(by|sorry|admit|axiom|structure|inductive|class|instance|def)\b")
for name in SHIMS:
    path = ROOT / name
    source = path.read_text(encoding="utf-8")
    if FORBIDDEN.search(source):
        raise SystemExit(f"Forbidden token in {path}")
    for line in source.splitlines():
        if line.strip() and not re.fullmatch(r"(?:import|namespace|export|end)\s+.+", line):
            raise SystemExit(f"Non-shim line in {path}: {line}")
print(f"PASS: {len(SHIMS)} registered shims")
