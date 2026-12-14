"""Record the exit and stream flags of the installed pinned Lean compiler."""
import os
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[10]
sys.path.insert(0, str(ROOT / "experiments/anomalon/omega_engine_moscow/_archive/woland_v001_v012/anomalon/omega_engine/woland_v005/runs/NEXT-W-1"))
from replay import Case, refused, run, success

VERSION = "v006"
PIN = "leanprover--lean4---v4.33.0"
PRESENT = "lean-4.33.0"
ABSENT = "lean-unavailable"


def profile():
    name = "lean.exe" if os.name == "nt" else "lean"
    roots = [Path.home() / ".elan/toolchains" / PIN / "bin"]
    if elan_home := os.environ.get("ELAN_HOME"):
        roots.insert(0, Path(elan_home) / "toolchains" / PIN / "bin")
    if os.name == "nt":
        roots.append(Path(r"C:\Users\a343o\source\repos\.elan\toolchains") / PIN / "bin")
    for entry in os.get_exec_path():
        path = Path(entry)
        if path.parent.name == PIN:
            roots.append(path)
        if path.parent.name == ".elan":
            roots.append(path.parent / "toolchains" / PIN / "bin")
    for directory in roots:
        if (directory / name).is_file():
            os.environ["PATH"] = str(directory) + os.pathsep + os.environ.get("PATH", "")
            return PRESENT
    return ABSENT


def cases(which):
    def check(label, snippet, **fields):
        body = {"op": "check", "snippet": snippet}
        if which == ABSENT:
            return Case(label, VERSION, "lean", body, refused("LEAN_UNAVAILABLE"), 1)
        return Case(label, VERSION, "lean", body, success({"snippet": snippet, **fields}))

    rows = [Case("older_command", "v005", "lean", {}, refused("unknown command: lean"), 1),
            check("quiet_init", "import Init", exit=0, stdout_empty=True, stderr_empty=True),
            check("implicit_init", "example : Nat := 1", exit=0, stdout_empty=True, stderr_empty=True),
            check("type_error", 'import Init\nexample : Nat := "bad"', exit=1, stdout_empty=False, stderr_empty=True)]
    for label, snippet, reason in [("foreign_import", "import Std", "IMPORT_NOT_INIT"),
                                  ("duplicate_import", "import Init\nimport Init", "MULTIPLE_IMPORTS"),
                                  ("empty", "\n  ", "EMPTY_SNIPPET")]:
        rows.append(Case(label, VERSION, "lean", {"op": "check", "snippet": snippet}, refused(reason), 1))
    rows.append(Case("missing_before_extra", VERSION, "lean", {"op":"check","extra":1}, refused("missing property: snippet"), 1))
    return rows


def self_cases():
    rows = cases(PRESENT)
    return rows[1], rows[4], lambda reply: reply["row"].update(exit=2)


if __name__ == "__main__":
    run(__file__, VERSION, cases, lambda case, reply: [], self_cases, profile(), (PRESENT, ABSENT))
